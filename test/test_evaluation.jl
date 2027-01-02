#! format: off
@testitem "Test validity of expression evaluation" begin
using DynamicExpressions, LoopVectorization, Random

include("test_params.jl")
include("tree_gen_utils.jl")

# Test simple evaluations:
functions = [
    # deg2_l0_r0_eval
    (x1, x2, x3) -> x1 * x2,
    (x1, x2, x3) -> x1 * 3.0,
    (x1, x2, x3) -> 3.0 * x2,
    (((x1, x2, x3) -> 3.0 * 6.0), ((x1, x2, x3) -> Node(; val=3.0) * 6.0)),

    # deg2_l0_eval
    (x1, x2, x3) -> x1 * sin(x2),
    (x1, x2, x3) -> 3.0 * sin(x2),

    # deg2_r0_eval
    (x1, x2, x3) -> sin(x1) * x2,
    (x1, x2, x3) -> sin(x1) * 3.0,

    # deg2_branch0_eval
    (x1, x2, x3) -> (x1 * x2) + x3,
    (x1, x2, x3) -> (3.0 * x2) + x3,
    (x1, x2, x3) -> (x1 * 3.0) + x3,
    (x1, x2, x3) -> (x1 * x2) + 3.0,
    (x1, x2, x3) -> x1 + (x2 * x3),
    (x1, x2, x3) -> 3.0 + (x2 * x3),
    (x1, x2, x3) -> x1 + (3.0 * x3),
    (x1, x2, x3) -> x1 + (x2 * 3.0),

    # deg1_l2_ll0_lr0_eval
    (x1, x2, x3) -> cos(x1 * x2),
    (x1, x2, x3) -> cos(x1 * 3.0),
    (x1, x2, x3) -> cos(3.0 * x2),
    (
        ((x1, x2, x3) -> cos(3.0 * -0.5)),
        ((x1, x2, x3) -> cos(Node(2, Node(; val=3.0), Node(; val=-0.5)))),
    ),

    # deg1_l1_ll0_eval
    (x1, x2, x3) -> cos(sin(x1)),
    (((x1, x2, x3) -> cos(sin(3.0))), ((x1, x2, x3) -> cos(sin(Node(; val=3.0))))),

    # everything else:
    (x1, x2, x3) -> (sin(cos(sin(cos(x1) * x3) * 3.0) * -0.5) + 2.0) * 5.0,
]

for turbo in [Val(false), Val(true)],
    T in [Float16, Float32, Float64, ComplexF32, ComplexF64]

    # Float16 not implemented:
    turbo isa Val{true} && !(T in (Float32, Float64)) && continue
    @testset "Test evaluation of trees with turbo=$turbo, T=$T" begin
        for (i_func, fnc) in enumerate(functions)

            # check if fnc is tuple
            realfnc, nodefnc = if typeof(fnc) <: Tuple
                fnc
            else
                fnc, fnc
            end

            local tree, operators, X
            operators = OperatorEnum(;
                default_params..., binary_operators=(+, *, /, -), unary_operators=(cos, sin)
            )
            tree = nodefnc(Node("x1"), Node("x2"), Node("x3"))
            tree = convert(Node{T}, tree)

            N = 100
            nfeatures = 3
            X = randn(MersenneTwister(0), T, nfeatures, N)

            true_y = realfnc.(X[1, :], X[2, :], X[3, :])
            !all(isfinite.(true_y)) && continue

            @inferred eval_tree_array(tree, X, operators; turbo)

            test_y = eval_tree_array(tree, X, operators; turbo)[1]

            zero_tolerance = (T <: Union{Float16,Complex} ? 1e-4 : 1e-6)
            @test all(abs.(test_y .- true_y) / N .< zero_tolerance)

            test_y_helper = tree(X, operators; turbo)
            @test all(test_y .== test_y_helper)
        end
    end
end
end
#! format: on

@testitem "Fused evaluation preserves Cartesian indexing" begin
    using DynamicExpressions

    struct CartesianOnlyIndexStyle <: IndexStyle end
    struct CartesianOnlyMatrix{T,A<:AbstractMatrix{T}} <: AbstractMatrix{T}
        parent::A
    end
    Base.size(X::CartesianOnlyMatrix) = size(X.parent)
    Base.axes(X::CartesianOnlyMatrix) = axes(X.parent)
    Base.IndexStyle(::Type{<:CartesianOnlyMatrix}) = CartesianOnlyIndexStyle()
    Base.getindex(X::CartesianOnlyMatrix, i::Integer, j::Integer) = X.parent[i, j]
    Base.getindex(X::CartesianOnlyMatrix, i::Integer, ::Colon) = X.parent[i, :]
    Base.getindex(::CartesianOnlyMatrix, ::Int) = error("linear indexing is unsupported")

    operators = OperatorEnum(1 => (sin,), 2 => (+,); define_helper_functions=false)
    x1, x2, x3 = (Node(Float64; feature=i) for i in 1:3)
    c = Node(Float64; val=2.0)
    trees = (
        Node(1, x1, x2),
        Node(1, c, x2),
        Node(1, x1, c),
        Node(1, x1, Node(1, x2)),
        Node(1, Node(1, x1), x2),
        Node(1, Node(1, x1, x2), x3),
        Node(1, x1, Node(1, x2, x3)),
        Node(1, Node(1, x1, x2)),
        Node(1, Node(1, c, x2)),
        Node(1, Node(1, x1, c)),
        Node(1, Node(1, x1)),
    )
    X = reshape(Float64.(1:30), 3, :)
    cX = CartesianOnlyMatrix(X)
    @test_throws ErrorException cX[1]

    for tree in trees
        expected = eval_tree_array(tree, X, operators)[1]
        actual = eval_tree_array(tree, cX, operators)[1]
        @test actual == expected
    end
end

@testitem "Fused branch preserves early exit" begin
    using DynamicExpressions, LoopVectorization
    using DynamicExpressions.EvaluateModule: EvalContext

    function finite_min(x, y)
        isfinite(x) && isfinite(y) || error("nonfinite input")
        return min(x, y)
    end

    operators = OperatorEnum(; binary_operators=[finite_min, /])
    x1 = Node(Float64; feature=1)
    x2 = Node(Float64; feature=2)
    x3 = Node(Float64; feature=3)

    for (tree, X) in (
        (Node(1, Node(2, x1, x2), x3), [1.0; 0.0; 2.0;;]),
        (Node(1, x1, Node(2, x2, x3)), [2.0; 1.0; 0.0;;]),
        (Node(1, Node(2, x1, x2), x3), [1.0; 1.0; Inf;;]),
        (Node(1, x1, Node(2, x2, x3)), [Inf; 1.0; 1.0;;]),
    )
        for turbo in (false, true)
            _, ok = eval_tree_array(
                tree, X, operators; eval_context=EvalContext(; turbo, early_exit=true)
            )
            @test !ok
        end
    end

    inf = Node(Float64; val=Inf)
    for tree in (
        Node(1, Node(2, inf, x2), x3),
        Node(1, Node(2, x1, inf), x3),
        Node(1, Node(2, x1, x2), inf),
    )
        _, ok = eval_tree_array(
            tree,
            ones(3, 1),
            operators;
            eval_context=EvalContext(; turbo=true, early_exit=true),
        )
        @test !ok
    end

    finite_operators = OperatorEnum(; binary_operators=[+, *])
    right_tree = Node(1, x1, Node(2, x2, x3))
    X = [1.0 2.0; 3.0 4.0; 5.0 6.0]
    expected, expected_ok = eval_tree_array(
        right_tree,
        X,
        finite_operators;
        eval_context=EvalContext(; turbo=false, early_exit=false),
    )
    result, ok = eval_tree_array(
        right_tree,
        X,
        finite_operators;
        eval_context=EvalContext(; turbo=true, early_exit=false),
    )
    @test result == expected
    @test ok == expected_ok
end

@testitem "early_exit=false applies outer operators to invalid intermediates" begin
    using DynamicExpressions, LoopVectorization

    operators = OperatorEnum(1 => (inv,), 2 => (/,))
    x1 = Node{Float64}(; feature=1)
    c1 = Node{Float64}(; val=1.0)
    X = [0.0 1.0 2.0]
    for tree in (inv(inv(x1)), inv(c1 / x1))
        for turbo in (false, true), use_fused in (false, true)
            eval_context = EvalContext(; turbo, use_fused, early_exit=false)
            @test eval_tree_array(tree, X, operators; eval_context) ==
                ([0.0, 1.0, 2.0], true)
        end
    end
end

@testitem "early_exit=false evaluates invalid constant subtrees" begin
    using DynamicExpressions, LoopVectorization

    operators = OperatorEnum(1 => (inv,), 2 => (+,))
    u(a) = Node(; op=1, children=(a,))
    x1 = Node{Float64}(; feature=1)
    c0 = Node{Float64}(; val=0.0)
    X = [0.0 1.0 2.0]
    for (tree, expected) in
        ((Node(; op=1, children=(x1, u(u(c0)))), [0.0, 1.0, 2.0]), (u(u(c0)), zeros(3)))
        for turbo in (false, true), use_fused in (false, true)
            eval_context = EvalContext(; turbo, use_fused, early_exit=false)
            @test eval_tree_array(tree, X, operators; eval_context) == (expected, true)
        end
    end
end

@testitem "Invalid constant leaves fail evaluation on zero samples" begin
    using DynamicExpressions, LoopVectorization

    operators = OperatorEnum(1 => (exp,), 2 => (+, *))
    for T in (Float32, Float64)
        x1 = Node{T}(; feature=1)
        c(v) = Node{T}(; val=v)
        X = zeros(T, 1, 0)
        for (tree, expected_ok) in (
            (c(NaN), false),
            (c(NaN) + x1, false),
            (c(Inf) * exp(x1), false),
            (c(1) + x1, true),
        )
            for turbo in (false, true), use_fused in (false, true)
                eval_context = EvalContext(; turbo, use_fused)
                result, ok = eval_tree_array(tree, X, operators; eval_context)
                @test ok == expected_ok
                @test size(result) == (0,)
            end
        end
    end
end

@testitem "Invalid constant branches fail evaluation on zero samples" begin
    using DynamicExpressions, LoopVectorization

    operators = OperatorEnum(; binary_operators=[+, /])
    for T in (Float32, Float64)
        x1 = Node{T}(; feature=1)
        c(v) = Node{T}(; val=v)
        quotient(l, r) = Node(; op=2, children=(l, r))  # `/` would fold two constants
        X = zeros(T, 1, 0)
        for (tree, expected_ok) in (
            (quotient(c(1), c(0)) + x1, false),
            (x1 + quotient(c(1), c(0)), false),
            (quotient(c(1), c(2)) + x1, true),
        )
            for turbo in (false, true), use_fused in (false, true)
                eval_context = EvalContext(; turbo, use_fused)
                result, ok = eval_tree_array(tree, X, operators; eval_context)
                @test ok == expected_ok
                @test size(result) == (0,)
            end
        end
    end
end

@testitem "Feature indices beyond the input rows throw" begin
    using DynamicExpressions, LoopVectorization

    operators = OperatorEnum(1 => (exp,), 2 => (+,))
    x3 = Node{Float64}(; feature=3)
    X = [1.0 2.0 3.0; 4.0 5.0 6.0]
    for tree in (
        x3,
        Node(; op=1, children=(x3, Node{Float64}(; val=2.0))),
        Node(; op=1, children=(Node(; op=1, children=(x3,)),)),
    )
        for turbo in (false, true), use_fused in (false, true)
            eval_context = EvalContext(; turbo, use_fused)
            @test_throws BoundsError eval_tree_array(tree, X, operators; eval_context)
        end
        @test_throws BoundsError eval_tree_array(tree, [1.0, 2.0], operators)
    end
end

@testitem "differentiable_eval_tree_array flags invalid leaves" begin
    using DynamicExpressions

    operators = OperatorEnum(1 => (-,), 2 => (+,))
    x1 = Node{Float64}(; feature=1)
    for (tree, X) in ((Node{Float64}(; val=NaN), [0.0;;]), (x1, [1.0 NaN]), (x1, [1.0 Inf]))
        @test !differentiable_eval_tree_array(tree, X, operators)[2]
    end
    @test differentiable_eval_tree_array(x1, [1.0 2.0], operators) == ([1.0, 2.0], true)
end

@testitem "Test specific branches of evaluation" begin
    using DynamicExpressions, DynamicExpressions, LoopVectorization
    using DynamicExpressions.EvaluateModule: EvalContext

    include("test_params.jl")

    for turbo in [Val(false), Val(true)],
        T in [Float16, Float32, Float64, ComplexF32, ComplexF64]

        turbo isa Val{true} && !(T in (Float32, Float64)) && continue
        # Test specific branches of evaluation code:
        # op(op(<constant>))
        local tree, operators
        operators = OperatorEnum(;
            default_params..., binary_operators=(+, *, /, -), unary_operators=(cos, sin)
        )
        tree = Node(1, Node(1, Node(; val=3.0f0)))
        @test repr(tree) == "cos(cos(3.0))"
        tree = convert(Node{T}, tree)
        truth = cos(cos(T(3.0f0)))
        @test DynamicExpressions.EvaluateModule.deg1_l1_ll0_eval(tree, [zero(T)]', cos, cos, EvalContext(; turbo)).x[1] ≈
            truth

        # op(<constant>, <constant>)
        tree = Node(1, Node(; val=3.0f0), Node(; val=4.0f0))
        @test repr(tree) == "3.0 + 4.0"
        tree = convert(Node{T}, tree)
        truth = T(3.0f0) + T(4.0f0)
        @test DynamicExpressions.EvaluateModule.deg2_l0_r0_eval(tree, [zero(T)]', (+), EvalContext(; turbo)).x[1] ≈
            truth

        # op(op(<constant>, <constant>))
        tree = Node(1, Node(1, Node(; val=3.0f0), Node(; val=4.0f0)))
        @test repr(tree) == "cos(3.0 + 4.0)"
        tree = convert(Node{T}, tree)
        truth = cos(T(3.0f0) + T(4.0f0))
        @test DynamicExpressions.EvaluateModule.deg1_l2_ll0_lr0_eval(tree, [zero(T)]', cos, (+), EvalContext(; turbo)).x[1] ≈
            truth

        # Test for presence of NaNs:
        operators = OperatorEnum(;
            binary_operators=[+, -, *, /], unary_operators=[cos, sin]
        )
        x1 = Node(T; feature=1)
        tree = sin(x1 / 0.0)
        X = randn(Float32, 3, 10)
        @test isnan(tree(X, operators; turbo=turbo)[1])
    end
end

# Check if julia version >= 1.7:
@testitem "Test error catching for GenericOperatorEnum" begin
    using DynamicExpressions

    # And, with generic operator enum, this should be an actual error:
    @eval my_fnc(x::Real) = x
    operators = GenericOperatorEnum(;
        binary_operators=[+, -, *, /], unary_operators=[cos, sin, my_fnc]
    )
    @extend_operators operators
    x1 = Node(Float64; feature=1)
    tree = sin(x1 / 0.0)
    X = randn(Float32, 10)
    let
        try
            tree(X, operators)[1]
            @test false
        catch e
            @test e isa ErrorException
            # Check that "Failed to evaluate" is in the message:
            @test occursin("Failed to evaluate", e.msg)
            stack = current_exceptions()
            @test length(stack) == 2
            @test stack[1].exception isa DomainError
        end

        # If a method is not defined, we should get a nothing:
        X2 = randn(ComplexF64, 1, 10)
        tree2 = my_fnc(x1)
        @test tree2(X2, operators; throw_errors=false) === nothing
        # or a MethodError:
        try
            tree2(X2, operators; throw_errors=true)
            @test false
        catch e
            @test e isa ErrorException
            @test occursin("Failed to evaluate", e.msg)
            stack2 = current_exceptions()
            @test length(stack2) == 2
            @test stack2[1].exception isa MethodError
        end
    end
end

@testitem "Test many operators" begin
    using DynamicExpressions

    include("tree_gen_utils.jl")

    # Since we use `@nif` in evaluating expressions,
    # we can see if there are any issues with LARGE numbers of operators.
    num_ops = 100
    binary_operators = [@eval function (x, y)
        return x + y
    end for i in 1:num_ops]
    unary_operators = [@eval function (x)
        return x^2
    end for i in 1:num_ops]
    operators = @test_logs(
        (:warn, r"You have passed over 15 degree2.*"), OperatorEnum(2 => binary_operators)
    )
    operators = @test_logs(
        (:warn, r"You have passed over 15 degree1.*"),
        OperatorEnum(1 => unary_operators, 2 => binary_operators)
    )
    tree = Node(;
        op=1,
        children=(Node(; op=num_ops ÷ 2, children=(Node(; val=3.0), Node(; feature=2))),),
    )
    # = (3.0 + x2)^2
    X = randn(Float64, 2, 10)
    truth = @. (3.0 + X[2, :])^2
    @test truth ≈ tree(X, operators)

    @test_logs(
        (:warn, r"You have passed over 15 degree1.*"), OperatorEnum(1 => unary_operators)
    )

    # This OperatorEnum will trigger the fallback code for fast compilation.
    many_ops_operators = OperatorEnum(
        1 => [[sin, cos]; unary_operators], 2 => [[+, -, *, /]; binary_operators]
    )

    # This OperatorEnum will go through the regular evaluation code.
    only_basic_ops_operator = OperatorEnum(1 => [sin, cos], 2 => [+, -, *, /])

    # We want to compare them:
    num_tests = 100
    n_features = 3
    for _ in 1:num_tests
        let tree = gen_random_tree_fixed_size(
                20, only_basic_ops_operator, n_features, Float64
            ),
            X = randn(Float64, n_features, 10),
            basic_eval = tree(X, only_basic_ops_operator),
            many_ops_eval = tree(X, many_ops_operators)

            @test (all(isnan, basic_eval) && all(isnan, many_ops_eval)) ||
                basic_eval ≈ many_ops_eval
        end
    end
end

@testitem "Disable early exit" begin
    using DynamicExpressions
    using LoopVectorization

    let
        T = Float16
        ex = @parse_expression(
            2 * x, binary_operators = [*], variable_names = ["x"], node_type = Node{T}
        )
        X = T[1.0 floatmax(T)]
        @test all(isnan.(ex(X)))
        @test ex(X; eval_context=EvalContext(; early_exit=Val(false))) ≈ [2.0, Inf]
    end

    for turbo in [Val(false), Val(true)], T in [Float32, Float64]
        ex = @parse_expression(
            (-b - sqrt(b^2 - (4 * a) * c)) / (2 * c),
            binary_operators = [-, *, /, ^],
            unary_operators = [-, sqrt],
            variable_names = ["a", "b", "c"],
            node_type = Node{T}
        )
        X = T[
            -1 -1
            1 floatmax(T)
            1 1
        ]
        @test all(isnan.(ex(X; eval_context=EvalContext(; turbo))))
        y = ex(X; eval_context=EvalContext(; turbo, early_exit=Val(false)))
        @test y[1] ≈ T(-1.618033988749895)
        @test !isfinite(y[2])
    end
end

@testitem "Test EvalContext constructor" begin
    using DynamicExpressions, LoopVectorization

    @test EvalContext(; turbo=true) isa EvalContext{true}
    @test EvalContext(; turbo=Val(true)) isa EvalContext{true}
    @test EvalContext(; turbo=false) isa EvalContext{false}
    @test EvalContext(; turbo=Val(false)) isa EvalContext{false}
    @test Base.isdeprecated(DynamicExpressions, :EvalOptions)
    @test DynamicExpressions.EvalOptions === EvalContext
    @test DynamicExpressions.EvalOptions() isa EvalContext
    @test EvalContext(; turbo=true, bumper=true) isa
        DynamicExpressions.EvalOptions{true,false}

    tree = Node{Float64}(; feature=1)
    X = randn(1, 5)
    operators = OperatorEnum()
    eval_context = EvalContext()
    expected = eval_tree_array(tree, X, operators; eval_context)
    @test (@test_deprecated eval_tree_array(
        tree, X, operators; eval_options=DynamicExpressions.EvalOptions()
    )) == expected
    @test_throws AssertionError eval_tree_array(
        tree, X, operators; eval_context, eval_options=eval_context
    )

    ex = Expression(tree)
    @test_throws ArgumentError ex(X, operators; bad_arg=1)
end

@testitem "Test EvalContext copy" begin
    using DynamicExpressions
    using DynamicExpressions: ArrayBuffer

    # Test copying with various configurations
    buffer = zeros(5, 10)
    buffer_ref = Ref(0)
    original = EvalContext(;
        turbo=true, bumper=false, early_exit=true, buffer=ArrayBuffer(buffer, buffer_ref)
    )
    copied = copy(original)

    # Test that all fields are equal
    @test copied.turbo == original.turbo
    @test copied.bumper == original.bumper
    @test copied.early_exit == original.early_exit
    @test copied.buffer.array == original.buffer.array
    @test copied.buffer.index[] == original.buffer.index[]

    # Test that buffer is copied, not referenced
    @test copied.buffer !== original.buffer
    @test copied.buffer.array !== original.buffer.array
    @test copied.buffer.index !== original.buffer.index

    # Test without buffer
    original_no_buffer = EvalContext(; turbo=true, bumper=false, early_exit=true)
    copied_no_buffer = copy(original_no_buffer)
    @test copied_no_buffer.buffer === nothing
end

@testitem "EvalContext from another one" begin
    using DynamicExpressions
    using DynamicExpressions: ArrayBuffer

    # No field has its default value, so a field that is not passed on shows up.
    buffer = ArrayBuffer(zeros(5, 10), Ref(0))
    context = EvalContext(; turbo=true, early_exit=false, buffer, use_fused=false)

    @test EvalContext(context) === context
    @test EvalContext(context; early_exit=true) ===
        EvalContext(; turbo=true, buffer, use_fused=false)
    @test @inferred(EvalContext(context; turbo=Val(false), buffer=nothing)) ===
        EvalContext(; early_exit=false, use_fused=false)
end

@testitem "Test Inf val" begin
    using DynamicExpressions

    include("tree_gen_utils.jl")

    # Even if the `.val` is `Inf`, we should
    # be able to safely evaluate the expression.
    some_unsafe_operators = OperatorEnum(;
        binary_operators=[+, -, *, /], unary_operators=[sin, cos]
    )

    function fill_vals!(tree, val)
        foreach(tree) do node
            if node.degree == 0 && node.constant
                node.val = val
            end
        end
    end

    # We want to compare them:
    num_tests = 100
    n_features = 3
    for _ in 1:num_tests
        let tree, X, eval
            tree = gen_random_tree_fixed_size(
                20, some_unsafe_operators, n_features, Float64
            )
            # Now, we set all the constant values to Inf:
            X = zeros(Float64, n_features, 10)
            # Smoke test – we just want to make sure we can evaluate the expression!
            eval_tree_array(tree, X, some_unsafe_operators)
            fill_vals!(tree, Inf)
            eval_tree_array(tree, X, some_unsafe_operators)
            fill_vals!(tree, NaN)
        end
    end
end

@testitem "Evaluate vector dispatch & numeric promotion" begin
    using DynamicExpressions
    using DynamicExpressions.OperatorEnumModule: OperatorEnum
    using Test

    ops = OperatorEnum(1 => (), 2 => (+,))
    vars = ["x₁", "x₂"]
    x1, x2 = (
        Expression(Node(Float64; feature=i); operators=ops, variable_names=vars) for
        i in 1:2
    )

    expr = x1 + x2

    # Matrix{Int} with one column (2 features × 1 sample) satisfies the validator
    X = reshape([1, 2], 2, 1)
    out = expr(X)
    @test out[1] == 3

    # Matrix{Int} promotion path is already exercised above
end

@testitem "bumper=true evaluates like bumper=false" begin
    using DynamicExpressions, LoopVectorization

    operators = OperatorEnum(1 => (cos,), 2 => (+, *))
    x1, x2 = Node{Float64}(; feature=1), Node{Float64}(; feature=2)
    X = [1.0 2.0 3.0; 4.0 5.0 6.0]
    for tree in (x1 + x2, cos(x1 * 2.0), (x1 * x2) + x1, cos(x1) + cos(x2)),
        turbo in (false, true)

        expected = eval_tree_array(tree, X, operators; eval_context=EvalContext(; turbo))
        @test eval_tree_array(
            tree, X, operators; eval_context=EvalContext(; turbo, bumper=true)
        ) == expected
    end
end

@testitem "bumper=true dispatches to custom fused kernels like bumper=false" begin
    using DynamicExpressions
    using DynamicExpressions.UtilsModule: ResultOk

    struct BatchOnly end
    (::BatchOnly)(x, y) = error("generic scalar kernel used instead of the custom method")
    function DynamicExpressions.EvaluateModule.deg2_l0_r0_eval(
        tree::AbstractExpressionNode{T},
        cX::AbstractMatrix{T},
        ::BatchOnly,
        ::EvalContext{false,false},
    ) where {T}
        l, r = get_child(tree, 1).feature, get_child(tree, 2).feature
        return ResultOk(cX[l, :] .+ cX[r, :], true)
    end

    operators = OperatorEnum(1 => (), 2 => (BatchOnly(),))
    tree = Node{Float64}(;
        op=1, children=(Node{Float64}(; feature=1), Node{Float64}(; feature=2))
    )
    X = [1.0 2.0; 10.0 20.0]
    for bumper in (false, true)
        @test eval_tree_array(tree, X, operators; eval_context=EvalContext(; bumper)) ==
            ([11.0, 22.0], true)
    end
end

@testitem "Fused turbo kernels skip the outer operator on invalid values" begin
    using DynamicExpressions
    using LoopVectorization: LoopVectorization

    # `@turbo` cannot vectorize the branch on `isfinite`, so it runs a scalar loop.
    finite_only(x) = isfinite(x) ? x + one(x) : throw(DomainError(x))
    operators = OperatorEnum(;
        unary_operators=(cos, finite_only, inv), binary_operators=(/,)
    )

    @testset "$T, $layout, unary operator $i" for T in (Float32, Float64),
        layout in (:matrix, :noncontiguous_view),
        i in (1, 2)

        n = 40
        x1 = Node(T; feature=1)
        x2 = Node(T; feature=2)
        inners = (
            Node(1, x1, Node(T; val=0)),  # x1 / 0
            Node(1, Node(T; val=1), x2),  # 1 / x2
            Node(1, x1, x2),              # x1 / x2
            Node(3, x2),                  # inv(x2)
        )
        full = ones(T, 2, n)
        X = layout === :matrix ? full : view(full, :, collect(n:-1:1))
        for inner in inners
            tree = Node(i, inner)
            X[2, :] .= 1
            X[2, 7] = 0
            @test !eval_tree_array(
                tree, X, operators; eval_context=EvalContext(; turbo=true)
            )[2]

            X[2, :] .= 2
            inner === inners[1] && continue
            expected, ok = eval_tree_array(tree, X, operators)
            out, turbo_ok = eval_tree_array(
                tree, X, operators; eval_context=EvalContext(; turbo=true)
            )
            @test ok && turbo_ok
            @test out ≈ expected
        end
    end
end
