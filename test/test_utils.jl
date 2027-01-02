using DynamicExpressions
using DynamicExpressions.UtilsModule: fill_similar
using ForwardDiff
using Test

operators = OperatorEnum(2 => (+, *, -, /, ^), 1 => (exp, sin))

x1, x2, x3 = Node("x1"), Node("x2"), Node("x3")

# Depth:

@test count_depth(x1) == 1
@test count_depth(x1 + x1) == 2
@test count_depth((x1 + x1) + (x1 + x1)) == 3
@test count_depth((x1 + x1) + (x1 + x1) + (x1 + x1)) == 4
@test count_depth(x1 + (x1 + (x1 + (x1 + (x1 + x1))))) == 6
@test count_depth(exp(exp(exp(x2)))) == 4

# Has constants:
@test has_constants(x1) == false
@test has_constants(x1 + 1) == true
@test has_constants(sin(x1)) == false
@test has_constants(sin(Node(; val=0.0))) == true

# Has operators
@test has_operators(x1) == false
@test has_operators(x1 + 1) == true
@test has_operators(sin(x1)) == true
@test has_operators(Node(; val=0.0)) == false

# Set constants:
tree = Node(; val=0.0)
set_scalar_constants!(tree, [1.0], [Ref(tree)])
@test repr(tree) == "1.0"
tree = x1 + Node(; val=0.0) - sin(x2 - Node(; val=0.5))
@test get_scalar_constants(tree)[1] == [0.0, 0.5]
set_scalar_constants!(tree, [1.0, 2.0], [Ref(tree.l.r), Ref(tree.r.l.r)])
@test repr(tree) == "(x1 + 1.0) - sin(x2 - 2.0)"

@testset "Non-mutating scalar constants" begin
    X = reshape([1.0, 2.0, 3.0], 1, :)
    ops = OperatorEnum(2 => (+, *); define_helper_functions=false)
    for N in (Node, GraphNode)
        x = N(Float64; feature=1)
        a, b = N(; val=1.0), N(; val=2.0)
        ax = N(; op=2, l=a, r=x)
        tree =
            N === GraphNode ? N(; op=1, l=N(; op=1, l=ax, r=a), r=b) : N(; op=1, l=ax, r=b)
        for ex in (tree, Expression(tree; operators=ops))
            updated = get_tree(set_scalar_constants(ex, [3.0, 4.0]))
            @test first(get_scalar_constants(updated)) == [3.0, 4.0]
            if N === GraphNode
                @test updated.l.l.l === updated.l.r
            end
            function loss(c)
                updated = get_tree(set_scalar_constants(ex, c))
                if N === GraphNode
                    @test updated.l.l.l === updated.l.r
                end
                return sum(first(eval_tree_array(updated, X, ops)))
            end
            @test ForwardDiff.gradient(loss, [3.0, 4.0]) ==
                (N === GraphNode ? [9.0, 3.0] : [6.0, 3.0])
            @test first(get_scalar_constants(ex)) == [1.0, 2.0]
        end
    end
end

# Ensure that fill_similar is type stable
x = randn(Float32, 3, 10)
@inferred fill_similar(0.5f0, x, axes(x, 1))
fill_similar(0.5f0, x, axes(x, 1)) == fill(0.5f0, 3)
