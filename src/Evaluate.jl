module EvaluateModule

using DispatchDoctor: @stable, @unstable

import ..NodeModule:
    AbstractExpressionNode, constructorof, get_children, get_child, with_type_parameters
import ..StringsModule: string_tree
import ..OperatorEnumModule: AbstractOperatorEnum, OperatorEnum, GenericOperatorEnum
import ..UtilsModule: fill_similar, counttuple, ResultOk
import ..NodeUtilsModule: is_constant
import ..ExtensionInterfaceModule: _is_loopvectorization_loaded
import ..ValueInterfaceModule: is_valid, is_valid_array

const OPERATOR_LIMIT_BEFORE_SLOWDOWN = 15

const _FUSED_VALID_FLOAT = Union{AbstractFloat,Complex{<:AbstractFloat}}

macro return_on_nonfinite_val(eval_context, val, X)
    :(
        if $(esc(eval_context)).early_exit isa Val{true} && !is_valid($(esc(val)))
            return $(ResultOk)(
                get_array($(esc(eval_context)).buffer, $(esc(X)), axes($(esc(X)), 2)), false
            )
        end
    )
end

macro return_on_nonfinite_array(eval_context, array)
    :(
        if $(esc(eval_context)).early_exit isa Val{true} &&
            !(
                _kernels_validate(eltype($(esc(array))), $(esc(eval_context))) isa Val{true}
            ) &&
            !is_valid_array($(esc(array)))
            return $(ResultOk)($(esc(array)), false)
        end
    )
end

"""
Internal arena for array allocations during evaluation.

The creator must call `reset_index!` before each top-level evaluation. Returned arrays
borrow arena slots and remain valid until the next reset.
"""
struct ArrayBuffer{A<:Union{AbstractMatrix,Vector},R<:Base.RefValue{<:Integer}}
    array::A
    index::R

    function ArrayBuffer(
        array::A, index::R
    ) where {A<:Union{AbstractMatrix,Vector},R<:Base.RefValue{<:Integer}}
        if A <: Vector && !isconcretetype(eltype(A))
            throw(
                ArgumentError(
                    "ArrayBuffer storage must have a concrete element type, got $(eltype(A))",
                ),
            )
        end
        return new{A,R}(array, index)
    end
end

function Base.copy(buffer::ArrayBuffer{<:AbstractMatrix})
    return ArrayBuffer(copy(buffer.array), Ref(buffer.index[]))
end
function Base.copy(buffer::ArrayBuffer{<:Vector})
    return ArrayBuffer(deepcopy(buffer.array), Ref(buffer.index[]))
end

reset_index!(buffer::ArrayBuffer) = buffer.index[] = 0
reset_index!(::Nothing) = nothing  # COV_EXCL_LINE

next_index!(buffer::ArrayBuffer) = buffer.index[] += 1

function get_array(::Nothing, template::AbstractArray, axes...)
    return similar(template, axes...)
end

function get_array(buffer::ArrayBuffer{<:AbstractMatrix}, template::AbstractArray, axes...)
    i = next_index!(buffer)
    out = @view(buffer.array[i, axes...])
    return out
end

function get_array(buffer::ArrayBuffer{<:Vector}, template::AbstractArray, axes...)
    i = next_index!(buffer)
    if i > length(buffer.array)
        push!(buffer.array, similar(template, axes...))
    elseif Base.axes(buffer.array[i]) != axes
        buffer.array[i] = similar(template, axes...)
    end
    return buffer.array[i]
end

function get_filled_array(::Nothing, value, template::AbstractArray, axes...)
    return fill_similar(value, template, axes...)
end
function get_filled_array(buffer::ArrayBuffer, value, template::AbstractArray, axes...)
    return fill!(get_array(buffer, template, axes...), value)
end

struct FeatureMajorMatrix{T} <: AbstractMatrix{T}
    data::Matrix{T}
    FeatureMajorMatrix{T}(data::Matrix{T}) where {T} = new{T}(data)
end
function feature_major_matrix(X::AbstractMatrix{T}) where {T}
    return FeatureMajorMatrix{T}(permutedims(X))
end
function feature_major_batch(X::Matrix{T}, indices::AbstractVector{Int}) where {T}
    checkbounds(X, :, indices)
    nf = size(X, 1)
    nb = length(indices)
    data = Matrix{T}(undef, nb, nf)
    @inbounds for k in 1:nb
        col = indices[k]
        for f in 1:nf
            data[k, f] = X[f, col]
        end
    end
    return FeatureMajorMatrix{T}(data)
end
Base.size(A::FeatureMajorMatrix) = (size(A.data, 2), size(A.data, 1))
Base.IndexStyle(::Type{<:FeatureMajorMatrix}) = IndexCartesian()
Base.@propagate_inbounds Base.getindex(A::FeatureMajorMatrix, f::Int, j::Int) = A.data[j, f]
Base.@propagate_inbounds Base.setindex!(A::FeatureMajorMatrix, v, f::Int, j::Int) = (
    A.data[j, f] = v; A
)
Base.similar(::FeatureMajorMatrix, ::Type{S}, dims::Dims) where {S} = Array{S}(undef, dims)
Base.parent(A::FeatureMajorMatrix) = A.data
Base.fill!(A::FeatureMajorMatrix, v) = (fill!(A.data, v); A)

function get_feature_array(::Nothing, X::AbstractMatrix, feature::Integer)
    return @inbounds(X[feature, :])
end
function get_feature_array(::Nothing, X::FeatureMajorMatrix, feature::Integer)
    return @inbounds(X.data[:, feature])
end
function get_feature_array(buffer::ArrayBuffer, X::AbstractMatrix, feature::Integer)
    out = get_array(buffer, X, axes(X, 2))
    @inbounds copyto!(out, @view(X[feature, :]))
    return out
end
function get_feature_array(buffer::ArrayBuffer, X::FeatureMajorMatrix, feature::Integer)
    out = get_array(buffer, X, axes(X, 2))
    n = size(X.data, 1)
    offset = (feature - 1) * n
    @inbounds copyto!(out, 1, X.data, offset + 1, n)
    return out
end

# Kernels read features without bounds checks, so check each feature row once here.
@inline function first_feature_index(X::AbstractArray, feature::Integer)
    checkbounds(X, feature, :)
    return firstindex(X) + feature - firstindex(X, 1)
end
@inline function first_feature_index(X::FeatureMajorMatrix, feature::Integer)
    checkbounds(X, feature, :)
    return (feature - 1) * size(X.data, 1) + 1
end

@inline feature_stride(X::AbstractArray) = size(X, 1)
@inline feature_stride(::FeatureMajorMatrix) = 1

@inline feature_at(X, input_index, feature, j, ::IndexLinear) = @inbounds X[input_index]
@inline feature_at(X, input_index, feature, j, _) = @inbounds X[feature, j]
@inline feature_at(X::FeatureMajorMatrix, input_index, feature, j, ::IndexLinear) =
    @inbounds X.data[input_index]
@inline feature_at(X::FeatureMajorMatrix, input_index, feature, j, ::IndexCartesian) =
    @inbounds X.data[input_index]

"""
    EvalContext

This holds evaluation policy and call-scoped mutable state.

# Fields

- `turbo::Val{T}=Val(false)`: If `Val{true}`, use LoopVectorization.jl for faster
    evaluation.
- `bumper::Val{B}=Val(false)`: Deprecated; has no effect.
- `early_exit::Val{E}=Val(true)`: If `Val{true}`, any element of any step becoming
    `NaN` or `Inf` will terminate the computation. For `eval_tree_array`, this will
    result in the second return value, the completion flag, being `false`. For 
    calling an expression using `tree(X)`, this fills the entire buffer with
    `invalid_value(T)`, which defaults to NaN for floating-point types.
    Setting `Val{false}` disables early termination.
- `buffer::Union{ArrayBuffer,Nothing}`: If not `nothing`, use this buffer for evaluation.
    This should be an instance of `ArrayBuffer` which has an `array` field and an
    `index` field used to iterate which buffer slot to use. The buffer creator must
    reset its index before each top-level evaluation.
- `use_fused::Val{U}=Val(true)`: If `Val{true}`, use fused kernels for faster
    evaluation. Setting this to `Val{false}` will skip the fused kernels, meaning that
    you would only need to overload `deg0_eval`, `deg1_eval` and `deg2_eval` for custom
    evaluation. Fused kernels check only their outputs under `early_exit`, so a `NaN`
    or `Inf` in `X` that an operator maps to a finite value (e.g., `1 / x1` at
    `x1 = Inf`) still completes with `true`; use `Val{false}` if that matters.

# Constructors

- `EvalContext(; fields...)`: Start from the defaults above.
- `EvalContext(context::EvalContext; fields...)`: Start from `context`, and share its buffer.
"""
struct EvalContext{T,B,E,BUF<:Union{ArrayBuffer,Nothing},U}
    turbo::Val{T}
    bumper::Val{B}
    early_exit::Val{E}
    buffer::BUF
    use_fused::Val{U}
end

@unstable function EvalContext(;
    turbo::Union{Bool,Val}=Val(false),
    bumper::Union{Bool,Val}=Val(false),
    early_exit::Union{Bool,Val}=Val(true),
    buffer::Union{ArrayBuffer,Nothing}=nothing,
    use_fused::Union{Bool,Val}=Val(true),
)
    v_turbo = _to_bool_val(turbo)
    v_early_exit = _to_bool_val(early_exit)
    v_use_fused = _to_bool_val(use_fused)

    return EvalContext(v_turbo, Val(false), v_early_exit, buffer, v_use_fused)
end
@unstable @inline EvalContext(c::EvalContext; kws...) =
    EvalContext(; c.turbo, c.bumper, c.early_exit, c.buffer, c.use_fused, kws...)

Base.@deprecate_binding EvalOptions EvalContext

@unstable @inline _to_bool_val(x::Bool) = x ? Val(true) : Val(false)
@inline _to_bool_val(::Val{T}) where {T} = Val(T::Bool)

@inline use_fused(eval_context::EvalContext) = eval_context.use_fused isa Val{true}

@inline _kernels_validate(
    ::Type{T}, ::EvalContext{false,<:Any,true,<:Any,true}
) where {T<:_FUSED_VALID_FLOAT} = Val(true)
@inline _kernels_validate(::Type, ::EvalContext) = Val(false)

_copy(x) = copy(x)
_copy(::Nothing) = nothing
Base.copy(c::EvalContext) = EvalContext(c; buffer=_copy(c.buffer))

# A buffer holds arrays of one element type, and cannot serve an evaluation in another.
_buffer_of(::Type{T}, buffer::ArrayBuffer{<:AbstractMatrix{T}}) where {T} = buffer
_buffer_of(::Type{T}, buffer::ArrayBuffer{<:Vector{<:AbstractArray{T}}}) where {T} = buffer
_buffer_of(::Type, _) = nothing

@unstable function _process_deprecated_kws(eval_context, deprecated_kws)
    eval_options = get(deprecated_kws, :eval_options, nothing)
    turbo = get(deprecated_kws, :turbo, nothing)
    bumper = get(deprecated_kws, :bumper, nothing)
    if any(Base.Fix2(∉, (:eval_options, :turbo, :bumper)), keys(deprecated_kws))
        throw(ArgumentError("Invalid keyword argument(s): $(keys(deprecated_kws))"))
    end
    if haskey(deprecated_kws, :eval_options)
        Base.depwarn(
            "The `eval_options` keyword is deprecated; use `eval_context` instead.",
            :eval_tree_array,
        )
        @assert(
            eval_context === nothing,
            "Cannot use both `eval_context` and deprecated `eval_options`."
        )
        eval_context = eval_options
    end
    if turbo !== nothing || bumper !== nothing
        @assert(
            eval_context === nothing,
            "Cannot use both `eval_context` and deprecated flags `turbo` and `bumper`."
        )
        # TODO: We don't do a depwarn as it can GREATLY bottleneck the search speed.
    end
    if eval_context !== nothing
        return eval_context
    else
        return EvalContext(;
            turbo=turbo === nothing ? Val(false) : turbo,
            bumper=bumper === nothing ? Val(false) : bumper,
        )
    end
end

"""
    eval_tree_array(
        tree::AbstractExpressionNode{T},
        cX::AbstractMatrix{T},
        operators::OperatorEnum;
        eval_context::Union{EvalContext,Nothing}=nothing,
    ) where {T}

Evaluate a binary tree (equation) over a given input data matrix. The
operators contain all of the operators used. This function fuses doublets
and triplets of operations for lower memory usage.

# Arguments
- `tree::AbstractExpressionNode`: The root node of the tree to evaluate.
- `cX::AbstractMatrix{T}`: The input data to evaluate the tree on, with shape `[num_features, num_rows]`.
- `operators::OperatorEnum`: The operators used in the tree.
- `eval_context::Union{EvalContext,Nothing}`: See [`EvalContext`](@ref) for documentation
    on the different evaluation modes.


# Returns
- `(output, complete)::Tuple{AbstractVector{T}, Bool}`: the result,
    which is a 1D array, as well as if the evaluation completed
    successfully (true/false). A `false` complete means an infinity
    or nan was encountered, and a large loss should be assigned
    to the equation.

# Notes
This function can be represented by the following pseudocode:

```
def eval(current_node)
    if current_node is leaf
        return current_node.value
    elif current_node is degree 1
        return current_node.operator(eval(current_node.left_child))
    else
        return current_node.operator(eval(current_node.left_child), eval(current_node.right_child))
```
The bulk of the code is for optimizations and pre-emptive NaN/Inf checks,
which speed up evaluation significantly.
"""
function eval_tree_array(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    operators::OperatorEnum;
    eval_context::Union{EvalContext,Nothing}=nothing,
    _deprecated_kws...,
) where {T}
    _eval_context = _process_deprecated_kws(eval_context, _deprecated_kws)
    if _eval_context.turbo isa Val{true}
        @assert T in (Float32, Float64)
    end
    if _eval_context.turbo isa Val{true}
        _is_loopvectorization_loaded(0) ||
            error("Please load the LoopVectorization.jl package to use this feature.")
    end

    result = _eval_tree_array(tree, cX, operators, _eval_context)
    ok = if !result.ok
        false
    elseif _eval_context.early_exit isa Val{false} ||
        _kernels_validate(T, _eval_context) isa Val{true}
        true
    else
        is_valid_array(result.x)
    end
    return (result.x, ok)
end

function eval_tree_array(
    tree::AbstractExpressionNode{T}, cX::AbstractVector{T}, operators::OperatorEnum; kws...
) where {T}
    return eval_tree_array(tree, reshape(cX, (size(cX, 1), 1)), operators; kws...)
end

function eval_tree_array(
    tree::AbstractExpressionNode{T1},
    cX::AbstractMatrix{T2},
    operators::OperatorEnum;
    eval_context::Union{EvalContext,Nothing}=nothing,
    _deprecated_kws...,
) where {T1,T2}
    T = promote_type(T1, T2)
    tree = convert(with_type_parameters(typeof(tree), T), tree)
    cX = Base.Fix1(convert, T).(cX)
    c = _process_deprecated_kws(eval_context, _deprecated_kws)
    _eval_context = EvalContext(c; buffer=_buffer_of(T, c.buffer))
    return eval_tree_array(tree, cX, operators; eval_context=_eval_context)
end

# These are marked unstable due to issues discussed on
# https://github.com/JuliaLang/julia/issues/55147
@unstable function get_nops(
    ::Type{O}, ::Val{degree}
) where {OPS,O<:Union{OperatorEnum{OPS},GenericOperatorEnum{OPS}},degree}
    return degree > counttuple(OPS) ? 0 : counttuple(OPS.types[degree])
end

function _eval_tree_array(
    tree::AbstractExpressionNode{T,D},
    cX::AbstractMatrix{T},
    operators::OperatorEnum,
    eval_context::EvalContext,
)::ResultOk where {T,D}
    # First, we see if there are only constants in the tree - meaning
    # we can just return the constant result.
    if tree.degree == 0
        return deg0_eval(tree, cX, eval_context)
    elseif is_constant(tree)
        # Speed hack for constant trees.
        const_result =
            dispatch_constant_tree(tree, operators, eval_context.early_exit)::ResultOk{T}
        eval_context.early_exit isa Val{true} &&
            !const_result.ok &&
            return ResultOk(get_array(eval_context.buffer, cX, axes(cX, 2)), false)
        return ResultOk(
            get_filled_array(eval_context.buffer, const_result.x, cX, axes(cX, 2)), true
        )
    elseif tree.degree == 1
        op_idx = tree.op
        return dispatch_deg1_eval(tree, cX, op_idx, operators, eval_context)
    elseif D == 2 || tree.degree == 2
        op_idx = tree.op
        return dispatch_deg2_eval(tree, cX, op_idx, operators, eval_context)
    else
        return dispatch_degn_eval(tree, cX, operators, eval_context)
    end
end

@generated function degn_eval(
    cumulators::NTuple{N,<:AbstractVector{T}}, op::F, ::EvalContext{false,B,E,BUF,U}
)::ResultOk where {N,T,F,B,E,BUF,U}
    # Fast general implementation of `cumulators[1] .= op.(cumulators[1], cumulators[2], ...)`
    if E === true && U === true && T <: _FUSED_VALID_FLOAT && N >= 2
        quote
            Base.Cartesian.@nexprs($N, i -> cumulator_i = cumulators[i])
            acc = zero(T)
            @inbounds @simd for j in eachindex(cumulator_1)
                x = Base.Cartesian.@ncall($N, op, i -> cumulator_i[j])::T
                cumulator_1[j] = x
                acc += x
            end  # COV_EXCL_LINE
            return ResultOk(cumulator_1, is_valid(acc) || all(is_valid, cumulator_1))
        end
    elseif E === true && U === true && T <: _FUSED_VALID_FLOAT
        quote
            Base.Cartesian.@nexprs($N, i -> cumulator_i = cumulators[i])
            @inbounds @simd for j in eachindex(cumulator_1)
                cumulator_1[j] = Base.Cartesian.@ncall($N, op, i -> cumulator_i[j])::T
            end  # COV_EXCL_LINE
            return ResultOk(cumulator_1, is_valid_array(cumulator_1))
        end
    else
        quote
            Base.Cartesian.@nexprs($N, i -> cumulator_i = cumulators[i])
            @inbounds @simd for j in eachindex(cumulator_1)
                cumulator_1[j] = Base.Cartesian.@ncall($N, op, i -> cumulator_i[j])::T
            end  # COV_EXCL_LINE
            return ResultOk(cumulator_1, true)
        end
    end
end

function deg2_eval(
    cumulator_l::AbstractVector{T},
    cumulator_r::AbstractVector{T},
    op::F,
    eval_context::EvalContext,
)::ResultOk where {T,F}
    return degn_eval((cumulator_l, cumulator_r), op, eval_context)
end

function deg1_eval(
    cumulator::AbstractVector{T}, op::F, eval_context::EvalContext
)::ResultOk where {T,F}
    return degn_eval((cumulator,), op, eval_context)
end

function deg0_eval(
    tree::AbstractExpressionNode{T}, cX::AbstractMatrix{T}, eval_context::EvalContext
)::ResultOk where {T}
    if tree.constant
        return ResultOk(
            get_filled_array(eval_context.buffer, tree.val, cX, axes(cX, 2)),
            eval_context.early_exit isa Val{false} || is_valid(tree.val),
        )
    else
        checkbounds(cX, tree.feature, :)
        if _kernels_validate(T, eval_context) isa Val{true} &&
            cX isa FeatureMajorMatrix{T} &&
            eval_context.buffer isa ArrayBuffer
            out = get_array(eval_context.buffer, cX, axes(cX, 2))
            n = size(cX.data, 1)
            offset = (Int(tree.feature) - 1) * n
            acc = zero(T)
            @inbounds @simd for j in 1:n
                v = cX.data[offset + j]
                out[j] = v
                acc += v
            end
            return ResultOk(out, is_valid(acc) || all(is_valid, out))
        end
        arr = get_feature_array(eval_context.buffer, cX, tree.feature)
        ok = if _kernels_validate(T, eval_context) isa Val{true}
            is_valid_array(arr)
        else
            true
        end
        return ResultOk(arr, ok)
    end
end

# This is used for type stability, since Julia will fail inference
# when the operator list is empty, even if that node type never appears
@inline function get_op(
    operators::AbstractOperatorEnum, ::Val{degree}, ::Val{i}
) where {degree,i}
    ops = operators[degree]
    if isempty(ops)
        error(
            lazy"Invalid access: a node has degree $degree, but no operators were passed for this degree.",
        )
    else
        return ops[i]
    end
end

# TODO: Hack to fix type instability in some branches that can't be inferred.
# It does this using the other branches, which _can_ be inferred.
@unstable function _get_return_type(tree, cX, eval_context)
    return Core.Compiler.return_type(deg0_eval, typeof((tree, cX, eval_context)))
end

# This basically forms an if statement over the operators for the degree.
function inner_dispatch_degn_eval(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    ::Val{degree},
    operators::OperatorEnum,
    eval_context::EvalContext,
) where {T,degree}
    return _inner_dispatch_degn_eval(
        tree, cX, Val(degree), operators, eval_context
    )::(_get_return_type(tree, cX, eval_context))
end
@generated function _inner_dispatch_degn_eval(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    ::Val{degree},
    operators::O,
    eval_context::EvalContext,
) where {T,degree,O<:OperatorEnum}
    nops = get_nops(O, Val(degree))
    return quote
        cs = get_children(tree, Val($degree))
        Base.Cartesian.@nexprs(  # COV_EXCL_LINE
            $degree,
            i -> begin  # COV_EXCL_LINE
                result_i = _eval_tree_array(cs[i], cX, operators, eval_context)
                !result_i.ok && return result_i
                @return_on_nonfinite_array(eval_context, result_i.x)
            end
        )
        op_idx = tree.op
        cumulators = Base.Cartesian.@ntuple($degree, i -> result_i.x)
        Base.Cartesian.@nif(
            $nops,
            i -> i == op_idx,  # COV_EXCL_LINE
            i -> begin  # COV_EXCL_LINE
                degn_eval(cumulators, get_op(operators, Val($degree), Val(i)), eval_context)
            end,
        )
    end
end

# This forms an if statement over the degree of a given node.
@generated function dispatch_degn_eval(
    tree::AbstractExpressionNode{T,D},
    cX::AbstractMatrix{T},
    operators::OperatorEnum,
    eval_context::EvalContext,
) where {T,D}
    return quote
        # If statement over degrees
        degree = tree.degree
        return Base.Cartesian.@nif(
            $D,
            d -> d == degree,  # COV_EXCL_LINE
            d -> begin  # COV_EXCL_LINE
                inner_dispatch_degn_eval(tree, cX, Val(d), operators, eval_context)
            end,
        )
    end
end
@generated function dispatch_deg2_eval(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    op_idx::Integer,
    operators::OperatorEnum,
    eval_context::EvalContext,
) where {T}
    nbin = get_nops(operators, Val(2))
    long_compilation_time = nbin > OPERATOR_LIMIT_BEFORE_SLOWDOWN
    supports_branch_fusion = T <: Number
    if long_compilation_time
        return quote
            result_l = _eval_tree_array(get_child(tree, 1), cX, operators, eval_context)
            !result_l.ok && return result_l
            @return_on_nonfinite_array(eval_context, result_l.x)
            result_r = _eval_tree_array(get_child(tree, 2), cX, operators, eval_context)
            !result_r.ok && return result_r
            @return_on_nonfinite_array(eval_context, result_r.x)
            # op(x, y), for any x or y
            deg2_eval(result_l.x, result_r.x, operators.binops[op_idx], eval_context)
        end
    end
    return quote
        fused = use_fused(eval_context)
        return Base.Cartesian.@nif(
            $nbin,
            i -> i == op_idx,  # COV_EXCL_LINE
            i -> let op = operators.binops[i]  # COV_EXCL_LINE
                if fused && get_child(tree, 1).degree == 0 && get_child(tree, 2).degree == 0
                    deg2_l0_r0_eval(tree, cX, op, eval_context)
                elseif fused && get_child(tree, 2).degree == 0
                    left = get_child(tree, 1)
                    if $supports_branch_fusion &&
                        left.degree == 2 &&
                        get_child(left, 1).degree == 0 &&
                        get_child(left, 2).degree == 0
                        dispatch_deg2_branch0_eval(
                            tree,
                            cX,
                            op,
                            left.op,
                            operators.binops,
                            Val(:left),
                            eval_context,
                        )
                    else
                        result_l = _eval_tree_array(left, cX, operators, eval_context)
                        !result_l.ok && return result_l
                        @return_on_nonfinite_array(eval_context, result_l.x)
                        # op(x, y), where y is a constant or variable but x is not.
                        deg2_r0_eval(tree, result_l.x, cX, op, eval_context)
                    end
                elseif fused && get_child(tree, 1).degree == 0
                    right = get_child(tree, 2)
                    if $supports_branch_fusion &&
                        right.degree == 2 &&
                        get_child(right, 1).degree == 0 &&
                        get_child(right, 2).degree == 0
                        dispatch_deg2_branch0_eval(
                            tree,
                            cX,
                            op,
                            right.op,
                            operators.binops,
                            Val(:right),
                            eval_context,
                        )
                    else
                        result_r = _eval_tree_array(right, cX, operators, eval_context)
                        !result_r.ok && return result_r
                        @return_on_nonfinite_array(eval_context, result_r.x)
                        # op(x, y), where x is a constant or variable but y is not.
                        deg2_l0_eval(tree, result_r.x, cX, op, eval_context)
                    end
                else
                    result_l = _eval_tree_array(get_child(tree, 1), cX, operators, eval_context)
                    !result_l.ok && return result_l
                    @return_on_nonfinite_array(eval_context, result_l.x)
                    result_r = _eval_tree_array(
                        get_child(tree, 2), cX, operators, eval_context
                    )
                    !result_r.ok && return result_r
                    @return_on_nonfinite_array(eval_context, result_r.x)
                    # op(x, y), for any x or y
                    deg2_eval(result_l.x, result_r.x, op, eval_context)
                end
            end
        )
    end
end

@generated function dispatch_deg2_branch0_eval(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    op::F,
    branch_op_idx::Integer,
    binops,
    side_val::Val{side},
    eval_context::EvalContext,
) where {T,F,side}
    nbin = counttuple(binops)
    quote
        Base.Cartesian.@nif(
            $nbin,
            i -> i == branch_op_idx,  # COV_EXCL_LINE
            i -> begin  # COV_EXCL_LINE
                deg2_branch0_eval(tree, cX, op, binops[i], side_val, eval_context)
            end,
        )
    end
end
@generated function dispatch_deg1_eval(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    op_idx::Integer,
    operators::OperatorEnum,
    eval_context::EvalContext,
) where {T}
    nuna = get_nops(operators, Val(1))
    long_compilation_time = nuna > OPERATOR_LIMIT_BEFORE_SLOWDOWN
    if long_compilation_time
        return quote
            result = _eval_tree_array(get_child(tree, 1), cX, operators, eval_context)
            !result.ok && return result
            @return_on_nonfinite_array(eval_context, result.x)
            deg1_eval(result.x, operators.unaops[op_idx], eval_context)
        end
    end
    # This @nif lets us generate an if statement over choice of operator,
    # which means the compiler will be able to completely avoid type inference on operators.
    return quote
        fused = use_fused(eval_context)
        Base.Cartesian.@nif(
            $nuna,
            i -> i == op_idx,  # COV_EXCL_LINE
            i -> let op = operators.unaops[i]  # COV_EXCL_LINE
                if fused &&
                    get_child(tree, 1).degree == 2 &&
                    get_child(get_child(tree, 1), 1).degree == 0 &&
                    get_child(get_child(tree, 1), 2).degree == 0
                    # op(op2(x, y)), where x, y, z are constants or variables.
                    l_op_idx = get_child(tree, 1).op
                    dispatch_deg1_l2_ll0_lr0_eval(
                        tree, cX, op, l_op_idx, operators.binops, eval_context
                    )
                elseif fused &&
                    get_child(tree, 1).degree == 1 &&
                    get_child(get_child(tree, 1), 1).degree == 0
                    # op(op2(x)), where x is a constant or variable.
                    l_op_idx = get_child(tree, 1).op
                    dispatch_deg1_l1_ll0_eval(
                        tree, cX, op, l_op_idx, operators.unaops, eval_context
                    )
                else
                    # op(x), for any x.
                    result = _eval_tree_array(get_child(tree, 1), cX, operators, eval_context)
                    !result.ok && return result
                    @return_on_nonfinite_array(eval_context, result.x)
                    deg1_eval(result.x, op, eval_context)
                end
            end
        )
    end
end
@generated function dispatch_deg1_l2_ll0_lr0_eval(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    op::F,
    l_op_idx::Integer,
    binops,
    eval_context::EvalContext,
) where {T,F}
    nbin = counttuple(binops)
    # (Note this is only called from dispatch_deg1_eval, which has already
    # checked for long compilation times, so we don't need to check here)
    quote
        Base.Cartesian.@nif(
            $nbin,
            j -> j == l_op_idx,  # COV_EXCL_LINE
            j -> let op_l = binops[j]  # COV_EXCL_LINE
                deg1_l2_ll0_lr0_eval(tree, cX, op, op_l, eval_context)
            end,
        )
    end
end
@generated function dispatch_deg1_l1_ll0_eval(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    op::F,
    l_op_idx::Integer,
    unaops,
    eval_context::EvalContext,
)::ResultOk where {T,F}
    nuna = counttuple(unaops)
    quote
        Base.Cartesian.@nif(
            $nuna,
            j -> j == l_op_idx,  # COV_EXCL_LINE
            j -> let op_l = unaops[j]  # COV_EXCL_LINE
                deg1_l1_ll0_eval(tree, cX, op, op_l, eval_context)
            end,
        )
    end
end

function deg1_l2_ll0_lr0_eval(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    op::F,
    op_l::F2,
    eval_context::EvalContext{false},
) where {T,F,F2}
    index_style = IndexStyle(typeof(cX))
    early_exit = eval_context.early_exit isa Val{true}
    validate = _kernels_validate(T, eval_context) isa Val{true}
    if get_child(get_child(tree, 1), 1).constant &&
        get_child(get_child(tree, 1), 2).constant
        val_ll = get_child(get_child(tree, 1), 1).val
        val_lr = get_child(get_child(tree, 1), 2).val
        @return_on_nonfinite_val(eval_context, val_ll, cX)
        @return_on_nonfinite_val(eval_context, val_lr, cX)
        x_l = op_l(val_ll, val_lr)::T
        @return_on_nonfinite_val(eval_context, x_l, cX)
        x = op(x_l)::T
        @return_on_nonfinite_val(eval_context, x, cX)
        return ResultOk(get_filled_array(eval_context.buffer, x, cX, axes(cX, 2)), true)
    elseif get_child(get_child(tree, 1), 1).constant
        val_ll = get_child(get_child(tree, 1), 1).val
        @return_on_nonfinite_val(eval_context, val_ll, cX)
        feature_lr = get_child(get_child(tree, 1), 2).feature
        input_lr_index = first_feature_index(cX, feature_lr)
        fstride = feature_stride(cX)
        cumulator = get_array(eval_context.buffer, cX, axes(cX, 2))
        @inbounds @simd for j in axes(cX, 2)
            x_l =
                op_l(val_ll, feature_at(cX, input_lr_index, feature_lr, j, index_style))::T
            x = early_exit && !is_valid(x_l) ? x_l : op(x_l)::T
            cumulator[j] = x
            input_lr_index += fstride
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, validate ? is_valid_array(cumulator) : true)
    elseif get_child(get_child(tree, 1), 2).constant
        feature_ll = get_child(get_child(tree, 1), 1).feature
        input_ll_index = first_feature_index(cX, feature_ll)
        fstride = feature_stride(cX)
        val_lr = get_child(get_child(tree, 1), 2).val
        @return_on_nonfinite_val(eval_context, val_lr, cX)
        cumulator = get_array(eval_context.buffer, cX, axes(cX, 2))
        @inbounds @simd for j in axes(cX, 2)
            x_l =
                op_l(feature_at(cX, input_ll_index, feature_ll, j, index_style), val_lr)::T
            x = early_exit && !is_valid(x_l) ? x_l : op(x_l)::T
            cumulator[j] = x
            input_ll_index += fstride
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, validate ? is_valid_array(cumulator) : true)
    else
        feature_ll = get_child(get_child(tree, 1), 1).feature
        feature_lr = get_child(get_child(tree, 1), 2).feature
        input_ll_index = first_feature_index(cX, feature_ll)
        input_lr_index = first_feature_index(cX, feature_lr)
        fstride = feature_stride(cX)
        cumulator = get_array(eval_context.buffer, cX, axes(cX, 2))
        @inbounds @simd for j in axes(cX, 2)
            x_l = op_l(
                feature_at(cX, input_ll_index, feature_ll, j, index_style),
                feature_at(cX, input_lr_index, feature_lr, j, index_style),
            )::T
            x = early_exit && !is_valid(x_l) ? x_l : op(x_l)::T
            cumulator[j] = x
            input_ll_index += fstride
            input_lr_index += fstride
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, validate ? is_valid_array(cumulator) : true)
    end
end

# op(op2(x)) for x variable or constant
function deg1_l1_ll0_eval(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    op::F,
    op_l::F2,
    eval_context::EvalContext{false},
) where {T,F,F2}
    index_style = IndexStyle(typeof(cX))
    early_exit = eval_context.early_exit isa Val{true}
    validate = _kernels_validate(T, eval_context) isa Val{true}
    if get_child(get_child(tree, 1), 1).constant
        val_ll = get_child(get_child(tree, 1), 1).val
        @return_on_nonfinite_val(eval_context, val_ll, cX)
        x_l = op_l(val_ll)::T
        @return_on_nonfinite_val(eval_context, x_l, cX)
        x = op(x_l)::T
        @return_on_nonfinite_val(eval_context, x, cX)
        return ResultOk(get_filled_array(eval_context.buffer, x, cX, axes(cX, 2)), true)
    else
        feature_ll = get_child(get_child(tree, 1), 1).feature
        input_ll_index = first_feature_index(cX, feature_ll)
        fstride = feature_stride(cX)
        cumulator = get_array(eval_context.buffer, cX, axes(cX, 2))
        @inbounds @simd for j in axes(cX, 2)
            x_l = op_l(feature_at(cX, input_ll_index, feature_ll, j, index_style))::T
            x = early_exit && !is_valid(x_l) ? x_l : op(x_l)::T
            cumulator[j] = x
            input_ll_index += fstride
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, validate ? is_valid_array(cumulator) : true)
    end
end

@inline function _fused_binary3(
    op::F, branch_op::F2, x1::T, x2::T, x3::T, ::Val{:left}, ::Val{early_exit}
) where {T<:Number,F,F2,early_exit}
    branch_x = branch_op(x1, x2)::T
    return if early_exit && (!is_valid(branch_x) || !is_valid(x3))
        is_valid(branch_x) ? x3 : branch_x
    else
        op(branch_x, x3)::T
    end
end

@inline function _fused_binary3(
    op::F, branch_op::F2, x1::T, x2::T, x3::T, ::Val{:right}, ::Val{early_exit}
) where {T<:Number,F,F2,early_exit}
    branch_x = branch_op(x2, x3)::T
    return if early_exit && (!is_valid(x1) || !is_valid(branch_x))
        is_valid(x1) ? branch_x : x1
    else
        op(x1, branch_x)::T
    end
end

@noinline function branch0_leaves(
    tree::AbstractExpressionNode{T}, ::Val{side}, ::Val{early_exit}
) where {T,side,early_exit}
    branch = side === :left ? get_child(tree, 1) : get_child(tree, 2)
    leaves = if side === :left
        (get_child(branch, 1), get_child(branch, 2), get_child(tree, 2))
    else
        (get_child(tree, 1), get_child(branch, 1), get_child(branch, 2))
    end
    ok = !(early_exit && any(leaf -> leaf.constant && !is_valid(leaf.val), leaves))
    features = map(leaf -> leaf.constant ? one(UInt16) : leaf.feature, leaves)
    values = map(leaf -> leaf.constant ? leaf.val : zero(T), leaves)
    bounds = map(leaf -> leaf.constant ? -1 : typemax(Int), leaves)
    return ok, features, values, bounds
end

function deg2_branch0_eval(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    op::F,
    branch_op::F2,
    ::Val{side},
    eval_context::EvalContext{false},
) where {T<:Number,F,F2,side}
    index_style = IndexStyle(typeof(cX))
    ok, features, values, bounds = branch0_leaves(tree, Val(side), eval_context.early_exit)
    cumulator = get_array(eval_context.buffer, cX, axes(cX, 2))
    ok || return ResultOk(cumulator, false)
    feature1, feature2, feature3 = features
    value1, value2, value3 = values
    bound1, bound2, bound3 = bounds
    input1_index = first_feature_index(cX, feature1)
    input2_index = first_feature_index(cX, feature2)
    input3_index = first_feature_index(cX, feature3)
    fstride = feature_stride(cX)
    constant1, constant2, constant3 = map(==(-1), bounds)
    if side === :left && constant1 && constant2
        val_branch = branch_op(value1, value2)::T
        @return_on_nonfinite_val(eval_context, val_branch, cX)
    elseif side === :right && constant2 && constant3
        val_branch = branch_op(value2, value3)::T
        @return_on_nonfinite_val(eval_context, val_branch, cX)
    end
    side_val = Val(side)
    early_exit = eval_context.early_exit
    first_sample = first(axes(cX, 2))
    if _kernels_validate(T, eval_context) isa Val{true}
        acc = zero(T)
        @inbounds @simd for j in axes(cX, 2)
            offset = j - first_sample
            x1 = ifelse(
                offset > bound1,
                value1,
                feature_at(cX, input1_index, feature1, j, index_style),
            )
            x2 = ifelse(
                offset > bound2,
                value2,
                feature_at(cX, input2_index, feature2, j, index_style),
            )
            x3 = ifelse(
                offset > bound3,
                value3,
                feature_at(cX, input3_index, feature3, j, index_style),
            )
            x = _fused_binary3(op, branch_op, x1, x2, x3, side_val, early_exit)
            cumulator[j] = x
            acc += x
            input1_index += fstride
            input2_index += fstride
            input3_index += fstride
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, is_valid(acc) || all(is_valid, cumulator))
    end
    @inbounds @simd for j in axes(cX, 2)
        offset = j - first_sample
        x1 = ifelse(
            offset > bound1, value1, feature_at(cX, input1_index, feature1, j, index_style)
        )
        x2 = ifelse(
            offset > bound2, value2, feature_at(cX, input2_index, feature2, j, index_style)
        )
        x3 = ifelse(
            offset > bound3, value3, feature_at(cX, input3_index, feature3, j, index_style)
        )
        cumulator[j] = _fused_binary3(op, branch_op, x1, x2, x3, side_val, early_exit)
        input1_index += fstride
        input2_index += fstride
        input3_index += fstride
    end  # COV_EXCL_LINE
    return ResultOk(cumulator, true)
end

# op(x, y), for x, y either constants or variables.
function deg2_l0_r0_eval(
    tree::AbstractExpressionNode{T},
    cX::AbstractMatrix{T},
    op::F,
    eval_context::EvalContext{false},
) where {T,F}
    index_style = IndexStyle(typeof(cX))
    validate = _kernels_validate(T, eval_context) isa Val{true}
    if get_child(tree, 1).constant && get_child(tree, 2).constant
        val_l = get_child(tree, 1).val
        @return_on_nonfinite_val(eval_context, val_l, cX)
        val_r = get_child(tree, 2).val
        @return_on_nonfinite_val(eval_context, val_r, cX)
        x = op(val_l, val_r)::T
        @return_on_nonfinite_val(eval_context, x, cX)
        return ResultOk(get_filled_array(eval_context.buffer, x, cX, axes(cX, 2)), true)
    elseif get_child(tree, 1).constant
        cumulator = get_array(eval_context.buffer, cX, axes(cX, 2))
        val_l = get_child(tree, 1).val
        @return_on_nonfinite_val(eval_context, val_l, cX)
        feature_r = get_child(tree, 2).feature
        input_r_index = first_feature_index(cX, feature_r)
        fstride = feature_stride(cX)
        if validate
            acc = zero(T)
            @inbounds @simd for j in axes(cX, 2)
                x = op(val_l, feature_at(cX, input_r_index, feature_r, j, index_style))::T
                cumulator[j] = x
                acc += x
                input_r_index += fstride
            end  # COV_EXCL_LINE
            return ResultOk(cumulator, is_valid(acc) || all(is_valid, cumulator))
        end
        @inbounds @simd for j in axes(cX, 2)
            x = op(val_l, feature_at(cX, input_r_index, feature_r, j, index_style))::T
            cumulator[j] = x
            input_r_index += fstride
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, true)
    elseif get_child(tree, 2).constant
        cumulator = get_array(eval_context.buffer, cX, axes(cX, 2))
        feature_l = get_child(tree, 1).feature
        input_l_index = first_feature_index(cX, feature_l)
        fstride = feature_stride(cX)
        val_r = get_child(tree, 2).val
        @return_on_nonfinite_val(eval_context, val_r, cX)
        if validate
            acc = zero(T)
            @inbounds @simd for j in axes(cX, 2)
                x = op(feature_at(cX, input_l_index, feature_l, j, index_style), val_r)::T
                cumulator[j] = x
                acc += x
                input_l_index += fstride
            end  # COV_EXCL_LINE
            return ResultOk(cumulator, is_valid(acc) || all(is_valid, cumulator))
        end
        @inbounds @simd for j in axes(cX, 2)
            x = op(feature_at(cX, input_l_index, feature_l, j, index_style), val_r)::T
            cumulator[j] = x
            input_l_index += fstride
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, true)
    else
        cumulator = get_array(eval_context.buffer, cX, axes(cX, 2))
        feature_l = get_child(tree, 1).feature
        feature_r = get_child(tree, 2).feature
        input_l_index = first_feature_index(cX, feature_l)
        input_r_index = first_feature_index(cX, feature_r)
        fstride = feature_stride(cX)
        if validate
            acc = zero(T)
            @inbounds @simd for j in axes(cX, 2)
                x = op(
                    feature_at(cX, input_l_index, feature_l, j, index_style),
                    feature_at(cX, input_r_index, feature_r, j, index_style),
                )::T
                cumulator[j] = x
                acc += x
                input_l_index += fstride
                input_r_index += fstride
            end  # COV_EXCL_LINE
            return ResultOk(cumulator, is_valid(acc) || all(is_valid, cumulator))
        end
        @inbounds @simd for j in axes(cX, 2)
            x = op(
                feature_at(cX, input_l_index, feature_l, j, index_style),
                feature_at(cX, input_r_index, feature_r, j, index_style),
            )::T
            cumulator[j] = x
            input_l_index += fstride
            input_r_index += fstride
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, true)
    end
end

# op(x, y), where y is a constant or variable but x is not.
function deg2_l0_eval(
    tree::AbstractExpressionNode{T},
    cumulator::AbstractVector{T},
    cX::AbstractArray{T},
    op::F,
    eval_context::EvalContext{false},
) where {T,F}
    index_style = IndexStyle(typeof(cX))
    validate = _kernels_validate(T, eval_context) isa Val{true}
    if get_child(tree, 1).constant
        val = get_child(tree, 1).val
        @return_on_nonfinite_val(eval_context, val, cX)
        if validate
            acc = zero(T)
            @inbounds @simd for j in eachindex(cumulator)
                x = op(val, cumulator[j])::T
                cumulator[j] = x
                acc += x
            end  # COV_EXCL_LINE
            return ResultOk(cumulator, is_valid(acc) || all(is_valid, cumulator))
        end
        @inbounds @simd for j in eachindex(cumulator)
            x = op(val, cumulator[j])::T
            cumulator[j] = x
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, true)
    else
        feature = get_child(tree, 1).feature
        input_index = first_feature_index(cX, feature)
        fstride = feature_stride(cX)
        if validate
            acc = zero(T)
            @inbounds @simd for j in eachindex(cumulator)
                x = op(
                    feature_at(cX, input_index, feature, j, index_style), cumulator[j]
                )::T
                cumulator[j] = x
                acc += x
                input_index += fstride
            end  # COV_EXCL_LINE
            return ResultOk(cumulator, is_valid(acc) || all(is_valid, cumulator))
        end
        @inbounds @simd for j in eachindex(cumulator)
            x = op(feature_at(cX, input_index, feature, j, index_style), cumulator[j])::T
            cumulator[j] = x
            input_index += fstride
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, true)
    end
end

# op(x, y) for x arbitrary, y variable/constant
function deg2_r0_eval(
    tree::AbstractExpressionNode{T},
    cumulator::AbstractVector{T},
    cX::AbstractArray{T},
    op::F,
    eval_context::EvalContext{false},
) where {T,F}
    index_style = IndexStyle(typeof(cX))
    validate = _kernels_validate(T, eval_context) isa Val{true}
    if get_child(tree, 2).constant
        val = get_child(tree, 2).val
        @return_on_nonfinite_val(eval_context, val, cX)
        if validate
            acc = zero(T)
            @inbounds @simd for j in eachindex(cumulator)
                x = op(cumulator[j], val)::T
                cumulator[j] = x
                acc += x
            end  # COV_EXCL_LINE
            return ResultOk(cumulator, is_valid(acc) || all(is_valid, cumulator))
        end
        @inbounds @simd for j in eachindex(cumulator)
            x = op(cumulator[j], val)::T
            cumulator[j] = x
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, true)
    else
        feature = get_child(tree, 2).feature
        input_index = first_feature_index(cX, feature)
        fstride = feature_stride(cX)
        if validate
            acc = zero(T)
            @inbounds @simd for j in eachindex(cumulator)
                x = op(
                    cumulator[j], feature_at(cX, input_index, feature, j, index_style)
                )::T
                cumulator[j] = x
                acc += x
                input_index += fstride
            end  # COV_EXCL_LINE
            return ResultOk(cumulator, is_valid(acc) || all(is_valid, cumulator))
        end
        @inbounds @simd for j in eachindex(cumulator)
            x = op(cumulator[j], feature_at(cX, input_index, feature, j, index_style))::T
            cumulator[j] = x
            input_index += fstride
        end  # COV_EXCL_LINE
        return ResultOk(cumulator, true)
    end
end

"""
    dispatch_constant_tree(tree::AbstractExpressionNode{T}, operators::OperatorEnum, v_early_exit::Val{early_exit}=Val(true))

Evaluate a tree which is assumed to not contain any variable nodes. This
gives better performance, as we do not need to perform computation
over an entire array when the values are all the same. With `v_early_exit=Val(false)`,
invalid intermediate values do not stop the evaluation.
"""
@generated function dispatch_constant_tree(
    tree::AbstractExpressionNode{T,D},
    operators::OperatorEnum,
    v_early_exit::Val{early_exit}=Val(true),
) where {T,D,early_exit}
    quote
        deg = tree.degree
        deg == 0 && return deg0_eval_constant(tree)
        Base.Cartesian.@nif(
            $D,
            i -> i == deg,  # COV_EXCL_LINE
            i -> begin  # COV_EXCL_LINE
                inner_dispatch_degn_eval_constant(tree, Val(i), operators, v_early_exit)
            end,
        )
    end
end

# Now that we have the degree, we can get the operator
@generated function inner_dispatch_degn_eval_constant(
    tree::AbstractExpressionNode{T},
    ::Val{degree},
    operators::OperatorEnum,
    v_early_exit::Val{early_exit},
) where {T,degree,early_exit}
    nops = get_nops(operators, Val(degree))
    get_inputs = quote
        cs = get_children(tree, Val($degree))
        Base.Cartesian.@nexprs(  # COV_EXCL_LINE
            $degree,
            i -> begin  # COV_EXCL_LINE
                result_i = dispatch_constant_tree(cs[i], operators, v_early_exit)
                early_exit && !result_i.ok && return result_i
                input_i = result_i.x
            end
        )
        inputs = Base.Cartesian.@ntuple($degree, i -> input_i)
    end
    if nops > OPERATOR_LIMIT_BEFORE_SLOWDOWN
        return quote
            $get_inputs
            op_idx = tree.op
            degn_eval_constant(inputs, operators[$degree][op_idx])::ResultOk{T}
        end
    else
        return quote
            $get_inputs
            op_idx = tree.op
            Base.Cartesian.@nif(
                $nops,
                i -> i == op_idx,  # COV_EXCL_LINE
                i -> begin  # COV_EXCL_LINE
                    degn_eval_constant(
                        inputs, get_op(operators, Val($degree), Val(i))
                    )::ResultOk{T}
                end,
            )
        end
    end
end

@inline function deg0_eval_constant(tree::AbstractExpressionNode{T}) where {T}
    output = tree.val
    return ResultOk(output, is_valid(output))::ResultOk{T}
end

function degn_eval_constant(inputs::Tuple{T,Vararg{T}}, op::F) where {T,F}
    output = op(inputs...)::T
    return ResultOk(output, is_valid(output))::ResultOk{T}
end

"""
    differentiable_eval_tree_array(tree::AbstractExpressionNode, cX::AbstractMatrix, operators::OperatorEnum)

Evaluate an expression tree in a way that can be auto-differentiated.
"""
function differentiable_eval_tree_array(
    tree::AbstractExpressionNode{T1}, cX::AbstractMatrix{T}, operators::OperatorEnum
) where {T<:Number,T1}
    result = _differentiable_eval_tree_array(tree, cX, operators)
    return (result.x, result.ok)
end

@generated function _differentiable_eval_tree_array(
    tree::AbstractExpressionNode{T1,D}, cX::AbstractMatrix{T}, operators::OperatorEnum
)::ResultOk where {T<:Number,T1,D}
    quote
        tree.degree == 0 && return deg0_diff_eval(tree, cX, operators)
        op_idx = tree.op
        deg = tree.degree
        Base.Cartesian.@nif(
            $D,
            i -> i == deg,  # COV_EXCL_LINE
            i -> begin  # COV_EXCL_LINE
                dispatch_degn_diff_eval(tree, cX, op_idx, Val(i), operators)
            end,
        )
    end
end

function deg0_diff_eval(
    tree::AbstractExpressionNode{T1}, cX::AbstractMatrix{T}, operators::OperatorEnum
)::ResultOk where {T<:Number,T1}
    if tree.constant
        ResultOk(fill_similar(one(T), cX, axes(cX, 2)) .* tree.val, is_valid(tree.val))
    else
        out = cX[tree.feature, :]
        ResultOk(out, is_valid_array(out))
    end
end

function degn_diff_eval(cumulators::C, op::F) where {C<:Tuple,F}
    out = op.(cumulators...)
    return ResultOk(out, all(isfinite, out))
end

@generated function dispatch_degn_diff_eval(
    tree::AbstractExpressionNode{T1,D},
    cX::AbstractMatrix{T},
    op_idx::Integer,
    ::Val{degree},
    operators::OperatorEnum,
) where {T<:Number,T1,D,degree}
    nops = get_nops(operators, Val(degree))
    quote
        cs = get_children(tree, Val($degree))
        Base.Cartesian.@nexprs(  # COV_EXCL_LINE
            $degree,
            i -> begin  # COV_EXCL_LINE
                cumulator_i =
                    let result = _differentiable_eval_tree_array(cs[i], cX, operators)
                        !result.ok && return result
                        result.x
                    end
            end
        )
        cumulators = Base.Cartesian.@ntuple($degree, i -> cumulator_i)
        Base.Cartesian.@nif(
            $nops,
            i -> i == op_idx,  # COV_EXCL_LINE
            i -> begin  # COV_EXCL_LINE
                degn_diff_eval(cumulators, get_op(operators, Val($degree), Val(i)))
            end,
        )
    end
end

"""
    eval_tree_array(tree::AbstractExpressionNode, cX::AbstractMatrix, operators::GenericOperatorEnum; throw_errors::Bool=true)

Evaluate a generic binary tree (equation) over a given input data,
whatever that input data may be. The `operators` enum contains all
of the operators used. Unlike `eval_tree_array` with the normal
`OperatorEnum`, the array `cX` is sliced only along the first dimension.
i.e., if `cX` is a vector, then the output of a feature node
will be a scalar. If `cX` is a 3D tensor, then the output
of a feature node will be a 2D tensor.
Note also that `tree.feature` will index along the first axis of `cX`.

However, there is no requirement about input and output types in general.
You may set up your tree such that some operator nodes work on tensors, while
other operator nodes work on scalars. `eval_tree_array` will simply
return `nothing` if a given operator is not defined for the given input type.

This function can be represented by the following pseudocode:

```
function eval(current_node)
    if current_node is leaf
        return current_node.value
    elif current_node is degree 1
        return current_node.operator(eval(current_node.left_child))
    else
        return current_node.operator(eval(current_node.left_child), eval(current_node.right_child))
```

# Arguments
- `tree::AbstractExpressionNode`: The root node of the tree to evaluate.
- `cX::AbstractArray`: The input data to evaluate the tree on.
- `operators::GenericOperatorEnum`: The operators used in the tree.
- `throw_errors::Bool=true`: Whether to throw errors
    if they occur during evaluation. Otherwise,
    MethodErrors will be caught before they happen and 
    evaluation will return `nothing`,
    rather than throwing an error. This is useful in cases
    where you are unsure if a particular tree is valid or not,
    and would prefer to work with `nothing` as an output.

# Returns
- `(output, complete)::Tuple{Any, Bool}`: the result,
    as well as if the evaluation completed successfully (true/false).
    If evaluation failed, `nothing` will be returned for the first argument.
    A `false` complete means an operator was called on input types
    that it was not defined for.
"""
@unstable function eval_tree_array(
    tree::AbstractExpressionNode{T1},
    cX::AbstractArray{T2,N},
    operators::GenericOperatorEnum;
    throw_errors::Union{Val,Bool}=Val(true),
) where {T1,T2,N}
    v_throw_errors = _to_bool_val(throw_errors)
    try
        return _eval_tree_array_generic(tree, cX, operators, v_throw_errors)
    catch e
        if v_throw_errors isa Val{false}
            return nothing, false
        end
        tree_s = string_tree(tree, operators)
        error_msg = "Failed to evaluate tree $(tree_s)."
        if isa(e, MethodError)
            error_msg *= (
                " Note that you can efficiently skip MethodErrors" *
                " beforehand by passing `throw_errors=false` to " *
                " `eval_tree_array`."
            )
        end
        throw(ErrorException(error_msg))
    end
end

@generated function _eval_tree_array_generic(
    tree::AbstractExpressionNode{T1,D},
    cX::AbstractArray{T2,N},
    operators::GenericOperatorEnum,
    ::Val{throw_errors},
) where {T1,D,T2,N,throw_errors}
    quote
        tree.degree == 0 && return deg0_eval_generic(tree, cX)
        op_idx = tree.op
        deg = tree.degree
        Base.Cartesian.@nif(
            $D,
            i -> i == deg,  # COV_EXCL_LINE
            i -> begin  # COV_EXCL_LINE
                dispatch_degn_eval_generic(
                    tree, cX, op_idx, Val(i), operators, Val(throw_errors)
                )
            end,
        )
    end
end

@unstable function deg0_eval_generic(
    tree::AbstractExpressionNode{T1}, cX::AbstractArray{T2,N}
) where {T1,T2,N}
    if tree.constant
        if N == 1
            return (tree.val::T1), true
        else
            return fill(tree.val::T1, size(cX)[2:N]), true
        end
    else
        if N == 1
            return (cX[tree.feature]), true
        else
            return copy(selectdim(cX, 1, tree.feature)), true
        end
    end
end

@unstable function degn_eval_generic(
    cumulators::C, op::F, ::Val{N}, ::Val{throw_errors}
) where {C<:Tuple,F,N,throw_errors}
    if !throw_errors
        input_type = N == 1 ? C : Tuple{map(eltype, cumulators)...}
        !hasmethod(op, input_type) && return nothing, false
    end
    if N == 1
        return op(cumulators...), true
    else
        return op.(cumulators...), true
    end
end

@generated function dispatch_degn_eval_generic(
    tree::AbstractExpressionNode{T1},
    cX::AbstractArray{T2,N},
    op_idx::Integer,
    ::Val{degree},
    operators::GenericOperatorEnum,
    ::Val{throw_errors},
) where {T1,T2,N,degree,throw_errors}
    nops = get_nops(operators, Val(degree))
    quote
        cs = get_children(tree, Val($degree))
        Base.Cartesian.@nexprs(  # COV_EXCL_LINE
            $degree,
            i -> begin  # COV_EXCL_LINE
                cumulator_i =
                    let (x, complete) = _eval_tree_array_generic(
                            cs[i], cX, operators, Val(throw_errors)
                        )
                        !throw_errors && !complete && return nothing, false
                        x
                    end
            end
        )
        cumulators = Base.Cartesian.@ntuple($degree, i -> cumulator_i)
        Base.Cartesian.@nif(
            $nops,
            i -> i == op_idx,  # COV_EXCL_LINE
            i -> begin  # COV_EXCL_LINE
                degn_eval_generic(
                    cumulators,
                    get_op(operators, Val($degree), Val(i)),
                    Val(N),
                    Val(throw_errors),
                )
            end,
        )
    end
end

end
