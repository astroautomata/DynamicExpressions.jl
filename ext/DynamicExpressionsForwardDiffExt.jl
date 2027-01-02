module DynamicExpressionsForwardDiffExt

using ForwardDiff: Dual, Partials

import DynamicExpressions.ValueInterfaceModule: invalid_value

# The partials are invalid too, so that derivatives of a failed evaluation are not zero.
function invalid_value(::Type{Dual{Tag,V,N}}) where {Tag,V,N}
    value = invalid_value(V)
    return Dual{Tag,V,N}(value, Partials{N,V}(ntuple(Returns(value), Val(N))))
end
function invalid_value(::Type{Complex{D}}) where {D<:Dual}
    return Complex{D}(invalid_value(D), zero(D))
end

end
