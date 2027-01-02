/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Actions

/-!
# Linearity of right tensoring over the ground ring

If a semiring `T` acts on the last factor and commutes with the other actions,
tensoring on the right sends a right `A`-linear map to a `T`-linear map. This
assignment is linear over the ground ring `k` without any action of `k` on `T`.
-/

public section

namespace TauCeti.BalancedTensorProduct

variable (k : Type*) {A M M' : Type*} (N T : Type*) [CommRing k] [Semiring A] [Semiring T]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [AddCommGroup M'] [Module k M'] [Module Aᵐᵒᵖ M']
  [AddCommGroup N] [Module k N] [Module A N] [Module T N]
  [SMulCommClass T k N] [SMulCommClass A T N]
  [LinearMap.CompatibleSMul M M' k Aᵐᵒᵖ] [SMulCommClass Aᵐᵒᵖ k M']

attribute [local instance 100] rightModule
attribute [local instance] rightSMulCommClass

/-- Tensoring on the right is linear over the ground ring in the map on the first factor. -/
def rTensorRightₗ : (M →ₗ[Aᵐᵒᵖ] M') →ₗ[k]
    BalancedTensorProduct k A M N →ₗ[T] BalancedTensorProduct k A M' N where
  toFun := rTensorRight k N T
  map_add' f g := LinearMap.toAddMonoidHom_injective <| addHom_ext fun m n => by
    simp only [LinearMap.toAddMonoidHom_coe, LinearMap.add_apply, rTensorRight_apply,
      rTensor_tmul, add_tmul]
  map_smul' c f := LinearMap.toAddMonoidHom_injective <| addHom_ext fun m n => by
    simp only [RingHom.id_apply, LinearMap.toAddMonoidHom_coe, LinearMap.smul_apply,
      rTensorRight_apply, rTensor_tmul, smul_tmul]

/-- Evaluating the linear map on a coefficient morphism gives its right tensor map. -/
@[simp] theorem rTensorRightₗ_apply (f : M →ₗ[Aᵐᵒᵖ] M') :
    rTensorRightₗ k N T f = rTensorRight k N T f := (rfl)

end TauCeti.BalancedTensorProduct
