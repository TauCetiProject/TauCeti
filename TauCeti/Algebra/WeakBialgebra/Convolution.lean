/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Convolution
public import TauCeti.Algebra.WeakBialgebra.Basic
import TauCeti.Algebra.WeakBialgebra.CounitalSubalgebra

/-!
# Convolution and weak bialgebra multiplication

Multiplication in a weak bialgebra preserves the coproduct and therefore pulls back
convolution products. The source and target counital maps also commute under convolution
when pulled back along the first and second tensor factors, respectively. These identities
on the tensor square are used to prove that the antipode reverses multiplication.
-/

public section

open TensorProduct

namespace WithConv

open TauCeti.WeakBialgebra

variable {R A B : Type*} [CommSemiring R] [Semiring A] [TauCeti.WeakBialgebra R A]
  [NonUnitalNonAssocSemiring B] [Module R B] [SMulCommClass R B B] [IsScalarTower R B B]

local notation "μ" => LinearMap.mul' R A

/-- Precomposition with multiplication in a weak bialgebra preserves convolution. -/
theorem toConv_comp_mul'_convMul (f g : WithConv (A →ₗ[R] B)) :
    toConv ((f * g).ofConv ∘ₗ μ) =
      toConv (f.ofConv ∘ₗ μ) * toConv (g.ofConv ∘ₗ μ) := by
  refine ofConv_injective (TensorProduct.ext' fun a b => ?_)
  rw [LinearMap.comp_apply, LinearMap.mul'_apply, LinearMap.convMul_apply, comul_mul,
    LinearMap.convMul_apply, TensorProduct.comul_tmul]
  rw [← LinearMap.mul'_apply (R := R), LinearMap.mul'_tensor]
  simp only [LinearMap.comp_apply, AlgebraTensorModule.tensorTensorTensorComm_eq,
    TensorProduct.map_map, LinearEquiv.coe_toLinearMap]

end WithConv

namespace TauCeti.WeakBialgebra

open WithConv

variable {R A : Type*} [CommSemiring R] [Semiring A] [WeakBialgebra R A]

/-- The source counital map on the first tensor factor and the target counital map on the
second tensor factor commute under convolution. -/
theorem commute_left_sourceCounit_right_targetCounit :
    Commute (mulTensor (toConv (sourceCounit R)) (1 : WithConv (A →ₗ[R] A)))
      (mulTensor (1 : WithConv (A →ₗ[R] A)) (toConv (targetCounit R))) := by
  unfold Commute SemiconjBy
  rw [mulTensor_convMul_of_commute, mulTensor_convMul_of_commute]
  · simp
  · exact fun a b => (commute_sourceCounit_targetCounit (R := R) a b).symm
  · intro x y
    simp [LinearMap.convOne_apply, Algebra.commute_algebraMap_left]

end TauCeti.WeakBialgebra
