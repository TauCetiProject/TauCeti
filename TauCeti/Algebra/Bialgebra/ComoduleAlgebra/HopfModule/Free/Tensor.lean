/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.BaseTensor
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.TensorProduct

/-!
# Tensor products of free relative Hopf modules

Let `H` be a commutative bialgebra over `R`, let `A` be a commutative `H`-comodule algebra, and let
`V` and `W` be `H`-comodules. The `A`-linear isomorphism
`(A ⊗[R] V) ⊗[A] (A ⊗[R] W) ≃ A ⊗[R] (V ⊗[R] W)` is a morphism of comodules for the diagonal
coactions.

For the affine monoid scheme `G = Spec H` that acts on `X = Spec A`, this says that the
passage from representations of `G` to `G`-equivariant quasi-coherent modules on `X` commutes with
tensor products.

## Main definitions

* `TauCeti.IsRelativeHopfModule.freeTensor`: the isomorphism of tensor products as a morphism of
  comodules.
-/

public section

open scoped TensorProduct
open TensorProduct (mapOfCompatibleSMul)
open TensorProduct.AlgebraTensorModule (distribBaseChange tmulBaseChange tmulBaseChange_apply)

namespace TauCeti.IsRelativeHopfModule

-- The diagonal coactions are not global instances; see `TauCeti.Comodule.tensor`.
attribute [local instance] Comodule.tensor IsRelativeHopfModule.tensor baseTensor

variable {R H A V W : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]
  [ComoduleAlgebra R H A] [Comodule R H V] [Comodule R H W]

variable (R H A V W) in
/-- The isomorphism `(A ⊗[R] V) ⊗[A] (A ⊗[R] W) ≃ A ⊗[R] (V ⊗[R] W)` with
`(a ⊗ v) ⊗ (b ⊗ w) ↦ a b ⊗ (v ⊗ w)` is a morphism of comodules. -/
noncomputable def freeTensor :
    Comodule.Hom R H ((A ⊗[R] V) ⊗[A] (A ⊗[R] W)) (A ⊗[R] (V ⊗[R] W)) where
  toLinearMap := (distribBaseChange R A V W).symm.toLinearMap.restrictScalars R
  map_coact := LinearMap.ext fun z ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, baseTensor_coact, ← LinearMap.rTensor_def]
    induction z with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul s t =>
      have h : (distribBaseChange R A V W).symm.toLinearMap.restrictScalars R ∘ₗ
          mapOfCompatibleSMul A R R (A ⊗[R] V) (A ⊗[R] W) =
            TensorProduct.lift ((tmulBaseChange R A V W).restrictScalars₁₂ R R) :=
        TensorProduct.ext' fun x y ↦ by simp
      rw [baseTensorCoact_tmul, ← LinearMap.rTensor_comp_apply, h, LinearMap.rTensor_def,
        ← Comodule.coact_tmulBaseChange, tmulBaseChange_apply, LinearMap.restrictScalars_apply,
        LinearEquiv.coe_toLinearMap]

/-- The linear map under `freeTensor` is the inverse of `distribBaseChange`. -/
@[simp]
theorem freeTensor_toLinearMap : (freeTensor R H A V W).toLinearMap =
    (distribBaseChange R A V W).symm.toLinearMap.restrictScalars R :=
  (rfl)

/-- `freeTensor` applies the inverse of `distribBaseChange`. -/
@[simp]
theorem freeTensor_apply (z : (A ⊗[R] V) ⊗[A] (A ⊗[R] W)) :
    freeTensor R H A V W z = (distribBaseChange R A V W).symm z :=
  (rfl)

end TauCeti.IsRelativeHopfModule
