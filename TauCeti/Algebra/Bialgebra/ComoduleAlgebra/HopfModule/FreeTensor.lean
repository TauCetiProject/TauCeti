/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.BaseTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Trivial

/-!
# Tensor products of free relative Hopf modules

Let `H` be a commutative bialgebra over `R`, let `A` be a commutative `H`-comodule algebra, and let
`V` and `W` be `H`-comodules. The `A`-linear isomorphism
`(A ⊗[R] V) ⊗[A] (A ⊗[R] W) ≃ A ⊗[R] (V ⊗[R] W)` is a morphism of comodules for the diagonal
coactions, and so is `A ≃ A ⊗[R] R` for the trivial coaction on `R`.

For the affine monoid scheme `G = Spec H` that acts on `X = Spec A`, the first statement says that
the passage from representations of `G` to equivariant bundles on `X` commutes with tensor products.

## Main definitions

* `TauCeti.IsRelativeHopfModule.freeTensor`: the isomorphism of tensor products as a morphism of
  comodules.
* `TauCeti.IsRelativeHopfModule.freeUnit`: the isomorphism `A ≃ A ⊗[R] R` as a morphism of
  comodules.
-/

public section

open scoped TensorProduct
open TensorProduct (mapOfCompatibleSMul)
open TensorProduct.AlgebraTensorModule (distribBaseChange distribBaseChange_symm_tmul)

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact tensorCombine tensorCoact tensorCoact_tmul)

-- The diagonal coactions are not global instances; see `TauCeti.Comodule.tensor`.
attribute [local instance] Comodule.tensor IsRelativeHopfModule.tensor baseTensor

variable {R H A V W : Type*} [CommSemiring R] [CommSemiring H] [Bialgebra R H]
  [CommSemiring A] [Algebra R A]
  [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- The comparison of the two orders in which the four coactions are multiplied. -/
private theorem rTensor_distribBaseChange_symm_tensorCombine (p q : A ⊗[R] H) (y : V ⊗[R] H)
    (z : W ⊗[R] H) :
    ((distribBaseChange R A V W).symm.toLinearMap.restrictScalars R).rTensor H
      ((mapOfCompatibleSMul A R R (A ⊗[R] V) (A ⊗[R] W)).rTensor H
        (tensorCombine (tensorCombine (p ⊗ₜ[R] y) ⊗ₜ[R] tensorCombine (q ⊗ₜ[R] z)))) =
      tensorCombine ((p * q) ⊗ₜ[R] tensorCombine (y ⊗ₜ[R] z)) := by
  induction p with
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, add_mul, hs, ht]
  | tmul a j =>
    induction q with
    | add s t hs ht =>
      simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, mul_add, hs, ht]
    | tmul b l =>
      induction y with
      | add s t hs ht => simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, hs, ht]
      | tmul v m =>
        induction z with
        | add s t hs ht => simp only [TensorProduct.tmul_add, map_add, hs, ht]
        | tmul w n => simp [mul_mul_mul_comm]

variable [ComoduleAlgebra R H A] [Comodule R H V] [Comodule R H W]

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
      induction s with
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul a v =>
        induction t with
        | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
        | tmul b w =>
          simp only [baseTensorCoact_tmul, Comodule.tensor_coact, tensorCoact_tmul,
            rTensor_distribBaseChange_symm_tensorCombine, LinearMap.restrictScalars_apply,
            LinearEquiv.coe_toLinearMap, distribBaseChange_symm_tmul, ComoduleAlgebra.coact_mul]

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

variable (R H A) in
/-- The isomorphism `A ≃ A ⊗[R] R`, for the trivial coaction on `R`, is a morphism of comodules. -/
noncomputable def freeUnit :
    letI : Comodule R H R := .trivial
    Comodule.Hom R H A (A ⊗[R] R) :=
  letI : Comodule R H R := .trivial
  { toLinearMap := (TensorProduct.rid R A).symm.toLinearMap
    map_coact := LinearMap.ext fun a ↦ by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        TensorProduct.rid_symm_apply, Comodule.tensor_coact, tensorCoact_tmul,
        Comodule.trivial_coact_apply]
      induction coact (R := R) (C := H) a with
      | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
      | tmul b h => simp }

/-- The linear map under `freeUnit` is `a ↦ a ⊗ 1`. -/
@[simp]
theorem freeUnit_toLinearMap :
    letI : Comodule R H R := .trivial
    (freeUnit R H A).toLinearMap = (TensorProduct.rid R A).symm.toLinearMap :=
  (rfl)

/-- `freeUnit` sends `a` to `a ⊗ 1`. -/
@[simp]
theorem freeUnit_apply (a : A) :
    letI : Comodule R H R := .trivial
    freeUnit R H A a = a ⊗ₜ 1 :=
  (rfl)

end TauCeti.IsRelativeHopfModule
