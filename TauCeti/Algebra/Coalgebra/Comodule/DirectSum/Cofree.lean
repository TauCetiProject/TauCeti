/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# Cofree comodules and direct sums

`TauCeti.Comodule.directSumCofreeDesc` assembles morphisms out of the cofree comodules on
individual summands into one morphism out of the cofree comodule on the direct sum.
-/

public section

open scoped TensorProduct DirectSum

namespace TauCeti

attribute [local instance] Comodule.cofree

namespace Comodule

variable {R C ι : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
variable [DecidableEq ι]
variable (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Comodule R C (M i)]

attribute [local instance] directSum

private theorem lmap_directSumLeft_rTensor_lof (r : ∀ i, Hom R C (M i ⊗[R] C) (M i))
    (i : ι) (t : M i ⊗[R] C) :
    (DirectSum.lmap (fun i ↦ (r i).toLinearMap) ∘ₗ
      (TensorProduct.directSumLeft R R M C).toLinearMap) ((DirectSum.lof R ι M i).rTensor C t) =
        DirectSum.lof R ι M i (r i t) := by
  rw [← TensorProduct.directSumLeft_symm_of R R, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, DirectSum.lmap_of,
    Hom.coe_toLinearMap, DirectSum.lof_eq_of]

/-- A family of morphisms `Mᵢ ⊗ C → Mᵢ` out of the cofree comodules gives a morphism
`(⨁ Mᵢ) ⊗ C → ⨁ Mᵢ`. -/
noncomputable def directSumCofreeDesc (r : ∀ i, Hom R C (M i ⊗[R] C) (M i)) :
    Hom R C ((⨁ i, M i) ⊗[R] C) (⨁ i, M i) where
  toLinearMap := DirectSum.lmap (fun i ↦ (r i).toLinearMap) ∘ₗ
    (TensorProduct.directSumLeft R R M C).toLinearMap
  map_coact := by
    let ρ := DirectSum.lmap (fun i ↦ (r i).toLinearMap) ∘ₗ
      (TensorProduct.directSumLeft R R M C).toLinearMap
    have key := lmap_directSumLeft_rTensor_lof M r
    have h (i : ι) (t : M i ⊗[R] C) :
        ρ.rTensor C (coact (R := R) (C := C) ((DirectSum.lof R ι M i).rTensor C t)) =
          coact (R := R) (C := C) (ρ ((DirectSum.lof R ι M i).rTensor C t)) := by
      have h₁ := LinearMap.congr_fun (cofreeCoact_comp_rTensor (R := R) (C := C)
        (DirectSum.lof R ι M i)) t
      have h₂ : (r i).toLinearMap.rTensor C (coact (R := R) (C := C) t) =
          coact (R := R) (C := C) (r i t) := (r i).map_coact_apply t
      rw [key, directSum_coact, directSumCoact_lof, ← h₂]
      simp only [cofree_coact]
      rw [← cofreeCoact_def]
      refine (congrArg (ρ.rTensor C) h₁).trans ?_
      rw [LinearMap.comp_apply, ← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
      have hρ : ρ ∘ₗ (DirectSum.lof R ι M i).rTensor C =
          DirectSum.lof R ι M i ∘ₗ (r i).toLinearMap := LinearMap.ext (key i)
      rw [hρ, cofreeCoact_def]
    refine TensorProduct.ext' fun x c ↦ ?_
    induction x using DirectSum.induction_on with
    | zero => simp only [TensorProduct.zero_tmul, map_zero]
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | of i m => exact h i (m ⊗ₜ c)

/-- The underlying linear map of the cofree direct-sum descendent. -/
@[simp]
theorem directSumCofreeDesc_toLinearMap (r : ∀ i, Hom R C (M i ⊗[R] C) (M i)) :
    (directSumCofreeDesc M r).toLinearMap = DirectSum.lmap (fun i ↦ (r i).toLinearMap) ∘ₗ
      (TensorProduct.directSumLeft R R M C).toLinearMap := (rfl)

/-- The morphism `directSumCofreeDesc` on the summand `Mᵢ ⊗ C`. -/
@[simp]
theorem directSumCofreeDesc_rTensor_lof (r : ∀ i, Hom R C (M i ⊗[R] C) (M i)) (i : ι)
    (t : M i ⊗[R] C) : directSumCofreeDesc M r ((DirectSum.lof R ι M i).rTensor C t) =
      DirectSum.lof R ι M i (r i t) := by
  exact lmap_directSumLeft_rTensor_lof M r i t

/-- The cofree direct-sum morphism on a pure tensor in one summand. -/
@[simp]
theorem directSumCofreeDesc_lof_tmul (r : ∀ i, Hom R C (M i ⊗[R] C) (M i))
    (i : ι) (m : M i) (c : C) :
    directSumCofreeDesc M r (DirectSum.lof R ι M i m ⊗ₜ[R] c) =
      DirectSum.lof R ι M i (r i (m ⊗ₜ[R] c)) := by
  simpa only [LinearMap.rTensor_tmul] using directSumCofreeDesc_rTensor_lof M r i (m ⊗ₜ[R] c)

end Comodule

end TauCeti
