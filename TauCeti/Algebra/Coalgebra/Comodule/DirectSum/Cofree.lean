/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.DirectSum
public import TauCeti.Algebra.Coalgebra.Comodule.Cofree.Basic
public import TauCeti.LinearAlgebra.DirectSum.TensorProduct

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

/-- A family of morphisms `Mᵢ ⊗ C → Mᵢ` out of the cofree comodules gives a morphism
`(⨁ Mᵢ) ⊗ C → ⨁ Mᵢ`. -/
noncomputable def directSumCofreeDesc (r : ∀ i, Hom R C (M i ⊗[R] C) (M i)) :
    Hom R C ((⨁ i, M i) ⊗[R] C) (⨁ i, M i) := by
  let ρ := DirectSum.lmap (fun i ↦ (r i).toLinearMap) ∘ₗ
    (TensorProduct.directSumLeft R R M C).toLinearMap
  have hρ (i : ι) : ρ ∘ₗ (DirectSum.lof R ι M i).rTensor C =
      DirectSum.lof R ι M i ∘ₗ (r i).toLinearMap := by
    apply LinearMap.ext
    intro t
    simp only [ρ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      TensorProduct.directSumLeft_rTensor_lof, DirectSum.lof_eq_of, DirectSum.lmap_of]
  refine ⟨ρ, ?_⟩
  have h (i : ι) (t : M i ⊗[R] C) :
      ρ.rTensor C (coact (R := R) (C := C) ((DirectSum.lof R ι M i).rTensor C t)) =
        coact (R := R) (C := C) (ρ ((DirectSum.lof R ι M i).rTensor C t)) := by
    have hc : ((DirectSum.lof R ι M i).rTensor C).rTensor C
        (coact (R := R) (C := C) t) =
        coact (R := R) (C := C) ((DirectSum.lof R ι M i).rTensor C t) :=
      (Hom.cofreeMap (C := C) (DirectSum.lof R ι M i)).map_coact_apply t
    have hri : (r i).toLinearMap.rTensor C (coact (R := R) (C := C) t) =
        coact (R := R) (C := C) (r i t) := (r i).map_coact_apply t
    rw [← hc, ← LinearMap.rTensor_comp_apply, hρ, LinearMap.rTensor_comp_apply,
      hri, ← LinearMap.comp_apply ρ, hρ, LinearMap.comp_apply,
      directSum_coact, directSumCoact_lof, Hom.coe_toLinearMap]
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
  rw [← Hom.coe_toLinearMap, directSumCofreeDesc_toLinearMap, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, TensorProduct.directSumLeft_rTensor_lof,
    DirectSum.lof_eq_of, DirectSum.lmap_of, Hom.coe_toLinearMap, DirectSum.lof_eq_of]

/-- The cofree direct-sum morphism on a pure tensor in one summand. -/
@[simp]
theorem directSumCofreeDesc_lof_tmul (r : ∀ i, Hom R C (M i ⊗[R] C) (M i))
    (i : ι) (m : M i) (c : C) :
    directSumCofreeDesc M r (DirectSum.lof R ι M i m ⊗ₜ[R] c) =
      DirectSum.lof R ι M i (r i (m ⊗ₜ[R] c)) := by
  simpa only [LinearMap.rTensor_tmul] using directSumCofreeDesc_rTensor_lof M r i (m ⊗ₜ[R] c)

end Comodule

end TauCeti
