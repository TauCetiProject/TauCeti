/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Induction

/-!
# Examples of scalar weak-form induction

The full modular group has one induced coordinate.  Restricting `Δ⁻¹` to `Γ₀(2)` gives a
negative-weight input whose identity coordinate is recovered by the induction equivalence.
-/

public section

open UpperHalfPlane ModularForm Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups Pointwise

namespace TauCeti

variable {k : ℤ}

/-- At a coordinate, the product `S * T` acts in the order forced by right-coset multiplication. -/
theorem scalarWeakCosetRepresentation_S_mul_T_apply
    {Γ : Subgroup SL(2, ℤ)} (v : ScalarWeakRightCoset Γ → ℂ)
    (x : ScalarWeakRightCoset Γ) :
    scalarWeakCosetRepresentation Γ (ModularGroup.S * ModularGroup.T) v x =
      v (Γ.rightCosetPerm ModularGroup.T (Γ.rightCosetPerm ModularGroup.S x)) := by
  rw [map_mul, mul_apply_eq_comp]
  simp

/-- For the full modular group every induced tuple has one coordinate. -/
theorem scalarWeakInduce_top_apply (f : ℍ → ℂ) (τ : ℍ)
    (x : ScalarWeakRightCoset (⊤ : Subgroup SL(2, ℤ))) :
    scalarWeakInduce (⊤ : Subgroup SL(2, ℤ)) k f τ x = f τ := by
  have hx : x = scalarWeakBaseCoset (⊤ : Subgroup SL(2, ℤ)) := by
    rw [← rightCosetPerm_scalarWeakCosetRep_scalarWeakBaseCoset x]
    exact rightCosetPerm_scalarWeakBaseCoset_of_mem (by simp)
  rw [hx, scalarWeakInduce_base]

/-- `Δ⁻¹`, restricted from the full modular group to `Γ₀(2)`. -/
noncomputable def gamma0TwoInvDiscriminant :
    scalarWeakFormSubmodule (CongruenceSubgroup.Gamma0 2) (-12) :=
  ⟨discriminant⁻¹,
    mem_scalarWeakFormSubmodule.mpr (isWeakForm_inv_discriminant.mono le_top)⟩

/-- Scalar induction followed by identity-coordinate evaluation recovers `Δ⁻¹` on `Γ₀(2)`. -/
theorem scalarWeakInductionEquiv_gamma0TwoInvDiscriminant_symm :
    (scalarWeakInductionEquiv
      (Γ := CongruenceSubgroup.Gamma0 2) (k := -12)).symm
        (scalarWeakInductionEquiv gamma0TwoInvDiscriminant) =
      gamma0TwoInvDiscriminant := by
  simp

end TauCeti
