/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/
module

public import TauCeti.NumberTheory.ModularForms.WeakForm.Induction
public import TauCeti.NumberTheory.ModularForms.BoundedAtCusp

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
theorem rightCosetRepresentation_S_mul_T_apply
    {Γ : Subgroup SL(2, ℤ)} (v : Γ.RightCosetSpace → ℂ)
    (x : Γ.RightCosetSpace) :
    Γ.rightCosetRepresentation (R := ℂ) (ModularGroup.S * ModularGroup.T) v x =
      v (Γ.rightCosetPerm ModularGroup.T (Γ.rightCosetPerm ModularGroup.S x)) := by
  rw [map_mul, mul_apply_eq_comp]
  simp

/-- The matrices used in the coordinate-order check do not commute. -/
theorem modularGroup_S_mul_T_ne_T_mul_S :
    ModularGroup.S * ModularGroup.T ≠ ModularGroup.T * ModularGroup.S := by
  intro h
  have hentry := congrArg (fun A : SL(2, ℤ) ↦ A 0 0) h
  norm_num [ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two] at hentry

/-- For the full modular group every induced tuple has one coordinate. -/
theorem scalarWeakInduce_top_apply (f : ℍ → ℂ) (τ : ℍ)
    (x : (⊤ : Subgroup SL(2, ℤ)).RightCosetSpace) :
    (⊤ : Subgroup SL(2, ℤ)).scalarWeakInduce k f τ x = f τ := by
  have hx : x = (⊤ : Subgroup SL(2, ℤ)).rightCosetBase := by
    rw [← (⊤ : Subgroup SL(2, ℤ)).rightCosetPerm_rightCosetRep_rightCosetBase x]
    exact (⊤ : Subgroup SL(2, ℤ)).rightCosetPerm_rightCosetBase_of_mem (by simp)
  rw [hx, scalarWeakInduce_base]

/-- `Δ⁻¹`, restricted from the full modular group to `Γ₀(2)`. -/
noncomputable def gamma0TwoInvDiscriminant :
    weakFormCarrier (CongruenceSubgroup.Gamma0 2) (-12) :=
  ⟨discriminant⁻¹,
    (mem_weakFormCarrier_iff _ _ _).mpr (isWeakForm_inv_discriminant.mono le_top)⟩

/-- Scalar induction followed by identity-coordinate evaluation recovers `Δ⁻¹` on `Γ₀(2)`. -/
theorem scalarWeakInductionEquiv_symm_apply_apply_gamma0TwoInvDiscriminant :
    (scalarWeakInductionEquiv
      (Γ := CongruenceSubgroup.Gamma0 2) (k := -12)).symm
        (scalarWeakInductionEquiv gamma0TwoInvDiscriminant) =
      gamma0TwoInvDiscriminant := by
  simp

/-- The identity coordinate of the actual induced negative-weight form is `Δ⁻¹`. -/
theorem _root_.UpperHalfPlane.scalarWeakInductionEquiv_gamma0TwoInvDiscriminant_base (τ : ℍ) :
    (scalarWeakInductionEquiv gamma0TwoInvDiscriminant).val τ
      (CongruenceSubgroup.Gamma0 2).rightCosetBase = (discriminant τ)⁻¹ := by
  rw [scalarWeakInductionEquiv_apply]
  exact scalarWeakInduce_base gamma0TwoInvDiscriminant.val τ

/-- The Laurent coefficient at index `-1` of the distinguished coordinate equals that of `Δ⁻¹`
in the strict-level parameter of `Γ₀(2)`. -/
theorem scalarWeakInducedCoeff_gamma0TwoInvDiscriminant_neg_one :
    (CongruenceSubgroup.Gamma0 2).scalarWeakInducedCoeff (-12)
      gamma0TwoInvDiscriminant.val (CongruenceSubgroup.Gamma0 2).rightCosetBase (-1) =
        (UpperHalfPlane.laurentQExpansion (CongruenceSubgroup.Gamma0 2).strictLevel
          (discriminant⁻¹)).coeff (-1) := by
  simp [scalarWeakInducedCoeff_def, gamma0TwoInvDiscriminant]

/-- All coordinates of the concrete `Γ₀(2)` input share a Laurent cutoff. -/
theorem exists_scalarWeakInducedCoeff_gamma0TwoInvDiscriminant_eq_zero :
    ∃ N : ℕ, ∀ x n, n < -(N : ℤ) →
      (CongruenceSubgroup.Gamma0 2).scalarWeakInducedCoeff (-12)
        gamma0TwoInvDiscriminant.val x n = 0 :=
  exists_scalarWeakInducedCoeff_eq_zero_of_lt_neg gamma0TwoInvDiscriminant.val

/-- Inducing the recovered scalar input returns every coordinate of an arbitrary vector form. -/
theorem scalarWeakInductionEquiv_apply_symm_apply
    {Γ : Subgroup SL(2, ℤ)} (F : Γ.scalarWeakVectorSubmodule k) :
    scalarWeakInductionEquiv ((scalarWeakInductionEquiv (Γ := Γ) (k := k)).symm F) = F := by
  simp

/-- The induced zero function vanishes at every cusp, in the native cusp predicate. -/
theorem forall_isZeroAt_scalarWeakInduce_zero {Γ : Subgroup SL(2, ℤ)} :
    ∀ (x : Γ.RightCosetSpace) (c : OnePoint ℝ), IsCusp c 𝒮ℒ →
      c.IsZeroAt (fun τ ↦ Γ.scalarWeakInduce k 0 τ x) k := by
  apply forall_isZeroAt_scalarWeakInduce_iff.mpr
  exact fun _ _ ↦ OnePoint.IsZeroAt.zero

/-- The induced weight-zero constant is bounded at every cusp. -/
theorem forall_isBoundedAt_scalarWeakInduce_one {Γ : Subgroup SL(2, ℤ)} :
    ∀ (x : Γ.RightCosetSpace) (c : OnePoint ℝ), IsCusp c 𝒮ℒ →
      c.IsBoundedAt (fun τ ↦ Γ.scalarWeakInduce 0 (Function.const ℍ 1) τ x) 0 := by
  apply forall_isBoundedAt_scalarWeakInduce_iff.mpr
  intro c hc
  apply (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr
  intro g _
  simpa only [is_invariant_const] using!
    (atImInfty.const_boundedAtFilter (1 : ℂ))

/-- All coordinates of the form induced from `Δ⁻¹` on `Γ₀(2)`, together with their
`SL(2, ℤ)`-slashes, share an exponential growth bound at `i∞`. -/
theorem exists_forall_isBigO_exp_gamma0TwoInvDiscriminant : ∃ C : ℝ,
    ∀ (x : (CongruenceSubgroup.Gamma0 2).RightCosetSpace) (g : SL(2, ℤ)),
      ((fun τ ↦ (CongruenceSubgroup.Gamma0 2).scalarWeakInduce (-12)
        gamma0TwoInvDiscriminant.val τ x) ∣[-12] g) =O[atImInfty]
          fun τ ↦ Real.exp (C * τ.im) :=
  exists_forall_isBigO_exp_scalarWeakInduce
    ((mem_weakFormCarrier_iff _ _ _).mp gamma0TwoInvDiscriminant.property)

end TauCeti
