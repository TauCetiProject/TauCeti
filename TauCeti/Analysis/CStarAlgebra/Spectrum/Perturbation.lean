/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Spectral perturbation of normal elements

`Units.exists_mem_spectrum_norm_eq_inv_norm_inv` gives a spectral value of modulus
`‖↑u⁻¹‖⁻¹` for a normal unit `u` in a nontrivial complex C⋆-algebra.
`TauCeti.exists_mem_spectrum_norm_sub_le_of_isStarNormal` shows that when `a` is normal,
every spectral value of `a + b` lies within `‖b‖` of some spectral value of `a`.
This spectral stability bound is the C⋆-algebra form of the normal-matrix case of
the Bauer–Fike theorem.
-/

open scoped Pointwise

/-- A normal unit `u` in a nontrivial complex C⋆-algebra has a spectral value of modulus
`‖↑u⁻¹‖⁻¹`. -/
public theorem Units.exists_mem_spectrum_norm_eq_inv_norm_inv
    {A : Type*} [CStarAlgebra A] [Nontrivial A] (u : Aˣ) [IsStarNormal (u : A)] :
    ∃ z ∈ spectrum ℂ (u : A), ‖z‖ = ‖(↑u⁻¹ : A)‖⁻¹ := by
  obtain ⟨w, hw, hwNorm⟩ := spectrum.exists_eNorm_eq_spectralRadius (↑u⁻¹ : A)
  rw [IsStarNormal.spectralRadius_eq_nnNorm, eNorm_eq_nnNorm, ENNReal.coe_inj] at hwNorm
  have hnorm : ‖w‖ = ‖(↑u⁻¹ : A)‖ := by
    rw [← coe_nnNorm w, ← coe_nnNorm (↑u⁻¹ : A), hwNorm]
  have hinv : w⁻¹ ∈ spectrum ℂ (u : A) := Set.mem_inv.mp (by rwa [spectrum.map_inv])
  exact ⟨w⁻¹, hinv, (norm_inv w).trans (congrArg Inv.inv hnorm)⟩

namespace TauCeti

/-- In a complex C⋆-algebra, if `a` is normal, every spectral value `μ` of `a + b` lies
within `‖b‖` of some spectral value of `a`. For complex matrices with the operator
norm, this is the normal-matrix case of the Bauer–Fike theorem. -/
public theorem exists_mem_spectrum_norm_sub_le_of_isStarNormal
    {A : Type*} [CStarAlgebra A] {a b : A} [IsStarNormal a] {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (a + b)) : ∃ z ∈ spectrum ℂ a, ‖μ - z‖ ≤ ‖b‖ := by
  classical
  by_cases ha : μ ∈ spectrum ℂ a
  · exact ⟨μ, ha, by rw [sub_self, norm_zero]; exact norm_nonneg b⟩
  obtain hA | hA := subsingleton_or_nontrivial A
  · rw [spectrum.of_subsingleton] at hμ
    exact hμ.elim
  obtain ⟨u, hu⟩ := spectrum.notMem_iff.mp ha
  have : IsStarNormal (algebraMap ℂ A μ) := ⟨(Algebra.commutes μ _).symm⟩
  have hcomm : Commute (algebraMap ℂ A μ) (star a) := Algebra.commutes μ (star a)
  have : IsStarNormal (u : A) := by
    rw [hu]
    exact hcomm.isStarNormal_sub
  obtain ⟨w, hw, hwNorm⟩ := u.exists_mem_spectrum_norm_eq_inv_norm_inv
  have hwShift : w ∈ ({μ} : Set ℂ) - spectrum ℂ a := by
    rwa [spectrum.singleton_sub_eq, ← hu]
  rw [Set.singleton_sub] at hwShift
  obtain ⟨z, hz, (hzw : μ - z = w)⟩ := hwShift
  refine ⟨z, hz, le_of_not_gt fun hlt ↦ ?_⟩
  have hdist : ‖μ - z‖ = ‖(↑u⁻¹ : A)‖⁻¹ := by rw [hzw, hwNorm]
  have hb : ‖-b‖ < ‖(↑u⁻¹ : A)‖⁻¹ := by
    rw [norm_neg, ← hdist]
    exact hlt
  have hunit : IsUnit ((u : A) + -b) := (u.add (-b) hb).isUnit
  exact (spectrum.mem_iff.mp hμ) (by rwa [hu, ← sub_eq_add_neg, sub_sub] at hunit)

end TauCeti
