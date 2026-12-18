/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.NumberTheory.NumberField.TotallyPositive

/-!
# Infinity types of norm-corrected splitting characters

A splitting character has angular frequency one in the chosen CM coordinates, with zero
modulus exponent. Multiplication by a compensating half-integral power of the idele norm
turns its integral powers into algebraic twists. The formula below tracks the exponents on both
embeddings of each conjugate pair, as required for algebraic Hecke characters and their avatars.
At finite places both correction factors are unramified, so the conductor exponents are unchanged.

The normalization is the one in `New.AutChar.HasWeight.toAlgebraic` in
[lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
variable {Φ : CMType E} {υ χ : HeckeCharacter E}

open scoped Classical in
/-- The infinity type of a splitting character has modulus exponent zero and angular frequency
one at the CM embedding, or minus one in the conjugate coordinate. -/
theorem IsSplitting.infinityType_eq (hυ : υ.IsSplitting Φ) :
    υ.infinityType =
      { realExponent := 0
        realParity := 0
        complexExponent := 0
        complexAngularFrequency := fun w ↦ if w.val.embedding ∈ Φ then 1 else -1 } := by
  refine infinityType_eq_iff.mpr ⟨fun w ↦ ?_, fun w ↦ ?_⟩
  · exact (not_isReal_of_isTotallyComplex w.val w.property).elim
  apply ContinuousMonoidHom.ext
  intro z
  apply Units.ext
  rw [complexComponent_apply, hυ.infiniteComponent_apply, Φ.completionEmbedding_def]
  generalize hu :
    (Units.mapContinuousMulEquiv (continuousMulEquivComplexOfIsComplex w.property)).symm z = u
  have hz : extensionEmbedding w.val (u : w.val.Completion) = (z : ℂ) := by
    rw [← continuousMulEquivComplexOfIsComplex_apply w.property, ← hu]
    exact congrArg Units.val ((Units.mapContinuousMulEquiv
      (continuousMulEquivComplexOfIsComplex w.property)).apply_symm_apply z)
  have hn : ‖(u : w.val.Completion)‖ = ‖(z : ℂ)‖ := by
    rw [← hz, norm_extensionEmbedding]
  rw [hn]
  by_cases hw : w.val.embedding ∈ Φ
  · simp [hw, hz]
  · simp only [hw, ite_false, RingHom.comp_apply, hz, Pi.zero_apply]
    have he := complexUnitsCharacter_map_conj 0 1 z
    rw [← he]
    simp

open scoped Classical in
/-- Multiplication by `υ⁻ᵏ |·|^(j−k/2)` subtracts `k` from the algebraic embedding exponents
on the CM type and adds `j` at every embedding. For a norm-one pullback with exponents
`e` and `−e`, these become `j + e − k` and `j − e`, respectively. -/
theorem IsSplitting.infinityType_mul_zpow_mul_normPow (hυ : υ.IsSplitting Φ)
    {n : AlgebraicInfinityType E} (hχ : χ.infinityType = n.toContinuous) (j k : ℤ) :
    (χ * υ ^ (-k) * normPow E ((j : ℂ) - (k : ℂ) / 2)).infinityType =
      AlgebraicInfinityType.toContinuous (fun φ ↦ n φ + j - if φ ∈ Φ then k else 0) := by
  rw [infinityType_mul, infinityType_mul, hχ, infinityType_zpow, hυ.infinityType_eq,
    infinityType_normPow]
  ext w
  all_goals try exact (not_isReal_of_isTotallyComplex w.val w.property).elim
  all_goals
    have hc := Φ.star_mem_iff w.val.embedding
    by_cases hw : w.val.embedding ∈ Φ <;>
      simp [ComplexEmbedding.conjugate, hw, hc] <;> ring

open scoped Classical in
/-- The normalized splitting character `υ |·|^{-1/2}` has algebraic infinity type with exponent `0`
on `Φ` and `-1` on the conjugate embeddings. -/
theorem IsSplitting.infinityType_mul_normPow_neg_half (hυ : υ.IsSplitting Φ) :
    (υ * normPow E (-(2⁻¹ : ℂ))).infinityType =
      AlgebraicInfinityType.toContinuous (fun φ ↦ if φ ∈ Φ then 0 else -1) := by
  have h := hυ.infinityType_mul_zpow_mul_normPow (χ := 1) (n := 0) (by simp) (-1) (-1)
  have heq : (1 : HeckeCharacter E) * υ ^ (-(-1 : ℤ)) *
      normPow E (((-1 : ℤ) : ℂ) - ((-1 : ℤ) : ℂ) / 2) = υ * normPow E (-(2⁻¹ : ℂ)) := by
    congr 1
    · ext c
      simp
    · congr 1
      norm_num
  have hexp : (fun φ ↦ (0 : AlgebraicInfinityType E) φ + (-1) - if φ ∈ Φ then -1 else 0) =
      (fun φ ↦ if φ ∈ Φ then 0 else -1) := by
    ext φ
    by_cases hφ : φ ∈ Φ <;> simp [hφ]
  rwa [heq, hexp] at h

/-- Twisting by a power of a splitting character and any power of the idele norm leaves the
conductor exponent at every finite place unchanged. -/
theorem IsSplitting.conductorExponent_mul_zpow_mul_normPow (hυ : υ.IsSplitting Φ)
    (k : ℤ) (s : ℂ) (v : HeightOneSpectrum (𝓞 E)) :
    (χ * υ ^ k * normPow E s).conductorExponent v = χ.conductorExponent v := by
  rw [conductorExponent_mul_of_conductorExponent_eq_zero _ _ v (conductorExponent_normPow s v),
    conductorExponent_mul_of_conductorExponent_eq_zero _ _ v
      (conductorExponent_zpow_eq_zero υ k v (hυ.conductorExponent_eq_zero v))]

end TauCeti.GlobalNumberFields.HeckeCharacter
