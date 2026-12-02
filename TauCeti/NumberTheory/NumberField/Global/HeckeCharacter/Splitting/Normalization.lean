/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.PrincipalFinite
import TauCeti.NumberTheory.NumberField.TotallyPositive

/-!
# Norm-corrected splitting characters

A splitting character has angular frequency one in the chosen CM coordinates, with zero
modulus exponent. Multiplication by a compensating half-integral power of the idele norm
turns its integral powers into algebraic twists. The formula below tracks the exponents on both
embeddings of each conjugate pair, as required for algebraic Hecke characters and their avatars.
At finite places both correction factors are unramified, so the conductor exponents are unchanged.

For the normalized character `υ |·|⁻¹/²`, `IsSplitting.infiniteComponent_mul_normPow_neg_half`
gives the inverse conjugate in each CM coordinate, and
`IsSplitting.mul_normPow_neg_half_apply_ofFiniteIdele_unitEmbedding` gives the product of the
conjugate CM embeddings on the finite part of a diagonal idele.

The normalization is the one in `New.AutChar.HasWeight.toAlgebraic` in
[lsernau/grh-lean][short-proof]. The principal value convention follows
[`New.WeilData.chiFinAlgebraic`][algebraic-values] in the same repository.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/Avatar/HeckeBaseChange.lean
[algebraic-values]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/ClassField/HeckeCharacter/AlgebraicValues.lean
-/

public section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped NumberField

namespace TauCeti.GlobalNumberFields.HeckeCharacter

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
variable {Φ : CMType E} {υ χ : HeckeCharacter E}

open scoped ComplexConjugate in
/-- Dividing a splitting character by the square root of the idele norm gives the inverse
conjugate of the CM-type coordinate at each infinite place. -/
theorem IsSplitting.infiniteComponent_mul_normPow_neg_half (hυ : υ.IsSplitting Φ)
    (w : InfinitePlace E) (u : w.Completionˣ) :
    ((υ * normPow E (-(2⁻¹ : ℂ))).infiniteComponent w u : ℂ) =
      (conj (Φ.completionEmbedding w u))⁻¹ := by
  have hw : w.IsComplex := IsTotallyComplex.isComplex w
  rw [infiniteComponent_mul, ContinuousMonoidHom.mul_apply, Units.val_mul,
    hυ.infiniteComponent_apply, coe_infiniteComponent_normPow_apply,
    completionNormalizedAbsValue_of_isComplex _ hw, Complex.ofReal_pow,
    ofReal_pow_cpow (norm_nonneg _)]
  norm_num only [Nat.cast_ofNat, mul_neg, mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0),
    Complex.cpow_neg_one]
  rw [← Φ.norm_completionEmbedding w (u : w.Completion), ← div_eq_mul_inv, div_div, ← sq,
    ← Complex.mul_conj']
  exact div_mul_cancel_left₀ ((map_ne_zero _).mpr u.ne_zero) _

open NumberField.IsCMField in
/-- The normalized splitting character on a principal finite idele is the product of the CM
embeddings evaluated at the conjugate of its generator. -/
theorem IsSplitting.mul_normPow_neg_half_apply_ofFiniteIdele_unitEmbedding
    (hυ : υ.IsSplitting Φ) (x : Eˣ) :
    ((υ * normPow E (-(2⁻¹ : ℂ)))
      (IdeleGroup.ofFiniteIdele (𝓞 E) E (FiniteAdeleRing.unitEmbedding (𝓞 E) E x)) : ℂ) =
      ∏ w : InfinitePlace E, Φ.embedding w (complexConj E (x : E)) := by
  rw [apply_ofFiniteIdele_unitEmbedding, Units.val_inv_eq_inv_val, Units.coe_prod]
  simp only [← Finset.prod_inv_distrib, hυ.infiniteComponent_mul_normPow_neg_half, inv_inv,
    Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass,
    CMType.completionEmbedding_algebraMap, complexEmbedding_complexConj]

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

/-- Twisting by a power of a splitting character and any power of the idele norm leaves the
conductor exponent at every finite place unchanged. -/
theorem IsSplitting.conductorExponent_mul_zpow_mul_normPow (hυ : υ.IsSplitting Φ)
    (k : ℤ) (s : ℂ) (v : HeightOneSpectrum (𝓞 E)) :
    (χ * υ ^ k * normPow E s).conductorExponent v = χ.conductorExponent v := by
  rw [conductorExponent_mul_of_conductorExponent_eq_zero _ _ v (conductorExponent_normPow s v),
    conductorExponent_mul_of_conductorExponent_eq_zero _ _ v
      (conductorExponent_zpow_eq_zero υ k v (hυ.conductorExponent_eq_zero v))]

end TauCeti.GlobalNumberFields.HeckeCharacter
