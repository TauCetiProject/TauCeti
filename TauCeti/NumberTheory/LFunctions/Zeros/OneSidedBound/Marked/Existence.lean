/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Marked.ScalingExponent
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Collision.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SourceForms
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.FrobeniusOrbit
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.SmallPrimeDisjointness
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SplitHecke.PrincipalLevel

/-!
# Existence and properties of marked sets and full marks

At an exceptional prime `p < D.x₁` with a `p`-adic embedding `ι` of `ℂ`, a full mark exists:
taking from each conjugate pair of primes induced by a-places the smaller prime in an arbitrary
linear order produces a marked set containing `w_τ` or `conj w_τ` for every a-place `τ`. A full
mark eliminates all long-row collisions outside its inducing set `Φ(Λ)`. Any cyclotomic label
inducing a marked prime or its conjugate avoids `D.bPlaces`, so its cutoff weight is `x * b / x₁`.
Finally, for every `l ∈ Λ`, the spherical subgroup at `l` lies in `D.sourceLevel`.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.exists_isFullMark`: a full mark exists at every
  exceptional prime `p < D.x₁`.
* `TauCeti.OneSidedBound.AdmissibleData.IsFullMark.collisionSum_placesInducing_eq_zero`: the
  collision sum outside `Φ(Λ)` vanishes for every full mark `Λ`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.notMem_bPlaces`: a label inducing a marked prime
  or its conjugate is not a b-place.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.cutoffWeight_eq`: at such a label the cutoff
  weight is `x * D.b / D.x₁`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.sphericalSubgroup_le_sourceLevel`: the spherical
  subgroup at any prime of a marked set lies in `D.sourceLevel`.

## Provenance

Adapted from `grh/src/New/UpperBound/Divisibility/MarkedPrimes.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at commit
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC),
declarations `New.Data.exists_isFullMark`,
`New.Data.IsFullMark.collisionSum_placesInducing_eq_zero`, `New.Data.IsMarked.notMem_bPlaces`,
`New.Data.IsMarked.cast_weight_eq`, and `New.Data.IsMarked.maxCompactAt_le_levelX`.
-/

public noncomputable section

open Finset IsDedekindDomain NumberField TauCeti.finiteAdelicUnitaryGroup
open scoped NNReal NumberField Pointwise

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} {D : AdmissibleData P vacuumBound x}
  {F : Type*} [NormedDivisionRing F] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  {ι : ℂ →+* F} {Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))}

/-- Every exceptional prime `p < D.x₁` admits a full mark: a marked set of primes above `p`
containing, for each a-place `τ`, either the prime induced by `τ` or its complex conjugate. -/
theorem exists_isFullMark (D : AdmissibleData P vacuumBound x) (ι : ℂ →+* F)
    (hp : p < D.x₁) (h : D.IsExceptional p) :
    ∃ Λ : Finset (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))), D.IsFullMark p ι Λ := by
  classical
  obtain ⟨(_ : LinearOrder (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))), -⟩ :=
    exists_wellFoundedLT (HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))
  refine ⟨(D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι)).filter
    fun l ↦ l < l.conjPlace, ?_, fun τ hτ ↦ ?_⟩
  · refine ⟨h, TauCeti.OneSidedBound.mem_smallNonsplitPrimes.mpr ⟨hp, h.legendreSym_ne_one⟩,
      fun l hl hconj ↦ lt_asymm (mem_filter.mp hl).2
        (by simpa [HeightOneSpectrum.conjPlace_conjPlace] using (mem_filter.mp hconj).2),
      fun l hl ↦ mem_image.mp (mem_filter.mp hl).1⟩
  · let w := P.hostPadicPrime (22 * D.e) p ι τ
    have : w.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
      dsimp only [w]; rw [P.hostPadicPrime_def]
      exact (ι.comp (P.hostEmbedding (22 * D.e) τ).toRingHom).liesOver_span_padicPrime p
    have hne : w.conjPlace ≠ w := P.conjPlace_ne_of_even_orderOf_placeOfInt w
      h.legendreSym_eq_neg_one (even_iff_two_dvd.mpr
        ((dvd_pow_self 2 D.e_pos.ne').trans (h.two_pow_dvd_orderOf_placeOfInt Fact.out)))
    have hpartner_mem : τ * P.placeOfInt (22 * D.e) (-((p ^ P.o₀ p : ℕ) : ℤ)) ∈ D.aPlaces := by
      have hneg : ((-((p ^ P.o₀ p : ℕ) : ℤ) : ℤ) : ZMod P.q₀) =
          ((-(p : ℤ) : ℤ) : ZMod P.q₀) ^ P.o₀ p := by push_cast; rw [h.odd_o₀.neg_pow]
      rw [mem_aPlaces, map_mul, D.mem_aPlaces.mp hτ, one_mul, P.unitsMap_placeOfInt, hneg]
      obtain ⟨u, hu⟩ : IsUnit ((-(p : ℤ) : ℤ) : ZMod P.q₀) := by
        simpa using (P.isUnit_natCast_of_legendreSym_ne_one Fact.out h.legendreSym_ne_one).neg
      rw [← hu, ← Units.val_pow_eq_pow_val, Units.unitOrOne_val, Parameters.o₀_def, ← hu,
        Units.unitOrOne_val, pow_orderOf_eq_one]
    have hconj_img : w.conjPlace ∈ D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι) := by
      refine mem_image.mpr ⟨_, hpartner_mem, ?_⟩
      rw [P.hostPadicPrime_mul_placeOfInt_neg_pow_of_odd (22 * D.e) ι τ
        h.legendreSym_eq_neg_one h.odd_o₀]
      refine HeightOneSpectrum.ext ?_
      rw [HeightOneSpectrum.asIdeal_smul, HeightOneSpectrum.asIdeal_conjPlace]
      -- `restrictScalars ℚ` acts on ideals via the same underlying ring automorphism
      rfl
    rcases lt_or_gt_of_ne hne.symm with hlt | hlt
    · exact Or.inl (mem_filter.mpr ⟨mem_image_of_mem _ hτ, hlt⟩)
    · exact Or.inr (mem_filter.mpr ⟨hconj_img, by rwa [HeightOneSpectrum.conjPlace_conjPlace]⟩)

/-- For a full mark `Λ`, there are no long-row collisions outside the set `Φ(Λ)` of labels
inducing a prime of `Λ`, so the collision sum vanishes. -/
theorem IsFullMark.collisionSum_placesInducing_eq_zero (h : D.IsFullMark p ι Λ) :
    D.collisionSum p (D.placesInducing p ι Λ) = 0 := by
  refine collisionSum_eq_zero_of_forall_not_isCollision fun τ e hc ↦ ?_
  obtain ⟨-, hτ_sdiff, hpartner_sdiff⟩ := isCollision_iff.mp hc
  obtain ⟨hτ_a, hτ_not⟩ := mem_sdiff.mp hτ_sdiff
  have hconj : (P.hostPadicPrime (22 * D.e) p ι τ).conjPlace ∈ Λ :=
    (h.mem_or_conjPlace_mem τ hτ_a).resolve_left (by simpa using hτ_not)
  have hpartner : P.placeOfInt (22 * D.e) (-((p : ℤ) ^ e)) * τ ∈ D.placesInducing p ι Λ := by
    rw [mem_placesInducing, mul_comm _ τ]
    have hcast : -((p : ℤ) ^ e) = -((p ^ e : ℕ) : ℤ) := by push_cast; rfl
    rw [hcast, P.hostPadicPrime_mul_placeOfInt_neg_pow_of_odd (22 * D.e) ι τ
      h.isExceptional.legendreSym_eq_neg_one hc.odd]
    have heq : (NumberField.IsCMField.complexConj (P.hostField (22 * D.e))).restrictScalars ℚ •
        P.hostPadicPrime (22 * D.e) p ι τ = (P.hostPadicPrime (22 * D.e) p ι τ).conjPlace := by
      refine HeightOneSpectrum.ext ?_
      rw [HeightOneSpectrum.asIdeal_smul, HeightOneSpectrum.asIdeal_conjPlace]
      -- `restrictScalars ℚ` acts on ideals via the same underlying ring automorphism
      rfl
    rwa [heq]
  exact (mem_sdiff.mp hpartner_sdiff).2 hpartner

/-- A cyclotomic label whose induced prime or its conjugate lies in a marked set is not a
b-place. -/
theorem IsMarked.notMem_bPlaces (h : D.IsMarked p ι Λ) {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ ∨
      (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace ∈ Λ) :
    σ ∉ D.bPlaces := by
  intro hb
  obtain ⟨τ, hτ_a, hτ_eq⟩ : ∃ τ ∈ D.aPlaces,
      P.hostPadicPrime (22 * D.e) p ι τ = P.hostPadicPrime (22 * D.e) p ι σ ∨
        P.hostPadicPrime (22 * D.e) p ι τ = (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace := by
    rcases hσ with hmem | hmem
    · obtain ⟨τ, hτ, heq⟩ := h.exists_mem_aPlaces _ hmem
      exact ⟨τ, hτ, Or.inl heq⟩
    · obtain ⟨τ, hτ, heq⟩ := h.exists_mem_aPlaces _ hmem
      exact ⟨τ, hτ, Or.inr heq⟩
  obtain ⟨i, rfl⟩ :=
    (P.hostPadicPrime_eq_or_conjPlace_iff (22 * D.e) ι h.isExceptional.legendreSym_eq_neg_one τ
      σ).mp hτ_eq
  let red := ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e))
  let c := red (P.placeOfInt (22 * D.e) (-(p : ℤ)))
  have hneg : -(c ^ i) = 1 := by
    have ha := D.mem_aPlaces.mp hτ_a
    rw [map_mul, map_pow, D.bPlaces_class σ hb, mul_neg, mul_one] at ha
    exact ha
  have hord : c ^ P.o₀ p = 1 := by
    rw [P.o₀_eq_orderOf_unitsMap_placeOfInt (22 * D.e) p]
    exact pow_orderOf_eq_one c
  have h1 : (1 : (ZMod P.q₀)ˣ) = -1 := by
    calc (1 : (ZMod P.q₀)ˣ) = (-(c ^ i)) ^ P.o₀ p := by rw [hneg, one_pow]
      _ = -((c ^ P.o₀ p) ^ i) := by rw [h.isExceptional.odd_o₀.neg_pow, pow_right_comm]
      _ = -1 := by rw [hord, one_pow]
  exact P.units_q₀_neg_one_ne_one h1.symm

/-- At a cyclotomic label whose induced prime or its conjugate lies in a marked set, the cutoff
weight is `x * D.b / D.x₁`. -/
theorem IsMarked.cutoffWeight_eq (h : D.IsMarked p ι Λ) {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ ∨
      (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace ∈ Λ) :
    D.cutoffWeight σ = x * D.b / D.x₁ := by
  rw [D.cutoffWeight_def, ite_eq_right (h.notMem_bPlaces hσ)]

/-- The spherical subgroup at any prime of a marked set lies in `D.sourceLevel`: `p < D.x₁`
divides none of the level primes `p₀, p₁, N`, so neither `l` nor `l.conjPlace` contains the
product `D.auxiliaryLevelFactor * D.πN`. -/
theorem IsMarked.sphericalSubgroup_le_sourceLevel (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))} (hl : l ∈ Λ) :
    sphericalSubgroup (P.hostField (22 * D.e)) (Fin (3 ^ D.e' + 1 - 2 ^ D.e)) l
      (h.conjPlace_ne hl) ≤ D.sourceLevel := by
  have hp_le : p ≤ D.x₁ :=
    (TauCeti.OneSidedBound.mem_smallNonsplitPrimes.mp h.mem_smallNonsplitPrimes).1.le
  have hp_mem : (p : 𝓞 (P.hostField (22 * D.e))) ∈ l.asIdeal := by
    obtain ⟨τ, -, rfl⟩ := h.exists_mem_aPlaces l hl
    rw [P.hostPadicPrime_def]
    exact (ι.comp (P.hostEmbedding (22 * D.e) τ).toRingHom).natCast_p_mem_padicPrime p
  have hnotMem : ∀ v : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))),
      (p : 𝓞 (P.hostField (22 * D.e))) ∈ v.asIdeal →
      ¬ Ideal.span {D.auxiliaryLevelFactor * D.πN} ≤ v.asIdeal := by
    intro v hv hle
    have hmem : D.auxiliaryLevelFactor * D.πN ∈ v.asIdeal := hle (Ideal.subset_span rfl)
    have hmod : ((D.p₀ * D.p₁ * D.N : ℕ) : 𝓞 (P.hostField (22 * D.e))) ∈ v.asIdeal := by
      have hprod : D.auxiliaryLevelFactor *
          algebraMap (𝓞 P.baseField) (𝓞 (P.hostField (22 * D.e))) D.πM *
          (D.πN * NumberField.IsCMField.ringOfIntegersComplexConj (P.hostField (22 * D.e)) D.πN) =
          ((D.p₀ * D.p₁ * D.N : ℕ) : 𝓞 (P.hostField (22 * D.e))) := by
        rw [D.auxiliaryLevelFactor_mul, D.πN_mul_conj]
        push_cast
        ring
      have hrearr : D.auxiliaryLevelFactor *
          algebraMap (𝓞 P.baseField) (𝓞 (P.hostField (22 * D.e))) D.πM *
          (D.πN * NumberField.IsCMField.ringOfIntegersComplexConj (P.hostField (22 * D.e)) D.πN) =
          (D.auxiliaryLevelFactor * D.πN) *
          (algebraMap (𝓞 P.baseField) (𝓞 (P.hostField (22 * D.e))) D.πM *
            NumberField.IsCMField.ringOfIntegersComplexConj (P.hostField (22 * D.e)) D.πN) := by
        ring
      rw [← hprod, hrearr]
      exact v.asIdeal.mul_mem_right _ hmem
    exact D.natCast_level_modulus_notMem Fact.out hp_le hv hmod
  exact (sphericalSubgroup_le_principalUnitaryLevel (h.conjPlace_ne hl)
    (hnotMem l hp_mem)
    (hnotMem l.conjPlace ((HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff l p).mpr
      hp_mem))).trans D.principalUnitaryLevel_le_sourceLevel

end TauCeti.OneSidedBound.AdmissibleData
