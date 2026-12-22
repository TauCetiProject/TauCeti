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
import TauCeti.GroupTheory.OrderOfElement.MarkedFibers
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

These facts are used in the divisibility estimate at an exceptional prime. Collisions of long rows
are a cost in that estimate, and a full mark removes them. The cutoff weight, which in general
depends on the label, is constant on the labels that induce marked primes or their conjugates. Since
`D.sourceLevel` contains the spherical subgroup at each `l ∈ Λ`, source forms are invariant under
it, and the scaled Hecke operators at the marked primes act on them.

## Main results

* `TauCeti.OneSidedBound.AdmissibleData.exists_isFullMark`: a full mark exists at every
  exceptional prime `p < D.x₁`.
* `TauCeti.OneSidedBound.AdmissibleData.IsFullMark.collisionSum_placesInducing_eq_zero`: the
  collision sum outside `Φ(Λ)` vanishes for every full mark `Λ`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.notMem_bPlaces`: a label inducing a marked prime
  or its conjugate is not a b-place.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.cutoffWeight_eq`: at such a label the cutoff
  weight is `x * D.b / D.x₁`.
* `TauCeti.OneSidedBound.AdmissibleData.IsMarked.natCast_mem_asIdeal`: every prime of a marked set
  at `p` contains `p`.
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
    have hne : w.conjPlace ≠ w := P.conjPlace_ne_of_even_orderOf_placeOfInt w
      h.legendreSym_eq_neg_one (even_iff_two_dvd.mpr
        ((dvd_pow_self 2 D.e_pos.ne').trans (h.two_pow_dvd_orderOf_placeOfInt Fact.out)))
    have hpartner_mem : τ * P.placeOfInt (22 * D.e) (-((p ^ P.o₀ p : ℕ) : ℤ)) ∈ D.aPlaces := by
      rw [mem_aPlaces, map_mul, D.mem_aPlaces.mp hτ, one_mul, Nat.cast_pow,
        P.placeOfInt_neg_pow _ _ h.odd_o₀, map_pow, P.o₀_eq_orderOf_unitsMap_placeOfInt (22 * D.e),
        pow_orderOf_eq_one]
    have hconj_img : w.conjPlace ∈ D.aPlaces.image (P.hostPadicPrime (22 * D.e) p ι) := by
      refine mem_image.mpr ⟨_, hpartner_mem, ?_⟩
      rw [P.hostPadicPrime_mul_placeOfInt_neg_pow_of_odd (22 * D.e) ι τ
        h.legendreSym_eq_neg_one h.odd_o₀]
      exact (HeightOneSpectrum.conjPlace_eq_restrictScalars_smul _).symm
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
    rwa [← HeightOneSpectrum.conjPlace_eq_restrictScalars_smul]
  exact (mem_sdiff.mp hpartner_sdiff).2 hpartner

/-- A cyclotomic label whose induced prime or its conjugate lies in a marked set is not a
b-place. -/
theorem IsMarked.notMem_bPlaces (h : D.IsMarked p ι Λ) {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ ∨
      (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace ∈ Λ) :
    σ ∉ D.bPlaces := by
  -- Each marked prime is induced by an a-place `τ`, whose `u(-p)`-orbit holds every label
  -- inducing that prime or its conjugate.
  have horbit : ∀ l ∈ Λ, ∃ τ, ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e)) τ = 1 ∧
      ∀ v, P.hostPadicPrime (22 * D.e) p ι v = l ∨
        (P.hostPadicPrime (22 * D.e) p ι v).conjPlace = l →
          ∃ i : ℕ, v = P.placeOfInt (22 * D.e) (-(p : ℤ)) ^ i * τ := by
    intro l hl
    obtain ⟨τ, hτ, rfl⟩ := h.exists_mem_aPlaces l hl
    refine ⟨τ, D.mem_aPlaces.mp hτ, fun v hv ↦ ?_⟩
    refine (P.hostPadicPrime_eq_or_conjPlace_iff (22 * D.e) ι
      h.isExceptional.legendreSym_eq_neg_one v τ).mp (hv.imp_right fun hc ↦ ?_)
    rw [← hc, HeightOneSpectrum.conjPlace_conjPlace]
  exact (ZMod.unitsMap (P.q₀_dvd_q₁ (22 * D.e))).notMem_of_induced_mem_marked
    (g := P.placeOfInt (22 * D.e) (-(p : ℤ))) P.units_q₀_neg_one_ne_one
    (by rw [← P.o₀_eq_orderOf_unitsMap_placeOfInt (22 * D.e) p]; exact h.isExceptional.odd_o₀)
    (fun v hv ↦ D.bPlaces_class v hv) horbit hσ

/-- At a cyclotomic label whose induced prime or its conjugate lies in a marked set, the cutoff
weight is `x * D.b / D.x₁`. -/
theorem IsMarked.cutoffWeight_eq (h : D.IsMarked p ι Λ) {σ : (ZMod (P.q₁ (22 * D.e)))ˣ}
    (hσ : P.hostPadicPrime (22 * D.e) p ι σ ∈ Λ ∨
      (P.hostPadicPrime (22 * D.e) p ι σ).conjPlace ∈ Λ) :
    D.cutoffWeight σ = x * D.b / D.x₁ := by
  rw [D.cutoffWeight_def, ite_eq_right (h.notMem_bPlaces hσ)]

/-- Every prime of a marked set at `p` contains `p`. -/
theorem IsMarked.natCast_mem_asIdeal (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))} (hl : l ∈ Λ) :
    (p : 𝓞 (P.hostField (22 * D.e))) ∈ l.asIdeal := by
  obtain ⟨τ, -, rfl⟩ := h.exists_mem_aPlaces l hl
  exact P.natCast_mem_hostPadicPrime (22 * D.e) ι τ

/-- For a marked set `Λ` at `p`, the spherical subgroup at any `l ∈ Λ` lies in
`D.sourceLevel`. -/
theorem IsMarked.sphericalSubgroup_le_sourceLevel (h : D.IsMarked p ι Λ)
    {l : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e)))} (hl : l ∈ Λ) :
    sphericalSubgroup (P.hostField (22 * D.e)) (Fin (3 ^ D.e' + 1 - 2 ^ D.e)) l
      (h.conjPlace_ne hl) ≤ D.sourceLevel := by
  -- The primes above `p < D.x₁` contain neither `D.auxiliaryLevelFactor` nor `D.πN`; this applies
  -- to `l` and to `l.conjPlace`.
  have hp_le : p ≤ D.x₁ :=
    (TauCeti.OneSidedBound.mem_smallNonsplitPrimes.mp h.mem_smallNonsplitPrimes).1.le
  have hnotMem (v : HeightOneSpectrum (𝓞 (P.hostField (22 * D.e))))
      (hv : (p : 𝓞 (P.hostField (22 * D.e))) ∈ v.asIdeal) :
      ¬ Ideal.span {D.auxiliaryLevelFactor * D.πN} ≤ v.asIdeal := fun hle ↦
    Set.disjoint_left.mp (D.disjoint_primesOver_auxiliaryPrimePlaces_union_levelPrimePlaces hp_le)
      (TauCeti.NumberField.mem_heightOneSpectrumPrimesOverFinset_iff.mpr hv)
      ((v.isPrime.mem_or_mem (hle (Ideal.mem_span_singleton_self _))).imp
        D.mem_auxiliaryPrimePlaces_iff.mpr D.mem_levelPrimePlaces_iff.mpr)
  have hp_mem := h.natCast_mem_asIdeal hl
  exact (sphericalSubgroup_le_principalUnitaryLevel (h.conjPlace_ne hl)
    (hnotMem l hp_mem)
    (hnotMem l.conjPlace ((HeightOneSpectrum.natCast_mem_asIdeal_conjPlace_iff l p).mpr
      hp_mem))).trans D.principalUnitaryLevel_le_sourceLevel

end TauCeti.OneSidedBound.AdmissibleData
