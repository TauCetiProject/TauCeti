/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SplitPrimes
import TauCeti.NumberTheory.NumberField.CMField.ConjugateFactor
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Residue sizes at the chosen auxiliary places

The conjugate quadratic level factor selects half the primes above each auxiliary prime.
Complete splitting makes every residue degree one, so the two blocks have the same number
of factors and their residue sizes have product `(p₀ * p₁) ^ f`; more generally the product of
any function of the residue sizes is that of the two primes, raised to the power `f`. This
counts the possible scalar tuples when bounding the scalar-coset contribution to a second moment,
and the order of the group `∏_w GL_n(𝔽_w)` over the chosen places.

The counts are those of `New.Data.card_chosenPlace` and `New.Data.prod_q_chosenPlace` in
`New/UpperBound/Objects/LiftChains.lean` of [lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/LiftChains.lean
-/

public noncomputable section

open Ideal IntermediateField IsDedekindDomain Module NumberField NumberField.IsCMField
open TauCeti.NumberField
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)
local notation "z" => D.auxiliaryLevelFactor

private theorem prime_of_auxiliary {p : ℕ} (hp : p = D.p₀ ∨ p = D.p₁) : p.Prime :=
  hp.elim (· ▸ D.prime_p₀) (· ▸ D.prime_p₁)

/-- Both rational auxiliary primes split completely in the host. -/
private theorem auxiliary_split {p : ℕ} (hp : p = D.p₀ ∨ p = D.p₁) :
    ((span {(p : ℤ)}).primesOver (𝓞 E)).ncard = finrank ℚ E := by
  let : Fact p.Prime := ⟨D.prime_of_auxiliary hp⟩
  exact P.ncard_primesOver_hostField_eq_finrank (22 * D.e)
    (hp.elim (· ▸ D.p₀_modEq_one_q₂) (· ▸ D.p₁_modEq_one_q₂))

open scoped Classical in
/-- Over a completely split auxiliary prime `p`, the places selected by the quadratic
level factor are exactly `f` in number, where `f` is the number of infinite places. -/
theorem card_filter_auxiliaryPrimePlaces_liesOver {p : ℕ} (hp : p = D.p₀ ∨ p = D.p₁) :
    (D.auxiliaryPrimePlaces.filter (fun w ↦ w.asIdeal.LiesOver (span {(p : ℤ)}))).card =
      Fintype.card (InfinitePlace E) := by
  classical
  let pI : Ideal ℤ := span {(p : ℤ)}
  obtain ⟨q, hq, hpq, hM⟩ : ∃ q : ℕ, q.Prime ∧ p ≠ q ∧ D.p₀ * D.p₁ = p * q := by
    rcases hp with rfl | rfl
    · exact ⟨D.p₁, D.prime_p₁, D.p₀_ne_p₁, rfl⟩
    · exact ⟨D.p₀, D.prime_p₀, D.p₀_ne_p₁.symm, mul_comm ..⟩
  have hc : (q : ℤ) ∉ pI := by
    rw [mem_span_singleton, Int.natCast_dvd_natCast]
    exact mt (hq.dvd_iff_eq (D.prime_of_auxiliary hp).ne_one).mp hpq.symm
  have hmul : z * ringOfIntegersComplexConj E z = algebraMap ℤ (𝓞 E) ((p : ℤ) * q) := by
    rw [D.ringOfIntegersComplexConj_auxiliaryLevelFactor]
    simpa only [map_mul, map_natCast, ← Nat.cast_mul, hM] using D.auxiliaryLevelFactor_mul
  apply card_conjugateFactor_places (D.auxiliary_split hp) hc hmul
  intro w
  rw [Finset.mem_filter, D.mem_auxiliaryPrimePlaces_iff, and_comm]

/-- Every place of the host above either auxiliary prime `p` has residue-field size `p`. -/
theorem absNorm_eq_of_liesOver_auxiliary {p : ℕ} (hp : p = D.p₀ ∨ p = D.p₁)
    (w : HeightOneSpectrum (𝓞 E)) [w.asIdeal.LiesOver (span {(p : ℤ)})] :
    w.asIdeal.absNorm = p := by
  let : Fact p.Prime := ⟨D.prime_of_auxiliary hp⟩
  exact w.asIdeal.absNorm_eq_of_ncard_primesOver_eq_finrank (D.auxiliary_split hp)

/-- For any function `g` of the residue-field size, the product of `g (N w)` over the chosen
auxiliary places `w` is `(g p₀ * g p₁) ^ f`, where `f` is the number of infinite places of the
host: there are `f` chosen places above each auxiliary prime, each of norm that prime. -/
theorem prod_comp_absNorm_auxiliaryPrimePlaces {M : Type*} [CommMonoid M] (g : ℕ → M) :
    ∏ w ∈ D.auxiliaryPrimePlaces, g w.asIdeal.absNorm =
      (g D.p₀ * g D.p₁) ^ Fintype.card (InfinitePlace E) := by
  classical
  let above (p : ℕ) (w : HeightOneSpectrum (𝓞 E)) := w.asIdeal.LiesOver (span {(p : ℤ)})
  have hpart (w : HeightOneSpectrum (𝓞 E)) (hw : w ∈ D.auxiliaryPrimePlaces) :
      ¬ above D.p₀ w ↔ above D.p₁ w := by
    have hover := D.liesOver_of_auxiliaryLevelFactor_mem (D.mem_auxiliaryPrimePlaces_iff.mp hw)
    refine ⟨hover.resolve_left, fun h₁ h₀ ↦ ?_⟩
    let : Fact D.p₀.Prime := ⟨D.prime_p₀⟩
    let : Fact D.p₁.Prime := ⟨D.prime_p₁⟩
    have hdis := disjoint_primesOverFinset_natCast (K := E) D.prime_p₀ D.prime_p₁ D.p₀_ne_p₁
    exact Finset.disjoint_left.mp hdis
      ((mem_primesOverFinset_iff (by simpa using D.prime_p₀.ne_zero) (𝓞 E)).2 ⟨w.isPrime, h₀⟩)
      ((mem_primesOverFinset_iff (by simpa using D.prime_p₁.ne_zero) (𝓞 E)).2 ⟨w.isPrime, h₁⟩)
  have hblock (p : ℕ) (hp : p = D.p₀ ∨ p = D.p₁) :
      ∏ w ∈ D.auxiliaryPrimePlaces with above p w, g w.asIdeal.absNorm =
        g p ^ Fintype.card (InfinitePlace E) := by
    calc
      _ = ∏ _w ∈ D.auxiliaryPrimePlaces with above p _w, g p := by
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have : w.asIdeal.LiesOver (span {(p : ℤ)}) := (Finset.mem_filter.mp hw).2
        rw [D.absNorm_eq_of_liesOver_auxiliary hp w]
      _ = _ := by
        rw [Finset.prod_const, D.card_filter_auxiliaryPrimePlaces_liesOver hp]
  rw [← Finset.prod_filter_mul_prod_filter_not D.auxiliaryPrimePlaces (above D.p₀),
    Finset.filter_congr hpart, hblock D.p₀ (.inl rfl), hblock D.p₁ (.inr rfl), mul_pow]

/-- The product of residue-field sizes at the chosen auxiliary places is `(p₀ * p₁) ^ f`,
where `f` is the number of infinite places of the host. -/
theorem prod_absNorm_auxiliaryPrimePlaces :
    ∏ w ∈ D.auxiliaryPrimePlaces, w.asIdeal.absNorm =
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace E) :=
  D.prod_comp_absNorm_auxiliaryPrimePlaces id

end TauCeti.OneSidedBound.AdmissibleData
