/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.Level
import TauCeti.Data.Finset.Image
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.Auxiliary.ReductionOrder
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SplitPrimes
import TauCeti.NumberTheory.NumberField.CMField.ConjugateFactor
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Completion
import TauCeti.RingTheory.Ideal.LiesOver

/-!
# Residue sizes at the chosen auxiliary places

The conjugate quadratic level factor selects half the primes above each auxiliary prime.
Complete splitting makes every residue degree one, so the two blocks have the same number
of factors and their residue sizes have product `(p₀ * p₁) ^ f`. This counts the possible
scalar tuples when bounding the scalar-coset contribution to a second moment.

Each auxiliary prime `p` has an auxiliary place above it, with residue field of order `p`.
So `p ^ d - 1` divides the order of the product of the groups `GL_n(𝓞_E / w)` over the
auxiliary places `w` for `1 ≤ d ≤ n`, and for every prime `ℓ` some auxiliary place lies over an
auxiliary prime other than `ℓ`. There are exactly `2 f` auxiliary places, and a finite set of
places above `p₀` or `p₁`, which are auxiliary places and their conjugates, has at most `4 f`
elements.

The counts are those of `New.Data.card_chosenPlace` and `New.Data.prod_q_chosenPlace` in
`New/UpperBound/Objects/LiftChains.lean` of [lsernau/grh-lean][short-proof]. The divisibility
`pow_sub_one_dvd_natCard_pi_GL`, `exists_mem_auxiliaryPrimePlaces_natCast_notMem` and the bound
`card_le_of_natCast_mem` are adapted from `New.Selmer.levelPrime_pow_sub_one_dvd_chosenGroupOrder`,
`New.Selmer.exists_chosen_notMem_placesDividing` and `New.Selmer.card_le_of_subset_placesAboveM` in
`src/New/Congruences/GaloisRepresentations/AttachedRepresentations.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from lsernau/grh-lean, Copyright 2026 Anthropic, PBC).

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

/-- An auxiliary place lies over `p₁` exactly when it does not lie over `p₀`. -/
private theorem not_liesOver_p₀_iff {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.auxiliaryPrimePlaces) :
    ¬ w.asIdeal.LiesOver (span {(D.p₀ : ℤ)}) ↔ w.asIdeal.LiesOver (span {(D.p₁ : ℤ)}) := by
  have hover := D.liesOver_of_auxiliaryLevelFactor_mem (D.mem_auxiliaryPrimePlaces_iff.mp hw)
  refine ⟨hover.resolve_left, fun h₁ h₀ ↦ ?_⟩
  let : Fact D.p₀.Prime := ⟨D.prime_p₀⟩
  let : Fact D.p₁.Prime := ⟨D.prime_p₁⟩
  have hdis := disjoint_primesOverFinset_natCast (K := E) D.prime_p₀ D.prime_p₁ D.p₀_ne_p₁
  exact Finset.disjoint_left.mp hdis
    ((mem_primesOverFinset_iff (by simpa using D.prime_p₀.ne_zero) (𝓞 E)).2 ⟨w.isPrime, h₀⟩)
    ((mem_primesOverFinset_iff (by simpa using D.prime_p₁.ne_zero) (𝓞 E)).2 ⟨w.isPrime, h₁⟩)

/-- Each auxiliary prime `p` has an auxiliary place above it, with residue field of order `p`. -/
theorem exists_mem_auxiliaryPrimePlaces_liesOver {p : ℕ} (hp : p = D.p₀ ∨ p = D.p₁) :
    ∃ w ∈ D.auxiliaryPrimePlaces, w.asIdeal.LiesOver (span {(p : ℤ)}) ∧
      w.asIdeal.absNorm = p := by
  classical
  obtain ⟨w, hw⟩ : (D.auxiliaryPrimePlaces.filter
      (fun w ↦ w.asIdeal.LiesOver (span {(p : ℤ)}))).Nonempty := by
    rw [← Finset.card_pos, D.card_filter_auxiliaryPrimePlaces_liesOver hp]
    exact Fintype.card_pos
  obtain ⟨hwS, hover⟩ := Finset.mem_filter.mp hw
  exact ⟨w, hwS, hover, D.absNorm_eq_of_liesOver_auxiliary hp w⟩

/-- There are exactly `2 f` auxiliary places, `f` the number of infinite places of the host:
`f` over each auxiliary prime. -/
theorem card_auxiliaryPrimePlaces :
    D.auxiliaryPrimePlaces.card = 2 * Fintype.card (InfinitePlace E) := by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := D.auxiliaryPrimePlaces)
      (fun w ↦ w.asIdeal.LiesOver (span {(D.p₀ : ℤ)})),
    Finset.filter_congr fun w hw ↦ D.not_liesOver_p₀_iff hw,
    D.card_filter_auxiliaryPrimePlaces_liesOver (.inl rfl),
    D.card_filter_auxiliaryPrimePlaces_liesOver (.inr rfl), two_mul]

/-- The product of residue-field sizes at the chosen auxiliary places is `(p₀ * p₁) ^ f`,
where `f` is the number of infinite places of the host. -/
theorem prod_absNorm_auxiliaryPrimePlaces :
    ∏ w ∈ D.auxiliaryPrimePlaces, w.asIdeal.absNorm =
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace E) := by
  classical
  let above (p : ℕ) (w : HeightOneSpectrum (𝓞 E)) := w.asIdeal.LiesOver (span {(p : ℤ)})
  have hblock (p : ℕ) (hp : p = D.p₀ ∨ p = D.p₁) :
      ∏ w ∈ D.auxiliaryPrimePlaces with above p w, w.asIdeal.absNorm =
        p ^ Fintype.card (InfinitePlace E) := by
    calc
      _ = ∏ _w ∈ D.auxiliaryPrimePlaces with above p _w, p := by
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        have : w.asIdeal.LiesOver (span {(p : ℤ)}) := (Finset.mem_filter.mp hw).2
        exact D.absNorm_eq_of_liesOver_auxiliary hp w
      _ = _ := by
        rw [Finset.prod_const, D.card_filter_auxiliaryPrimePlaces_liesOver hp]
  rw [← Finset.prod_filter_mul_prod_filter_not D.auxiliaryPrimePlaces (above D.p₀),
    Finset.filter_congr fun w hw ↦ D.not_liesOver_p₀_iff hw, hblock D.p₀ (.inl rfl),
    hblock D.p₁ (.inr rfl), mul_pow]

/-- The product of the cardinalities of the completed residue fields at the chosen auxiliary
places is `(p₀ * p₁) ^ f`, where `f` is the number of infinite places of the host field. -/
theorem prod_natCard_residueField_auxiliaryPrimePlaces :
    (∏ w : D.auxiliaryPrimePlaces,
      Nat.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E))) =
      (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace E) := by
  calc
    (∏ w : D.auxiliaryPrimePlaces,
        Nat.card (IsLocalRing.ResidueField (w.val.adicCompletionIntegers E)))
      = ∏ w : D.auxiliaryPrimePlaces, w.val.asIdeal.absNorm :=
        Finset.prod_congr rfl fun w _ ↦ w.val.natCard_residueField_adicCompletionIntegers_eq_absNorm
    _ = ∏ w ∈ D.auxiliaryPrimePlaces, w.asIdeal.absNorm :=
        Finset.prod_coe_sort D.auxiliaryPrimePlaces (fun w ↦ w.asIdeal.absNorm)
    _ = (D.p₀ * D.p₁) ^ Fintype.card (InfinitePlace E) :=
        D.prod_absNorm_auxiliaryPrimePlaces

/-- For an auxiliary prime `p` of `D` and `1 ≤ d ≤ #ι`, `p ^ d - 1` divides the order of the
product over the auxiliary places `w` of `GL_ι(𝓞_E / w)`: some auxiliary place lies over `p`,
and its residue field has `p` elements. -/
theorem pow_sub_one_dvd_natCard_pi_GL {p : ℕ} (hp : p = D.p₀ ∨ p = D.p₁) {ι : Type*}
    [Fintype ι] [DecidableEq ι] {d : ℕ} (hd : 1 ≤ d) (hdι : d ≤ Fintype.card ι) :
    p ^ d - 1 ∣ Nat.card ((w : D.auxiliaryPrimePlaces) → GL ι (𝓞 E ⧸ w.val.asIdeal)) := by
  obtain ⟨w, hwS, -, hnorm⟩ := D.exists_mem_auxiliaryPrimePlaces_liesOver hp
  have hcard : Nat.card (𝓞 E ⧸ w.asIdeal) = p := by rw [← absNorm_eq_natCard, hnorm]
  let := Ideal.Quotient.field w.asIdeal
  rw [Nat.card_pi]
  refine Dvd.dvd.trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ ⟨w, hwS⟩))
  have := natCard_pow_sub_one_dvd_natCard_GL (𝓞 E ⧸ w.asIdeal) (n := ι) hd hdι
  rwa [hcard] at this

/-- For every prime `ℓ`, some auxiliary place `w` of `D` lies over an auxiliary prime `p ≠ ℓ`,
has residue field of order `p`, and does not lie over `ℓ`. -/
theorem exists_mem_auxiliaryPrimePlaces_natCast_notMem {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ w ∈ D.auxiliaryPrimePlaces, ∃ p, (p = D.p₀ ∨ p = D.p₁) ∧
      w.asIdeal.LiesOver (span {(p : ℤ)}) ∧ w.asIdeal.absNorm = p ∧ (ℓ : 𝓞 E) ∉ w.asIdeal := by
  classical
  obtain ⟨p, hp, hpℓ⟩ : ∃ p, (p = D.p₀ ∨ p = D.p₁) ∧ p ≠ ℓ := by
    by_cases h : D.p₀ = ℓ
    · exact ⟨D.p₁, .inr rfl, fun h' ↦ D.p₀_ne_p₁ (h.trans h'.symm)⟩
    · exact ⟨D.p₀, .inl rfl, h⟩
  obtain ⟨w, hwS, hover, hnorm⟩ := D.exists_mem_auxiliaryPrimePlaces_liesOver hp
  refine ⟨w, hwS, p, hp, hover, hnorm, fun hmem ↦ hpℓ ?_⟩
  exact (Nat.prime_dvd_prime_iff_eq (D.prime_of_auxiliary hp) hℓ).1
    ((w.asIdeal.natCast_mem_iff_dvd_of_liesOver (p := p)).1 hmem)

/-- A finite set of places of the host above `p₀` or `p₁` has at most `4 f` elements, `f` the
number of infinite places: such a place is an auxiliary place or the conjugate of one. -/
theorem card_le_of_natCast_mem {T : Finset (HeightOneSpectrum (𝓞 E))}
    (hT : ∀ w ∈ T, ((D.p₀ * D.p₁ : ℕ) : 𝓞 E) ∈ w.asIdeal) :
    T.card ≤ 4 * Fintype.card (InfinitePlace E) := by
  have h := Finset.card_le_two_mul_card_of_forall_mem_or_mem (t := D.auxiliaryPrimePlaces)
    HeightOneSpectrum.conjPlace_conjPlace fun w hw ↦
      D.mem_conjClosure_auxiliaryPrimePlaces_iff.2 (hT w hw)
  rw [card_auxiliaryPrimePlaces] at h
  omega

end TauCeti.OneSidedBound.AdmissibleData
