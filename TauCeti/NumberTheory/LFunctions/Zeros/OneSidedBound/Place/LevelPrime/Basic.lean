/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.SplitPrimes
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.NumberField.CMField.ConjugateFactor

/-!
# Places of the level factor in a cyclotomic host

The places containing the integral level factor `πN` index the scalar translations used
in ramification conditions on source forms. The congruence of `N` forces residue degree one,
and `πN * conj πN = N` selects exactly half of the primes above `N`.

The level-place convention and count are those of `New.Data.piNPlaces` and
`New.Data.card_piNPlaces` in `grh/src/New/UpperBound/Objects/Columns.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public noncomputable section

open Ideal IntermediateField IsDedekindDomain Module NumberField NumberField.IsCMField
open TauCeti.NumberField
open scoped NNReal NumberField

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {C : ℝ≥0} {x : ℕ} (D : AdmissibleData P C x)

local notation "E" => P.hostField (22 * D.e)

/-- The finite places containing the integral level factor `πN`. -/
def levelPrimePlaces : Finset (HeightOneSpectrum (𝓞 E)) := by
  classical
  letI : Fact D.N.Prime := ⟨D.prime_N⟩
  exact (heightOneSpectrumPrimesOverFinset E D.N).filter (fun w ↦ D.πN ∈ w.asIdeal)

/-- An ideal of the host containing the level factor `πN` also contains the rational level
prime `N`. -/
theorem natCast_levelPrime_mem_of_πN_mem {I : Ideal (𝓞 E)}
    (h : D.πN ∈ I) : (D.N : 𝓞 E) ∈ I := by
  rw [← D.πN_mul_conj]
  exact I.mul_mem_right _ h

/-- A place belongs to the level factor exactly when its prime ideal contains `πN`. -/
@[simp] theorem mem_levelPrimePlaces_iff {w : HeightOneSpectrum (𝓞 E)} :
    w ∈ D.levelPrimePlaces ↔ D.πN ∈ w.asIdeal := by
  classical
  let : Fact D.N.Prime := ⟨D.prime_N⟩
  rw [levelPrimePlaces, Finset.mem_filter, mem_heightOneSpectrumPrimesOverFinset_iff]
  exact and_iff_right_of_imp D.natCast_levelPrime_mem_of_πN_mem

/-- Every place of the level factor lies over the rational level prime. -/
theorem liesOver_of_mem_levelPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.levelPrimePlaces) : w.asIdeal.LiesOver (span {(D.N : ℤ)}) := by
  classical
  let : Fact D.N.Prime := ⟨D.prime_N⟩
  rw [levelPrimePlaces, Finset.mem_filter] at hw
  exact liesOver_of_mem_heightOneSpectrumPrimesOverFinset hw.1

/-- The level prime splits completely in the actual cyclotomic host. -/
theorem ncard_primesOver_levelPrime : ((span {(D.N : ℤ)}).primesOver (𝓞 E)).ncard =
    finrank ℚ E := by
  let : Fact D.N.Prime := ⟨D.prime_N⟩
  exact P.ncard_primesOver_hostField_eq_finrank (22 * D.e) D.N_modEq_one_q₂

/-- Every prime ideal above the rational level prime in the cyclotomic host has ramification
index one. -/
theorem ramificationIdx_levelPrime_eq_one (w : (span {(D.N : ℤ)}).primesOver (𝓞 E)) :
    w.val.ramificationIdx ℤ = 1 :=
  w.val.ramificationIdx_eq_one_of_ncard_primesOver_int_eq_finrank _ D.ncard_primesOver_levelPrime

/-- Reduction of integers identifies the prime field with the residue field at each place
of the level factor. -/
def levelPrimeResidueEquiv (w : D.levelPrimePlaces) : ZMod D.N ≃+* (𝓞 E ⧸ w.val.asIdeal) := by
  haveI := D.liesOver_of_mem_levelPrimePlaces w.property
  exact w.val.asIdeal.zmodEquivQuotientOfNcardPrimesOverEqFinrank D.ncard_primesOver_levelPrime

/-- Each place of the level factor has residue-field cardinality `N`. -/
theorem absNorm_eq_of_mem_levelPrimePlaces {w : HeightOneSpectrum (𝓞 E)}
    (hw : w ∈ D.levelPrimePlaces) : absNorm w.asIdeal = D.N := by
  have := D.liesOver_of_mem_levelPrimePlaces hw
  exact w.asIdeal.absNorm_eq_of_ncard_primesOver_eq_finrank D.ncard_primesOver_levelPrime

/-- The rational level prime is a uniformizer in each completion above it. -/
theorem valued_levelPrime_eq_exp_neg_one (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver (span {(D.N : ℤ)})] :
    Valued.v (D.N : w.adicCompletion E) = WithZero.exp (-1) :=
  w.valued_natCast_eq_exp_neg_one_of_ncard_primesOver_eq_finrank D.ncard_primesOver_levelPrime

/-- There is one place of the level factor for every infinite place of the host, in
cardinality. In particular the number of scalar ramification tests is the number of
infinite places, not the absolute degree of the host. -/
theorem card_levelPrimePlaces : D.levelPrimePlaces.card = Fintype.card (InfinitePlace E) := by
  classical
  let : IsCMField E := IsCMField.of_isAbelianGalois E
  let : Fact D.N.Prime := ⟨D.prime_N⟩
  apply card_conjugateFactor_places D.ncard_primesOver_levelPrime (c := 1) (a := D.πN)
    (Ideal.one_notMem (span {(D.N : ℤ)}))
    (by simpa using D.πN_mul_conj)
  intro w
  exact ⟨fun h ↦ ⟨D.liesOver_of_mem_levelPrimePlaces h, D.mem_levelPrimePlaces_iff.mp h⟩,
    fun h ↦ D.mem_levelPrimePlaces_iff.mpr h.2⟩

/-- The number of places of the level factor is at most the twelfth power of the short cutoff. -/
theorem card_levelPrimePlaces_le : D.levelPrimePlaces.card ≤ x ^ 12 := by
  rw [D.card_levelPrimePlaces]
  exact_mod_cast D.host_place_count_le

end TauCeti.OneSidedBound.AdmissibleData
