/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.DivisibilityNormalization
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetScale
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.JetSize
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.Place.PrimeSum
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.TotalRemainder

/-!
# Prime sums and gain cancellation on admissible theta-lift data

The direction-row cost subtracts a capped prime sum at each weight, whereas the long-row
cost subtracts the deviation of a second capped sum from its logarithmic main term.
The weighted prime gains restore both subtracted sums. The summation uses the small
nonsplit primes from the rational gain factor.

The normalizations follow `New.Data.mainAmount` and `New.Data.mainPrimeSum` in
`New/Reduction/PrimeSums.lean`, and the cancellation follows
`New.Data.mainAmount_sub_add_two_mul_sum_gain` in `New/UpperBound/Size/ArchimedeanSize.lean`
of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh/src).
-/

public section

open Finset Real
open scoped BigOperators NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {v : ℝ≥0} {x : ℕ}

/-- The analytic total remainder is the sum of the actual long-row deviations, using the
integral caps of the lift diagrams. -/
theorem totalRemainder_eq_sum_sub_mainPrimeSum (D : AdmissibleData P v x) :
    let s := 22 * D.e
    let a := x * D.b
    let expected := (a : ℝ) * (log a - (𝔼 τ, log (D.cutoffWeight τ)) + (logDerivMean P.d 1 1).re)
    P.totalRemainder s D.bPlaces a a x D.x₁ =
      ∑ τ ∈ D.aPlaces, (P.primeSum D a τ - expected) := by
  simp only [Parameters.totalRemainder_def, Parameters.primeSum_def, aPlaces_def,
    Fintype.expect_eq_sum_div_card, D.cast_cutoffWeight, Nat.cast_mul]

/-- Adding back the weighted gains leaves just the expected long-row cost and the
archimedean jet costs of the direction rows. -/
theorem mul_directionAmount_sub_mul_totalRemainder_add_two_mul_sum_primeGain
    (D : AdmissibleData P v x) :
    let s := 22 * D.e
    let a := x * D.b
    let m := (2 : ℕ) ^ D.e
    let k := 3 ^ D.e' + 1 - m
    let c := log ((D.p₀ : ℝ) * D.p₁ / P.jetScale (P.hostField s))
    let expected := (a : ℝ) * (log a - (𝔼 τ, log (D.cutoffWeight τ)) + (logDerivMean P.d 1 1).re)
    (m : ℝ) * k * directionAmount univ D.cutoffWeight c
        (fun τ ↦ P.primeSum D (D.cutoffWeight τ) τ) -
      (m : ℝ) * P.totalRemainder s D.bPlaces a a x D.x₁ +
      2 * (∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log p.val) =
    (m : ℝ) * D.aPlaces.card * expected + (m : ℝ) * k * ∑ τ, jetSize c (D.cutoffWeight τ) := by
  intro s a m k c expected
  let gain := chainPrimeGain P.d a m k D.aPlaces a (fun τ ↦ D.cutoffWeight τ)
    (fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ)
  have hcut : D.x₁ ≤ a := Nat.le_of_dvd (Nat.mul_pos D.x_pos D.b_pos) D.x₁_dvd_mul_b
  have hsum : (∑ p ∈ smallNonsplitPrimes P.d D.x₁, D.primeGain p * log p.val) =
      ∑ p ∈ (Nat.primesLE a).filter (fun p : ℕ ↦ (p : ℝ) < D.x₁ ∧ legendreSym P.d p ≠ 1),
        gain p * log p := by
    simp only [D.primeGain_def]
    simpa only [Nat.cast_lt] using
      sum_smallNonsplitPrimes_eq_sum_filter_primesLE P.d (hcut.trans (Nat.le_succ a))
        (fun p ↦ gain p * log p)
  rw [D.totalRemainder_eq_sum_sub_mainPrimeSum, directionAmount_def, hsum]
  simpa only [Parameters.primeSum_def, Parameters.placePrimeSum_def, gain] using
    mul_sum_sub_sub_add_two_mul_sum_chainPrimeGain_eq P.d
      (A := a) (m := m) (k := k) (S := D.aPlaces) (next := fun n τ ↦ P.placeOfInt s (-(n : ℤ)) * τ)
      (Nat.cast_pos.mpr D.x₁_pos) (Nat.cast_nonneg a)
      (fun τ ↦ (D.cast_cutoffWeight_mem_Icc τ).1) (fun τ ↦ (D.cast_cutoffWeight_mem_Icc τ).2)
      (fun τ ↦ jetSize c (D.cutoffWeight τ)) expected

end TauCeti.OneSidedBound.AdmissibleData
