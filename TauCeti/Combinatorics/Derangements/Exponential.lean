/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Cast.Field

/-!
# The proportion of derangements

The proportion `numDerangements n / n!` of derangements among the permutations of `n` points is
the partial sum `∑ k ≤ n, (-1) ^ k / k!` of the exponential series at `-1`. By Mathlib's
alternating series bound `alternating_series_error_bound` it differs from `exp (-1)` by at most
`1 / (n + 1)!`, and it is at least `exp (-1)` for even `n` and at most `exp (-1)` for odd `n`.
Mathlib's `numDerangements_tendsto_inv_e` gives the limit; the proof of
`numDerangements_div_factorial_eq_sum` is the first step of its proof (by Henry Swanson and
Patrick Massot).

## Main statements

* `numDerangements_div_factorial_eq_sum`: `numDerangements n / n! = ∑ k ≤ n, (-1) ^ k / k!`.
* `abs_numDerangements_div_factorial_sub_exp_le`:
  `|numDerangements n / n! - exp (-1)| ≤ 1 / (n + 1)!`.
* `exp_neg_one_le_numDerangements_div_factorial` and
  `numDerangements_div_factorial_le_exp_neg_one`: the side of `exp (-1)` on which
  `numDerangements n / n!` lies, for even and for odd `n`.
-/

public section

open Finset NormedSpace

open scoped Nat

namespace TauCeti

/-- The proportion of derangements among the permutations of `n` points is the partial sum of
the exponential series at `-1` up to the term of degree `n`. -/
theorem numDerangements_div_factorial_eq_sum (n : ℕ) :
    (numDerangements n : ℝ) / n ! = ∑ k ∈ range (n + 1), (-1 : ℝ) ^ k / k ! := by
  rw [← Int.cast_natCast, numDerangements_sum]
  push_cast
  rw [sum_div]
  refine sum_congr rfl fun k hk => ?_
  have h_le : k ≤ n := mem_range_succ_iff.mp hk
  rw [Nat.ascFactorial_eq_div, add_tsub_cancel_of_le h_le]
  push_cast [Nat.factorial_dvd_factorial h_le]
  field

/-- The terms `1 / k!` of the exponential series at `1` decrease. -/
private theorem antitone_one_div_factorial : Antitone fun k : ℕ ↦ 1 / (k ! : ℝ) := fun i j hij =>
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le hij)

private theorem summable_one_div_factorial : Summable fun k : ℕ ↦ 1 / (k ! : ℝ) := by
  simpa only [one_pow] using Real.summable_pow_div_factorial 1

private theorem tsum_neg_one_pow_mul_one_div_factorial :
    ∑' k : ℕ, (-1 : ℝ) ^ k * (1 / k !) = Real.exp (-1) := by
  simp only [mul_one_div, Real.exp_eq_exp_ℝ]
  exact (expSeries_div_hasSum_exp (-1 : ℝ)).tsum_eq

/-- The proportion of derangements among the permutations of `n` points differs from `exp (-1)`
by at most `1 / (n + 1)!`. -/
theorem abs_numDerangements_div_factorial_sub_exp_le (n : ℕ) :
    |(numDerangements n : ℝ) / (n ! : ℝ) - Real.exp (-1)| ≤ 1 / (n + 1)! := by
  have h := alternating_series_error_bound _ antitone_one_div_factorial
    summable_one_div_factorial (n + 1)
  rw [tsum_neg_one_pow_mul_one_div_factorial] at h
  simp only [mul_one_div] at h
  rwa [numDerangements_div_factorial_eq_sum, abs_sub_comm]

/-- For even `n`, the proportion of derangements among the permutations of `n` points is at least
`exp (-1)`. -/
theorem exp_neg_one_le_numDerangements_div_factorial {n : ℕ} (hn : Even n) :
    Real.exp (-1) ≤ (numDerangements n : ℝ) / n ! := by
  obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.1 hn
  have h := antitone_one_div_factorial.tendsto_le_alternating_series
    summable_one_div_factorial.tendsto_alternating_series_tsum k
  rw [tsum_neg_one_pow_mul_one_div_factorial] at h
  simpa only [numDerangements_div_factorial_eq_sum, mul_one_div] using h

/-- For odd `n`, the proportion of derangements among the permutations of `n` points is at most
`exp (-1)`. -/
theorem numDerangements_div_factorial_le_exp_neg_one {n : ℕ} (hn : Odd n) :
    (numDerangements n : ℝ) / n ! ≤ Real.exp (-1) := by
  obtain ⟨k, rfl⟩ := hn
  have h := antitone_one_div_factorial.alternating_series_le_tendsto
    summable_one_div_factorial.tendsto_alternating_series_tsum (k + 1)
  rw [tsum_neg_one_pow_mul_one_div_factorial] at h
  simpa only [numDerangements_div_factorial_eq_sum, mul_one_div, mul_add_one] using h

end TauCeti
