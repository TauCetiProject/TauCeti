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
`1 / (n + 1)!`. Mathlib's `numDerangements_tendsto_inv_e` gives the limit; the proof of
`numDerangements_div_factorial_eq_sum` is the first step of its proof (by Henry Swanson and
Patrick Massot).

## Main statements

* `numDerangements_div_factorial_eq_sum`: `numDerangements n / n! = ∑ k ≤ n, (-1) ^ k / k!`.
* `abs_numDerangements_div_factorial_sub_exp_le`:
  `|numDerangements n / n! - exp (-1)| ≤ 1 / (n + 1)!`.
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

/-- The proportion of derangements among the permutations of `n` points differs from `exp (-1)`
by at most `1 / (n + 1)!`. -/
theorem abs_numDerangements_div_factorial_sub_exp_le (n : ℕ) :
    |(numDerangements n : ℝ) / (n ! : ℝ) - Real.exp (-1)| ≤ 1 / (n + 1)! := by
  have hfa : Antitone fun i : ℕ ↦ 1 / (i ! : ℝ) := fun i j hij =>
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le hij)
  have hfs : Summable fun i : ℕ ↦ 1 / (i ! : ℝ) := by
    simpa only [one_pow] using Real.summable_pow_div_factorial 1
  have hexp : ∑' i : ℕ, (-1 : ℝ) ^ i / i ! = Real.exp (-1) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (expSeries_div_hasSum_exp (-1 : ℝ)).tsum_eq
  have h := alternating_series_error_bound _ hfa hfs (n + 1)
  simp only [mul_one_div, hexp] at h
  rwa [numDerangements_div_factorial_eq_sum, abs_sub_comm]

end TauCeti
