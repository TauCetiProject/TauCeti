/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Cast.Field
import TauCeti.Analysis.SpecialFunctions.Exp.Taylor

/-!
# The proportion of derangements

The proportion `numDerangements n / n!` of derangements among the permutations of `n` points is
the partial sum `∑ k ≤ n, (-1) ^ k / k!` of the exponential series at `-1`. By the remainder bound
`Real.abs_exp_sub_sum_range_le_of_nonpos` for that series it differs from `exp (-1)` by at most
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

open Finset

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
  rw [numDerangements_div_factorial_eq_sum, abs_sub_comm]
  simpa using Real.abs_exp_sub_sum_range_le_of_nonpos (-1) (n + 1) (by norm_num)

/-- For even `n`, the proportion of derangements among the permutations of `n` points is at least
`exp (-1)`. -/
theorem exp_neg_one_le_numDerangements_div_factorial {n : ℕ} (hn : Even n) :
    Real.exp (-1) ≤ (numDerangements n : ℝ) / n ! := by
  -- the next term `-1 / (n + 1)!` outweighs the error `1 / (n + 2)!` after it
  have h := (abs_le.1 (abs_numDerangements_div_factorial_sub_exp_le (n + 1))).1
  have hfac : 1 / ((n + 1 + 1)! : ℝ) ≤ 1 / (n + 1)! :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ _))
  rw [numDerangements_div_factorial_eq_sum, sum_range_succ,
    ← numDerangements_div_factorial_eq_sum, hn.add_one.neg_one_pow, neg_div] at h
  linarith

/-- For odd `n`, the proportion of derangements among the permutations of `n` points is at most
`exp (-1)`. -/
theorem numDerangements_div_factorial_le_exp_neg_one {n : ℕ} (hn : Odd n) :
    (numDerangements n : ℝ) / n ! ≤ Real.exp (-1) := by
  rw [numDerangements_div_factorial_eq_sum]
  exact Real.sum_le_exp_of_even hn.add_one (-1)

end TauCeti
