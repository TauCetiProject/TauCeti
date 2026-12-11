/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Sum

/-!
# Binomial recurrences for Stirling numbers

Multiplying the second-kind Stirling triangle on the left by Pascal's triangle shifts both
indices up by one. For the unsigned first-kind triangle the same shift comes from multiplying
on the right. Both identities follow from the row recurrences.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., (6.15) and (6.16).
-/

public section

open Finset

namespace Nat

/-- The binomial transform of column `m` of the second-kind Stirling triangle is column
`m + 1` starting at row one. -/
theorem stirlingSecond_succ_succ_eq_sum_choose (n m : ℕ) :
    stirlingSecond (n + 1) (m + 1) = ∑ k ∈ range (n + 1), n.choose k * stirlingSecond k m := by
  induction n generalizing m with
  | zero => simp [stirlingSecond_succ_succ]
  | succ n ih =>
    cases m with
    | zero =>
      rw [sum_range_succ']
      simp [stirlingSecond_one_right]
    | succ m =>
      have h := sum_choose_succ_mul (fun k _ ↦ stirlingSecond k (m + 1)) n
      simp only [cast_id] at h
      rw [h, stirlingSecond_succ_succ (n + 1), ih (m + 1), ih m, mul_sum,
        ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ ↦ ?_
      rw [stirlingSecond_succ_succ, mul_add, succ_mul, add_assoc, add_left_comm, mul_left_comm]

/-- Summing the unsigned first-kind Stirling numbers of row `n` against the binomial
coefficients `k.choose m` gives entry `m + 1` of the next row. -/
theorem stirlingFirst_succ_succ_eq_sum_choose (n m : ℕ) :
    stirlingFirst (n + 1) (m + 1) = ∑ k ∈ range (n + 1), stirlingFirst n k * k.choose m := by
  induction n generalizing m with
  | zero => cases m <;> simp [stirlingFirst_succ_succ]
  | succ n ih =>
    -- Shift the term carrying the row multiplier. Both discarded endpoints vanish.
    have hzero : n * stirlingFirst n 0 = 0 := by cases n <;> simp
    have hshift : ∑ k ∈ range (n + 1), n * stirlingFirst n (k + 1) * (k + 1).choose m =
        n * stirlingFirst (n + 1) (m + 1) := by
      rw [ih, mul_sum, sum_range_succ, sum_range_succ' _ n]
      simp [stirlingFirst_eq_zero_of_lt n.lt_succ_self, ← mul_assoc, hzero]
    rw [sum_range_succ' _ (n + 1), stirlingFirst_succ_zero, zero_mul, add_zero]
    simp only [stirlingFirst_succ_succ n, add_mul, sum_add_distrib]
    rw [hshift]
    cases m with
    | zero =>
      rw [stirlingFirst_succ_succ (n + 1), stirlingFirst_succ_zero, add_zero, succ_mul, ih 0]
      simp
    | succ m =>
      simp only [choose_succ_succ, mul_add, sum_add_distrib, ← ih]
      rw [stirlingFirst_succ_succ (n + 1), succ_mul, add_assoc, add_comm
        (stirlingFirst (n + 1) (m + 1 + 1))]

end Nat
