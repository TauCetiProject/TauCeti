/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Binomial recurrences for Stirling numbers

Multiplying the second-kind Stirling triangle on the left by Pascal's triangle shifts both
indices up by one. For the unsigned first-kind triangle the same shift comes from multiplying
on the right. Both identities follow from the row recurrences. The second-kind recurrence
also gives closed forms for the number of partitions into two blocks and for the number
of partitions with two fewer blocks than points.

## References

* R. L. Graham, D. E. Knuth, O. Patashnik, *Concrete Mathematics*, 2nd ed., (6.15), (6.16)
  and Table 264.
* R. P. Stanley, *Enumerative Combinatorics*, vol. 1, 2nd ed., §1.9, pp. 81–82 (partitions with
  two fewer blocks than points).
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
      have step (a k : ℕ) :
          (m + 1 + 1) * (a * stirlingSecond k (m + 1)) + a * stirlingSecond k m =
            a * stirlingSecond k (m + 1) + a * stirlingSecond (k + 1) (m + 1) := by
        rw [stirlingSecond_succ_succ]
        ring
      rw [h, stirlingSecond_succ_succ (n + 1)]
      simp only [ih, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun k _ ↦ step (n.choose k) k

/-- The number of partitions of `n + 1` elements into two nonempty blocks. -/
theorem stirlingSecond_succ_two (n : ℕ) : stirlingSecond (n + 1) 2 = 2 ^ n - 1 := by
  rw [stirlingSecond_succ_succ_eq_sum_choose n 1, sum_range_succ' _ n]
  simp only [stirlingSecond_one_right, mul_one, stirlingSecond_zero_succ, mul_zero, add_zero]
  have h := sum_range_choose n
  rw [sum_range_succ' _ n, choose_zero_right] at h
  omega

/-- A partition of `n + 2` elements into `n` nonempty blocks has either one triple or two
pairs, with all remaining blocks singletons. Four elements can form two pairs in three ways. -/
theorem stirlingSecond_add_two_left (n : ℕ) :
    stirlingSecond (n + 2) n = (n + 2).choose 3 + 3 * (n + 2).choose 4 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (n + 2).choose 3 * 3 = (n + 2).choose 2 * n := by
      simpa using choose_succ_right_eq (n + 2) 2
    rw [stirlingSecond_succ_succ (n + 2), stirlingSecond_succ_self_left, ih,
      choose_succ_succ (n + 2) 2, choose_succ_succ (n + 2) 3, succ_mul, mul_comm n, ← h]
    ring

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
      calc
        _ = ∑ k ∈ range n, n * stirlingFirst n (k + 1) * (k + 1).choose m := by
          rw [sum_range_succ]
          simp [stirlingFirst_eq_zero_of_lt n.lt_succ_self]
        _ = ∑ k ∈ range (n + 1), n * stirlingFirst n k * k.choose m := by
          rw [sum_range_succ' _ n]
          simp [hzero]
        _ = _ := by simp only [ih, mul_sum, mul_assoc]
    rw [sum_range_succ' _ (n + 1)]
    simp only [stirlingFirst_succ_zero, zero_mul, add_zero, stirlingFirst_succ_succ n, add_mul,
      sum_add_distrib]
    rw [hshift]
    cases m with
    | zero =>
      rw [stirlingFirst_succ_succ (n + 1), ih 0]
      simp [succ_mul]
    | succ m =>
      simp only [choose_succ_succ, mul_add, sum_add_distrib, ← ih]
      rw [stirlingFirst_succ_succ (n + 1)]
      ring

end Nat
