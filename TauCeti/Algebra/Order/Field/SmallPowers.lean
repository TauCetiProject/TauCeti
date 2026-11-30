/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Powers and geometric sums of small elements

For a small nonnegative element the first-order bounds `∑ k < n, a ^ k ≤ 1 + 2 * a` (for
`a ≤ 1 / 2`) and `(1 + x) ^ n ≤ 1 + 2 * (n * x)` (for `n * x ≤ 1 / 2`) hold. They control the
accumulated loss across the levels of the large-sieve tower.
-/

public section

/-- A geometric sum with ratio `0 ≤ a ≤ 1 / 2` is at most `1 + 2 * a`. -/
theorem geom_sum_le_one_add_two_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {a : K} (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ Finset.range n, a ^ k ≤ 1 + 2 * a := by
  induction n with
  | zero => simp; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ, ← Finset.sum_mul]
    have h := mul_le_mul_of_nonneg_right ih ha
    nlinarith [mul_nonneg ha (show 0 ≤ 1 - 2 * a by linarith)]

/-- If `n * x ≤ 1 / 2` with `0 ≤ x`, then `(1 + x) ^ n ≤ 1 + 2 * (n * x)`. -/
theorem one_add_pow_le_one_add_two_mul {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {x : K} (hx : 0 ≤ x) (n : ℕ) (hn : (n : K) * x ≤ 1 / 2) :
    (1 + x) ^ n ≤ 1 + 2 * (n * x) := by
  have h : ∀ m : ℕ, (1 + x) ^ m * (1 - m * x) ≤ 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, mul_assoc, Nat.cast_succ]
      refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _)).trans ih
      nlinarith [mul_nonneg (show 0 ≤ (m : K) + 1 by positivity) (sq_nonneg x)]
  have hpos : 0 < 1 - (n : K) * x := by linarith
  apply (mul_le_mul_iff_left₀ hpos).mp
  refine (h n).trans ?_
  nlinarith [mul_nonneg (show 0 ≤ (n : K) * x by positivity)
    (show 0 ≤ 1 - 2 * ((n : K) * x) by linarith)]
