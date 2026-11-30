/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Power bounds in ordered fields

Bernoulli's inequality bounds powers of a base near one uniformly up to a given exponent.
Small nonnegative powers and geometric sums also admit first-order upper bounds.
-/

public section

namespace TauCeti

/-- If the base is at least `1 - p / (N + 1)` and at least `-1`, then its powers with
exponents up to `N + 1` are at least `1 - p` for nonnegative `p`. -/
theorem one_sub_le_pow_of_le {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {p c : 𝕜} {d N : ℕ} (hp : 0 ≤ p) (hdN : d ≤ N + 1)
    (hc : -1 ≤ c) (hbase : 1 - p / (N + 1) ≤ c) :
    1 - p ≤ c ^ d := by
  have hdiv : (d : 𝕜) * (p / (N + 1)) ≤ p := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm p]
    have hd : (d : 𝕜) ≤ (N : 𝕜) + 1 := by exact_mod_cast hdN
    exact mul_le_mul_of_nonneg_right hd hp
  have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hbase 1) (Nat.cast_nonneg d)
  exact (by linarith : 1 - p ≤ 1 + d * (c - 1)).trans (one_add_mul_sub_le_pow hc d)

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

end TauCeti
