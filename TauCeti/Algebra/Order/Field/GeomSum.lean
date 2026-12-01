/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Geometric sum bounds in ordered fields

Geometric sums with a small nonnegative ratio admit a uniform first-order upper bound.
-/

public section

namespace TauCeti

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

end TauCeti
