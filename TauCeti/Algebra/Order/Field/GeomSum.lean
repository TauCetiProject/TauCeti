/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Linarith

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
  -- Mathlib bounds the sum by `1 / (1 - a)`, which is at most `1 + 2 * a` for `a ≤ 1 / 2`.
  have h : ∑ k ∈ Finset.range n, a ^ k ≤ 1 / (1 - a) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) ha (by linarith)
    rwa [pow_zero, ← Finset.range_eq_Ico] at h
  refine h.trans ((div_le_iff₀ (by linarith)).mpr ?_)
  nlinarith

end TauCeti
