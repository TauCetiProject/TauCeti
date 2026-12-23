/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.ENNReal.Operations
import Mathlib.Algebra.Ring.GeomSum

/-!
# Finite geometric sums in the extended nonnegative reals

Mathlib's `geom_sum_mul_of_le_one` states `(∑ i < n, x ^ i) * (1 - x) = 1 - x ^ n` for truncated
subtraction and `x ≤ 1`, under order assumptions that `ℝ≥0∞` does not satisfy, since
`∞ + a ≤ ∞ + b` does not give `a ≤ b`. This file proves the identity in `ℝ≥0∞`, where it holds for
every `x`: both sides are `0` when `1 ≤ x`.
-/

public section

open scoped ENNReal

/-- In `ℝ≥0∞`, with truncated subtraction, the geometric sum `∑ i < n, x ^ i` times `1 - x` is
`1 - x ^ n`. -/
protected theorem ENNReal.geom_sum_mul_one_sub (x : ℝ≥0∞) (n : ℕ) :
    (∑ i ∈ Finset.range n, x ^ i) * (1 - x) = 1 - x ^ n := by
  obtain hx | hx := le_total x 1
  · refine ENNReal.eq_sub_of_add_eq (pow_ne_top (ne_top_of_le_ne_top one_ne_top hx)) ?_
    have h := geom_sum₂_mul_add (1 - x) x n
    simpa only [tsub_add_cancel_of_le hx, one_pow, one_mul, Finset.sum_range_reflect (x ^ ·)]
      using h
  · rw [tsub_eq_zero_of_le hx, tsub_eq_zero_of_le (one_le_pow₀ hx), mul_zero]
