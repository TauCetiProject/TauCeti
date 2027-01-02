/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Bounds for quadratic expressions

In a linearly ordered ring, a root `y` of `Y² + bY - c` satisfies `|y| < max |b| |c| + 1`: the
Cauchy bound for this quadratic. Over `ℤ` this bounds `|y|` by `max |b| |c|`, which makes searches
for integer solutions of equations quadratic in one coordinate finite.
-/

public section

namespace TauCeti

/-- For positive `xy` and `-1 < u < 1`, the quadratic lies strictly between the squares
of the difference and the sum. -/
theorem sq_add_sq_add_two_mul_mem_Ioo {R : Type*} [CommRing R] [PartialOrder R]
    [IsStrictOrderedRing R] {x y u : R} (hxy : 0 < x * y) (hu : u ∈ Set.Ioo (-1 : R) 1) :
    x ^ 2 + y ^ 2 + 2 * x * y * u ∈ Set.Ioo ((x - y) ^ 2) ((x + y) ^ 2) := by
  have h : 0 < 2 * x * y := by rw [mul_assoc]; exact mul_pos two_pos hxy
  have hl := mul_lt_mul_of_pos_left hu.1 h
  have hr := mul_lt_mul_of_pos_left hu.2 h
  constructor
  · calc
      (x - y) ^ 2 = x ^ 2 + y ^ 2 + 2 * x * y * (-1) := by ring
      _ < _ := add_lt_add_right hl _
  · calc
      _ < x ^ 2 + y ^ 2 + 2 * x * y * 1 := add_lt_add_right hr _
      _ = (x + y) ^ 2 := by ring

/-- The Cauchy bound for a root of `Y² + bY = c`: `|y| < max |b| |c| + 1`. -/
theorem abs_lt_max_add_one_of_sq_add_mul_eq {R : Type*} [Ring R] [LinearOrder R]
    [IsStrictOrderedRing R] {y b c : R} (h : y ^ 2 + b * y = c) :
    |y| < max |b| |c| + 1 := by
  have hle : |y| * |y| ≤ |b| * |y| + |c| :=
    calc |y| * |y| = |c - b * y| := by rw [← abs_mul, ← h, add_sub_cancel_right, sq]
      _ ≤ |c| + |b * y| := abs_sub _ _
      _ = |b| * |y| + |c| := by rw [abs_mul, add_comm]
  by_contra! hy
  refine hle.not_gt ?_
  calc |b| * |y| + |c| < |b| * |y| + (max |b| |c| + 1) := by
        gcongr; exact (le_max_right _ _).trans_lt (lt_add_one _)
    _ ≤ max |b| |c| * |y| + |y| :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg y)) hy
    _ = (max |b| |c| + 1) * |y| := by rw [add_mul, one_mul]
    _ ≤ |y| * |y| := mul_le_mul_of_nonneg_right hy (abs_nonneg y)

end TauCeti
