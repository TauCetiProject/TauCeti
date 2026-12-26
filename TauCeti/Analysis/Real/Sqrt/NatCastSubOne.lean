/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt

/-!
# The square root of `d - 1` for a natural number `d`

For a natural number `d`, the `d`-regular tree has spectral radius `2 √(d - 1)`, the bound in the
Alon–Boppana and Serre theorems and in the definition of a Ramanujan graph. This file records two
elementary facts about it: the square of `√(d - 1)` is `d - 1` with truncated subtraction
(`Real.sq_sqrt_natCast_sub_one`), and `2 √(d - 1) ≤ d` (`Real.two_mul_sqrt_natCast_sub_one_le`),
so the spectral radius of the tree is at most its degree.
-/

public section

namespace Real

/-- For a natural number `d`, the square of `√(d - 1)` is `d - 1`, with truncated subtraction on
the right (both sides vanish for `d = 0`). -/
theorem sq_sqrt_natCast_sub_one (d : ℕ) : √((d : ℝ) - 1) ^ 2 = ((d - 1 : ℕ) : ℝ) := by
  rcases d with _ | d
  · norm_num [sqrt_eq_zero']
  · rw [sq_sqrt (by simp)]
    push_cast
    ring

/-- For a natural number `d`, `2 √(d - 1) ≤ d`, since `d² - 4 (d - 1) = (d - 2)²`: the spectral
radius `2 √(d - 1)` of the `d`-regular tree is at most its degree. -/
theorem two_mul_sqrt_natCast_sub_one_le (d : ℕ) : 2 * √((d : ℝ) - 1) ≤ d := by
  refine pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg d) two_ne_zero |>.mp ?_
  rw [mul_pow, sq_sqrt_natCast_sub_one]
  rcases d with _ | d
  · simp
  · push_cast
    nlinarith [sq_nonneg ((d : ℝ) - 1)]

end Real
