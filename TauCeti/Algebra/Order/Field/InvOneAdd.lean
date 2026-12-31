/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The distance `|(1 + x)⁻¹ - (1 + y)⁻¹|` and the ratios of `x` and `y`

For nonnegative `x` and `y` in an ordered field, `|(1 + x)⁻¹ - (1 + y)⁻¹|` is a distance bounded by
`1`. For positive `x` and `y`, its square bounds from below the excess of `y / x + x / y` over `2`.
If the ratios have weights `a, b ∈ [0, 1]`, the bound holds after adding the correction
`3 * (1 - a) + 3 * (1 - b)` to the weighted sum.

## Main results

* `TauCeti.sq_inv_one_add_sub_inv_one_add`: a formula for `((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2`, in any
  field.
* `TauCeti.sq_inv_one_add_sub_inv_one_add_le_one`: this square is at most `1` for `x, y ≥ 0`.
* `TauCeti.two_add_sq_inv_one_add_sub_inv_one_add_le`: for `x, y > 0` and `a, b ∈ [0, 1]`,
  `2 + ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2 ≤ y / x * a + x / y * b + (3 * (1 - a) + 3 * (1 - b))`.
-/

public section

namespace TauCeti

/-- The square of the difference of `1 / (1 + x)` and `1 / (1 + y)`, as a single fraction. -/
theorem sq_inv_one_add_sub_inv_one_add {K : Type*} [Field K] {x y : K}
    (hx : 1 + x ≠ 0) (hy : 1 + y ≠ 0) :
    ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2 = (x - y) ^ 2 / ((1 + x) ^ 2 * (1 + y) ^ 2) := by
  field_simp
  ring

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- For `x, y ≥ 0`, the square of the difference of `1 / (1 + x)` and `1 / (1 + y)` is at most
`1`. -/
theorem sq_inv_one_add_sub_inv_one_add_le_one {x y : K} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2 ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).2 <| abs_sub_le_of_nonneg_of_le
    (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    (by positivity) (inv_le_one_of_one_le₀ (by linarith))

/-- For positive `x` and `y`, a lower bound on the sum of their two ratios with weights
`a, b ∈ [0, 1]`: up to an error controlled by the deficits `1 - a` and `1 - b`, it exceeds `2` by at
least the square of `1 / (1 + x) - 1 / (1 + y)`. -/
theorem two_add_sq_inv_one_add_sub_inv_one_add_le {x y a b : K} (hx : 0 < x) (hy : 0 < y)
    (ha0 : 0 ≤ a) (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) :
    2 + ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2 ≤ y / x * a + x / y * b + (3 * (1 - a) + 3 * (1 - b)) := by
  have hd_eq := sq_inv_one_add_sub_inv_one_add
    (by positivity : 1 + x ≠ 0) (by positivity : 1 + y ≠ 0)
  have hd1 := sq_inv_one_add_sub_inv_one_add_le_one hx.le hy.le
  set d := ((1 + x)⁻¹ - (1 + y)⁻¹) ^ 2
  have h_ratio : y / x + x / y = 2 + (x - y) ^ 2 / (x * y) := by field_simp; ring
  have hd_le : d ≤ (x - y) ^ 2 / (x * y) := by
    have : x * y ≤ (1 + x) ^ 2 * (1 + y) ^ 2 := by gcongr <;> nlinarith
    rw [hd_eq]
    gcongr
  -- bound the two weights below by their minimum
  set m := min a b
  have hma : m ≤ a := min_le_left _ _
  have hmb : m ≤ b := min_le_right _ _
  have : m ≤ 1 := hma.trans ha
  have : 0 ≤ m := le_min ha0 hb0
  have h1 : 1 - m ≤ (1 - a) + (1 - b) := by rcases min_choice a b with h | h <;> linarith
  have h2 : (y / x + x / y) * m ≤ y / x * a + x / y * b := by
    rw [add_mul]
    gcongr
  have h3 : (2 + d) * m ≤ (y / x + x / y) * m := by rw [h_ratio]; gcongr
  nlinarith

end TauCeti
