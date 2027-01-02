/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs

/-!
# Absolute values of elements clamped to an interval around zero

In a linearly ordered additive group, `max a (min b x)` clamps `x` to the interval `[a, b]`.
Clamping to an interval containing `0` does not increase the absolute value. For such an interval
the absolute value of `x` clamped to `[a, b]` is the difference of `x` clamped to `[0, b]` and `x`
clamped to `[a, 0]`. The group need not be commutative.

For further properties of symmetric intervals see `TauCeti.Algebra.Order.Group.MinMax`.

## Main results

* `TauCeti.abs_max_min_le_abs_of_nonpos_of_nonneg`: `|max a (min b x)| ≤ |x|` for `a ≤ 0 ≤ b`.
* `TauCeti.abs_max_min_eq_sub_of_nonpos_of_nonneg`:
  `|max a (min b x)| = max 0 (min b x) - max a (min 0 x)` for `a ≤ 0 ≤ b`.
-/

public section

namespace TauCeti

variable {α : Type*} [AddGroup α] [LinearOrder α] [AddLeftMono α]

/-- Clamping to an interval `[a, b]` containing `0` does not increase the absolute value. -/
theorem abs_max_min_le_abs_of_nonpos_of_nonneg [AddRightMono α] {a b : α} (ha : a ≤ 0)
    (hb : 0 ≤ b) (x : α) :
    |max a (min b x)| ≤ |x| := by
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right (ha.trans (le_min hb hx))]
    exact abs_le_abs_of_nonneg (le_min hb hx) (min_le_right _ _)
  · rw [min_eq_right (hx.trans hb), abs_of_nonpos (max_le ha hx), abs_of_nonpos hx]
    exact neg_le_neg_iff.2 (le_max_right _ _)

/-- The absolute value of `x` clamped to an interval `[a, b]` containing `0`, split by sign: it is
the difference of `x` clamped to `[0, b]` and `x` clamped to `[a, 0]`. -/
theorem abs_max_min_eq_sub_of_nonpos_of_nonneg {a b : α} (ha : a ≤ 0) (hb : 0 ≤ b) (x : α) :
    |max a (min b x)| = max 0 (min b x) - max a (min 0 x) := by
  rcases le_total 0 x with hx | hx
  · rw [min_eq_left hx, max_eq_right ha, sub_zero, max_eq_right (le_min hb hx),
      max_eq_right (ha.trans (le_min hb hx)), abs_of_nonneg (le_min hb hx)]
  · rw [min_eq_right hx, min_eq_right (hx.trans hb), max_eq_left hx, zero_sub,
      abs_of_nonpos (max_le ha hx)]

end TauCeti
