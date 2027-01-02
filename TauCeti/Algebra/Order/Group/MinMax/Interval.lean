/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs

/-!
# Absolute values of elements clamped to an interval around zero

In a linearly ordered additive group, `max a (min b x)` clamps `x` to the interval `[a, b]`.
Clamping to an interval containing `0` does not increase the absolute value. The absolute value of
`x` clamped to a symmetric interval `[-r, r]` is the difference of `x` clamped to `[0, r]` and `x`
clamped to `[-r, 0]`.

For further properties of symmetric intervals see `TauCeti.Algebra.Order.Group.MinMax`.

## Main results

* `TauCeti.abs_max_min_le_abs_of_nonpos_of_nonneg`: `|max a (min b x)| ≤ |x|` for `a ≤ 0 ≤ b`.
* `TauCeti.abs_max_neg_min_eq_sub`: `|max (-r) (min r x)| = max 0 (min r x) - max (-r) (min 0 x)`
  for `0 ≤ r`.
-/

public section

namespace TauCeti

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Clamping to an interval `[a, b]` containing `0` does not increase the absolute value. -/
theorem abs_max_min_le_abs_of_nonpos_of_nonneg {a b : α} (ha : a ≤ 0) (hb : 0 ≤ b) (x : α) :
    |max a (min b x)| ≤ |x| := by
  rw [abs_le]
  constructor <;> grind [le_abs_self, neg_abs_le]

/-- The absolute value of `x` clamped to `[-r, r]`, split by sign: it is the difference of `x`
clamped to `[0, r]` and `x` clamped to `[-r, 0]`. -/
theorem abs_max_neg_min_eq_sub {r : α} (hr : 0 ≤ r) (x : α) :
    |max (-r) (min r x)| = max 0 (min r x) - max (-r) (min 0 x) := by
  have hr' := neg_nonpos.2 hr
  rcases le_total 0 x with hx | hx
  · rw [min_eq_left hx, max_eq_right hr', sub_zero, max_eq_right (le_min hr hx),
      max_eq_right (hr'.trans (le_min hr hx)), abs_of_nonneg (le_min hr hx)]
  · rw [min_eq_right hx, min_eq_right (hx.trans hr), max_eq_left hx, zero_sub,
      abs_of_nonpos (max_le hr' hx)]

end TauCeti
