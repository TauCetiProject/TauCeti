/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs

/-!
# Clamping and medians in ordered additive groups

In a linearly ordered additive group, clamping to a symmetric interval is bounded by its
height and does not increase absolute value. Clamping `t` to `[0, a + b]`, for `0 ≤ a` and
`0 ≤ b`, is the sum of clamping `t` to `[0, a]` and clamping the remaining time `t - a` to
`[0, b]`. This is how a constant-speed run along a segment of duration `a + b` splits into its
runs along the two pieces of durations `a` and `b`.

The median `max 0 (min a b) + min 0 (max a b)` of `0`, `a` and `b` is the common initial segment
of `a` and `b`, viewed as segments from `0` on the line: it lies between `0` and each of them, and
twice its absolute value is `|a| + |b| - |b - a|`.

## Main results

* `TauCeti.max_zero_min_add`: `max 0 (min t (a + b)) = max 0 (min t a) + max 0 (min (t - a) b)`.
* `TauCeti.abs_max_min_le`: the max-min clipping formula is bounded by `|M|` for any height `M`.
* `TauCeti.abs_sub_max_min_le`: clipping `x` at a height `M` moves it by at most `max (|x| - M) 0`.
* `TauCeti.abs_max_min_le_abs`: clipping at a nonnegative height does not increase absolute value.
* `TauCeti.abs_max_neg_le_abs`: truncating from below at a nonpositive height does not increase
  absolute value.
* `TauCeti.max_neg_min_eq_self_of_abs_le`: clipping fixes elements in the symmetric interval.
* `TauCeti.add_max_neg_min_nonneg`: clamping two elements with nonnegative sum to `[-r, r]` leaves
  a nonnegative sum.
* `TauCeti.abs_max_zero_min_add_min_zero_max_add_abs_sub`: the median `u` of `0`, `a` and `b`
  satisfies `|u| + |a - u| = |a|`.
* `TauCeti.two_nsmul_abs_max_zero_min_add_min_zero_max`: `2 • |u| = |a| + |b| - |b - a|`.
* `TauCeti.min_le_min_add_min`: truncation at a height `0 ≤ b` is subadditive on nonnegative
  elements, `min w b ≤ min u b + min v b` for `w ≤ u + v`.
* `TauCeti.add_max_sub_zero_eq_max`: `a + max (b - a) 0 = max a b`.
* `TauCeti.monotone_max_sub_zero`: the positive part `x ↦ max (x - t) 0` of `x - t` is monotone.
-/

public section

namespace TauCeti

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [IsOrderedAddMonoid α]

/-- Clamping `t` to `[0, a + b]` is the sum of clamping `t` to `[0, a]` and clamping the remaining
time `t - a` to `[0, b]`. -/
theorem max_zero_min_add {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : α) :
    max 0 (min t (a + b)) = max 0 (min t a) + max 0 (min (t - a) b) := by
  grind

/-- The max-min clipping formula is bounded by the absolute value of its height,
including when the height is negative. -/
theorem abs_max_min_le (M x : α) : |max (-M) (min M x)| ≤ |M| := by
  rw [abs_le]
  constructor <;> grind [le_abs_self, neg_abs_le]

/-- Clipping `x` to a symmetric interval of height `M` moves it by at most the excess
`max (|x| - M) 0` of its absolute value over the height, including when the height is negative. -/
theorem abs_sub_max_min_le (M x : α) : |x - max (-M) (min M x)| ≤ max (|x| - M) 0 := by
  rw [abs_le]
  constructor <;> grind [le_abs_self, neg_abs_le]

/-- Clipping to a symmetric interval does not increase absolute value. -/
theorem abs_max_min_le_abs {M : α} (hM : 0 ≤ M) (x : α) :
    |max (-M) (min M x)| ≤ |x| := by
  rw [abs_le]
  constructor <;> grind [le_abs_self, neg_abs_le]

/-- Truncating from below at a nonpositive height does not increase absolute value. -/
theorem abs_max_neg_le_abs {M : α} (hM : 0 ≤ M) (x : α) : |max x (-M)| ≤ |x| := by
  rw [abs_le]
  constructor <;> grind [le_abs_self, neg_abs_le]

/-- Clipping to a symmetric interval fixes every element whose absolute value is at most
its height. -/
@[simp]
theorem max_neg_min_eq_self_of_abs_le {M x : α} (h : |x| ≤ M) :
    max (-M) (min M x) = x := by
  rw [min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

/-- Clamping two elements with nonnegative sum to `[-r, r]` leaves a nonnegative sum. -/
theorem add_max_neg_min_nonneg {r a b : α} (h : 0 ≤ a + b) :
    0 ≤ max (-r) (min a r) + max (-r) (min b r) := by
  grind

/-- Clamping both summands to the same symmetric interval does not increase the absolute
value of their sum. -/
theorem abs_max_neg_min_add_max_neg_min_le {r : α} (hr : 0 ≤ r) (a b : α) :
    |max (-r) (min a r) + max (-r) (min b r)| ≤ |a + b| := by
  rw [abs_le]
  constructor <;> grind [le_abs_self, neg_abs_le]

/-- The median `u = max 0 (min a b) + min 0 (max a b)` of `0`, `a` and `b` lies between `0` and
`a`: `|u| + |a - u| = |a|`. -/
theorem abs_max_zero_min_add_min_zero_max_add_abs_sub (a b : α) :
    |max 0 (min a b) + min 0 (max a b)| + |a - (max 0 (min a b) + min 0 (max a b))| = |a| := by
  rcases le_total a b with hab | hab <;> rcases le_total 0 a with ha | ha <;>
    rcases le_total 0 b with hb | hb <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hab, ha, hb] <;>
    grind [abs_of_nonneg, abs_of_nonpos]

/-- Twice the absolute value of the median `u = max 0 (min a b) + min 0 (max a b)` of `0`, `a`
and `b` is `|a| + |b| - |b - a|`: `u` is the common initial segment of `a` and `b`. -/
theorem two_nsmul_abs_max_zero_min_add_min_zero_max (a b : α) :
    2 • |max 0 (min a b) + min 0 (max a b)| = |a| + |b| - |b - a| := by
  rw [two_nsmul]
  rcases le_total a b with hab | hab <;> rcases le_total 0 a with ha | ha <;>
    rcases le_total 0 b with hb | hb <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hab, ha, hb] <;>
    grind [abs_of_nonneg, abs_of_nonpos]

/-- Truncation at a nonnegative height `b` is subadditive on nonnegative elements:
`min w b ≤ min u b + min v b` whenever `w ≤ u + v`. -/
theorem min_le_min_add_min {α : Type*} [AddZeroClass α] [LinearOrder α]
    [AddLeftMono α] [AddRightMono α] {u v w b : α} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hw : w ≤ u + v) : min w b ≤ min u b + min v b := by
  rw [min_add, add_min]
  exact le_min (le_min ((min_le_left _ _).trans hw)
    ((min_le_right _ _).trans (le_add_of_nonneg_left hu)))
    ((min_le_right _ _).trans (le_add_of_nonneg_right (le_min hv hb)))

/-- An element plus the positive part of the excess of another over it is their maximum. -/
theorem add_max_sub_zero_eq_max (a b : α) : a + max (b - a) 0 = max a b := by
  grind

/-- The positive part `x ↦ max (x - t) 0` of `x - t` is monotone in `x`. -/
theorem monotone_max_sub_zero (t : α) : Monotone fun x : α ↦ max (x - t) 0 :=
  fun _ _ hxy ↦ max_le_max (sub_le_sub_right hxy t) le_rfl

end TauCeti
