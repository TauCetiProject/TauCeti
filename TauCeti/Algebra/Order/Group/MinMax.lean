/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs

/-!
# Clamping sums and medians in linearly ordered additive groups

In a linearly ordered additive group (not necessarily commutative), clamping two elements with
nonnegative sum to `[-r, r]` leaves a nonnegative sum, and clamping both summands to a symmetric
interval `[-r, r]` (`0 ≤ r`) does not increase the absolute value of their sum.

In a linearly ordered abelian group, the median `max 0 (min a b) + min 0 (max a b)` of `0`, `a`
and `b` is the common initial segment of `a` and `b`, viewed as segments from `0` on the line: it
lies between `0` and each of them, and twice its absolute value is `|a| + |b| - |b - a|`.

## Main results

* `TauCeti.add_max_neg_min_nonneg`: clamping two elements with nonnegative sum to `[-r, r]` leaves
  a nonnegative sum.
* `TauCeti.abs_max_neg_min_add_max_neg_min_le`: clamping both summands to the same symmetric
  interval does not increase the absolute value of their sum.
* `TauCeti.abs_max_zero_min_add_min_zero_max_add_abs_sub`: the median `u` of `0`, `a` and `b`
  satisfies `|u| + |a - u| = |a|`.
* `TauCeti.two_nsmul_abs_max_zero_min_add_min_zero_max`: `2 • |u| = |a| + |b| - |b - a|`.
-/

public section

namespace TauCeti

section AddGroup

variable {α : Type*} [AddGroup α] [LinearOrder α] [AddLeftMono α] [AddRightMono α]

/-- Clamping two elements with nonnegative sum to `[-r, r]` leaves a nonnegative sum. -/
theorem add_max_neg_min_nonneg {r a b : α} (h : 0 ≤ a + b) :
    0 ≤ max (-r) (min a r) + max (-r) (min b r) := by
  rcases le_total r a with ha | ha
  · exact (add_neg_cancel r).ge.trans
      (add_le_add ((le_min ha le_rfl).trans (le_max_right _ _)) (le_max_left _ _))
  rcases le_total r b with hb | hb
  · exact (neg_add_cancel r).ge.trans
      (add_le_add (le_max_left _ _) ((le_min hb le_rfl).trans (le_max_right _ _)))
  exact h.trans (add_le_add ((min_eq_left ha).ge.trans (le_max_right _ _))
    ((min_eq_left hb).ge.trans (le_max_right _ _)))

/-- Clamping both summands to the same symmetric interval does not increase the absolute
value of their sum. -/
theorem abs_max_neg_min_add_max_neg_min_le {r : α} (hr : 0 ≤ r) (a b : α) :
    |max (-r) (min a r) + max (-r) (min b r)| ≤ |a + b| := by
  have hnr : -r ≤ r := (neg_nonpos.2 hr).trans hr
  have hle (x : α) : max (-r) (min x r) ≤ r := max_le hnr (min_le_right x r)
  have hupper (x y : α) : max (-r) (min x r) + max (-r) (min y r) ≤ |x + y| := by
    rcases le_total x (-r) with hx | hx
    · exact (add_le_add (max_le le_rfl ((min_le_left x r).trans hx)) (hle y)).trans
        ((neg_add_cancel r).le.trans (abs_nonneg _))
    rcases le_total y (-r) with hy | hy
    · exact (add_le_add (hle x) (max_le le_rfl ((min_le_left y r).trans hy))).trans
        ((add_neg_cancel r).le.trans (abs_nonneg _))
    exact (add_le_add (max_le hx (min_le_left x r)) (max_le hy (min_le_left y r))).trans
      (le_abs_self _)
  have hneg (x : α) : -max (-r) (min x r) = max (-r) (min (-x) r) := by
    rw [neg_sup, neg_neg, neg_inf, max_min_distrib_left, max_eq_right hnr, min_comm, max_comm (-x)]
  refine abs_le'.2 ⟨hupper a b, ?_⟩
  rw [neg_add_rev, hneg, hneg]
  simpa only [← neg_add_rev, abs_neg] using hupper (-b) (-a)

end AddGroup

section AddCommGroup

variable {α : Type*} [AddCommGroup α] [LinearOrder α] [AddLeftMono α]

/-- The median `u = max 0 (min a b) + min 0 (max a b)` of `0`, `a` and `b` lies between `0` and
`a`: `|u| + |a - u| = |a|`. -/
theorem abs_max_zero_min_add_min_zero_max_add_abs_sub (a b : α) :
    |max 0 (min a b) + min 0 (max a b)| + |a - (max 0 (min a b) + min 0 (max a b))| = |a| := by
  have := IsOrderedAddMonoid.of_addLeftMono (α := α)
  grind [abs_eq_max_neg]

/-- Twice the absolute value of the median `u = max 0 (min a b) + min 0 (max a b)` of `0`, `a`
and `b` is `|a| + |b| - |b - a|`: `u` is the common initial segment of `a` and `b`. -/
theorem two_nsmul_abs_max_zero_min_add_min_zero_max (a b : α) :
    2 • |max 0 (min a b) + min 0 (max a b)| = |a| + |b| - |b - a| := by
  have := IsOrderedAddMonoid.of_addLeftMono (α := α)
  rw [two_nsmul]
  grind [abs_eq_max_neg]

end AddCommGroup

end TauCeti
