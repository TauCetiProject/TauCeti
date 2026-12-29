/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import Mathlib.Algebra.Order.Sub.Unbundled.Basic

/-!
# Clamping and medians in ordered additive monoids and groups

In a linearly ordered additive group (not necessarily commutative), clamping to a symmetric
interval is bounded by its height and does not increase absolute value, and truncating from below
at a nonpositive height does not increase absolute value. In a linearly ordered commutative
additive monoid with ordered subtraction and `ExistsAddOfLE` (including ordered abelian groups as
well as `ℕ`, `ℝ≥0`, and `ℝ≥0∞`), clamping `t` to `[0, a + b]` for `0 ≤ a` and `0 ≤ b` is the sum
of clamping `t` to `[0, a]` and clamping the remaining time `t - a` to `[0, b]`. This is how a
constant-speed run along a segment of duration `a + b` splits into its runs along the two pieces
of durations `a` and `b`.

In a linearly ordered abelian group, the median `max 0 (min a b) + min 0 (max a b)` of `0`, `a`
and `b` is the common initial segment of `a` and `b`, viewed as segments from `0` on the line: it
lies between `0` and each of them, and twice its absolute value is `|a| + |b| - |b - a|`.

## Main results

* `TauCeti.monotone_max_sub_zero`: the positive part `x ↦ max (x - t) 0` of `x - t` is monotone.
* `TauCeti.min_le_min_add_min`: truncation at a height `0 ≤ b` is subadditive on nonnegative
  elements, `min w b ≤ min u b + min v b` for `w ≤ u + v`.
* `TauCeti.add_max_sub_zero_eq_max`: `a + max (b - a) 0 = max a b`.
* `TauCeti.max_zero_min_add`: `max 0 (min t (a + b)) = max 0 (min t a) + max 0 (min (t - a) b)`.
* `TauCeti.abs_max_min_le`: the max-min clipping formula is bounded by `|M|` for any height `M`.
* `TauCeti.abs_max_le_abs_of_nonpos`: truncating from below at a nonpositive height does not
  increase absolute value.
* `TauCeti.abs_max_min_le_abs`: clipping at a nonnegative height does not increase absolute value.
* `TauCeti.max_neg_min_eq_self_of_abs_le`: clipping fixes elements in the symmetric interval.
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

/-- The positive part `x ↦ max (x - t) 0` of `x - t` is monotone in `x`. -/
theorem monotone_max_sub_zero {α : Type*} [Add α] [Zero α] [Sub α] [LinearOrder α]
    [OrderedSub α] (t : α) : Monotone fun x : α ↦ max (x - t) 0 :=
  fun _ _ hxy ↦ max_le_max (tsub_le_iff_right.2 (hxy.trans le_tsub_add)) le_rfl

/-- Truncation at a nonnegative height `b` is subadditive on nonnegative elements:
`min w b ≤ min u b + min v b` whenever `w ≤ u + v`. -/
theorem min_le_min_add_min {α : Type*} [AddZeroClass α] [LinearOrder α]
    [AddLeftMono α] [AddRightMono α] {u v w b : α} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hw : w ≤ u + v) : min w b ≤ min u b + min v b := by
  rw [min_add, add_min]
  exact le_min (le_min ((min_le_left _ _).trans hw)
    ((min_le_right _ _).trans (le_add_of_nonneg_left hu)))
    ((min_le_right _ _).trans (le_add_of_nonneg_right (le_min hv hb)))

section OrderedSub

variable {α : Type*} [AddCommMonoid α] [LinearOrder α] [Sub α] [OrderedSub α] [ExistsAddOfLE α]

/-- An element plus the positive part of the excess of another over it is their maximum. -/
theorem add_max_sub_zero_eq_max (a b : α) : a + max (b - a) 0 = max a b := by
  have : AddLeftMono α := ⟨fun _ _ _ h ↦ tsub_le_iff_left.1 (add_tsub_le_left.trans h)⟩
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    rcases le_total 0 (b - a) with h0 | h0
    · rw [max_eq_left h0, add_tsub_cancel_of_le h]
    · have hba : b ≤ a := by simpa using tsub_le_iff_right.1 h0
      rw [max_eq_right h0, add_zero, le_antisymm h hba]
  · have h0 : b - a ≤ 0 := tsub_le_iff_right.2 (by simpa using h)
    rw [max_eq_left h, max_eq_right h0, add_zero]

/-- Clamping `t` to `[0, a + b]` is the sum of clamping `t` to `[0, a]` and clamping the remaining
time `t - a` to `[0, b]`. -/
theorem max_zero_min_add {a b : α} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : α) :
    max 0 (min t (a + b)) = max 0 (min t a) + max 0 (min (t - a) b) := by
  have : AddLeftMono α := ⟨fun _ _ _ h ↦ tsub_le_iff_left.1 (add_tsub_le_left.trans h)⟩
  rcases le_total t a with hta | hat
  · have hta' : t - a ≤ 0 := tsub_le_iff_right.2 (by simpa using hta)
    have htab : t ≤ a + b := hta.trans (le_add_of_nonneg_right hb)
    rw [min_eq_left htab, min_eq_left hta, max_eq_left ((min_le_left _ _).trans hta'), add_zero]
  · rw [min_eq_right hat, max_eq_right ha]
    rcases le_total t (a + b) with htab | hab
    · have htb : t - a ≤ b := tsub_le_iff_left.2 htab
      rw [min_eq_left htab, max_eq_right (ha.trans hat), min_eq_left htb, max_comm,
        add_max_sub_zero_eq_max, max_eq_right hat]
    · rw [min_eq_right hab, max_eq_right (add_nonneg ha hb)]
      rcases le_total b (t - a) with hbt | htb
      · rw [min_eq_right hbt, max_eq_right hb]
      · rw [min_eq_left htb, max_comm, add_max_sub_zero_eq_max, max_eq_right hat]
        exact le_antisymm hab (by rw [← add_tsub_cancel_of_le hat]; exact add_le_add_right htb a)

end OrderedSub

section AddGroup

variable {α : Type*} [AddGroup α] [LinearOrder α] [AddLeftMono α] [AddRightMono α]

/-- The max-min clipping formula is bounded by the absolute value of its height,
including when the height is negative. -/
theorem abs_max_min_le (M x : α) : |max (-M) (min M x)| ≤ |M| :=
  abs_le'.2 ⟨max_le (neg_le_abs M) ((min_le_left M x).trans (le_abs_self M)),
    ((neg_le_neg_iff.2 (le_max_left (-M) _)).trans_eq (neg_neg M)).trans (le_abs_self M)⟩

/-- Truncating from below at a nonpositive height does not increase absolute value. -/
theorem abs_max_le_abs_of_nonpos {a : α} (ha : a ≤ 0) (x : α) : |max x a| ≤ |x| :=
  abs_le'.2 ⟨max_le (le_abs_self x) (ha.trans (abs_nonneg x)),
    (neg_le_neg_iff.2 (le_max_left x a)).trans (neg_le_abs x)⟩

/-- Clipping to a symmetric interval does not increase absolute value. -/
theorem abs_max_min_le_abs {M : α} (hM : 0 ≤ M) (x : α) :
    |max (-M) (min M x)| ≤ |x| := by
  refine abs_le'.2 ⟨max_le ((neg_nonpos.2 hM).trans (abs_nonneg x))
    ((min_le_right M x).trans (le_abs_self x)), (neg_le_neg_iff.2 (le_max_right _ _)).trans ?_⟩
  rcases le_total M x with h | h
  · rw [min_eq_left h]
    exact (neg_nonpos.2 hM).trans (abs_nonneg x)
  · rw [min_eq_right h]
    exact neg_le_abs x

/-- Clipping to a symmetric interval fixes every element whose absolute value is at most
its height. -/
@[simp]
theorem max_neg_min_eq_self_of_abs_le {M x : α} (h : |x| ≤ M) :
    max (-M) (min M x) = x := by
  rw [min_eq_right (abs_le'.1 h).1, max_eq_right (neg_le.1 (abs_le'.1 h).2)]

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
    rcases le_total x (-r) with hx | hx
    · rw [min_eq_left (hx.trans hnr), max_eq_left hx, neg_neg,
        min_eq_right (le_neg.1 hx), max_eq_right hnr]
    rcases le_total x r with hx' | hx'
    · rw [min_eq_left hx', max_eq_right hx, min_eq_left (neg_le.1 hx),
        max_eq_right (neg_le_neg_iff.2 hx')]
    · rw [min_eq_right hx', max_eq_right hnr,
        min_eq_left ((neg_le_neg_iff.2 hx').trans hnr), max_eq_left (neg_le_neg_iff.2 hx')]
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
