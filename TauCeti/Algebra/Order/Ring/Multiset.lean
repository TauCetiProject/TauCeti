/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.Ring.Defs

/-!
# Multisets symmetric under a reflection

A multiset `s` in a linearly ordered ring is symmetric under the reflection `x ↦ w - x` in `w / 2`
when `s.map (w - ·) = s`. This holds, for instance, for the Hodge–Tate numbers at a real place of a
system pure of weight `w`. The reflection then maps the elements of `s` below `w / 2` onto those
above it (`Multiset.filter_lt_two_mul_of_map_sub_eq`), so there are as many of each
(`Multiset.countP_lt_two_mul_eq_of_map_sub_eq`), and at most half of the elements of `s` lie below
`w / 2` (`Multiset.two_mul_countP_lt_le_card_of_map_sub_eq`).

This file also splits a product over a multiset into the products over the elements below and
above a value `c` of a function `g`, for a function equal to `1` where `g = c`
(`Multiset.prod_map_eq_filter_lt_mul_filter_lt`, with additive version
`Multiset.sum_map_eq_filter_lt_add_filter_lt`).
-/

public section

namespace Multiset

/-- Over a multiset, a function equal to `1` where `g = c` has product equal to the product of its
products over the elements with `g < c` and with `c < g`. -/
@[to_additive /-- Over a multiset, a function vanishing where `g = c` has sum equal to the sum of
its sums over the elements with `g < c` and with `c < g`. -/]
theorem prod_map_eq_filter_lt_mul_filter_lt {α β M : Type*} [LinearOrder β] [CommMonoid M]
    (g : α → β) (c : β) {f : α → M} (hf : ∀ a, g a = c → f a = 1) (s : Multiset α) :
    (s.map f).prod = ((s.filter (g · < c)).map f).prod * ((s.filter (c < g ·)).map f).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rcases lt_trichotomy (g a) c with ha | ha | ha
    · simp [ha, ha.not_gt, ih, mul_assoc]
    · simp [ha, hf a ha, ih]
    · simp [ha, ha.not_gt, ih, mul_left_comm]

variable {R : Type*} [Ring R] [LinearOrder R] [IsStrictOrderedRing R] {w : R} {s : Multiset R}

/-- In a multiset symmetric under `x ↦ w - x`, the reflection maps the elements below `w / 2` onto
those above it. -/
theorem filter_lt_two_mul_of_map_sub_eq (hs : s.map (w - ·) = s) :
    s.filter (w < 2 * ·) = (s.filter (2 * · < w)).map (w - ·) := by
  conv_lhs => rw [← hs]
  rw [filter_map]
  congr 1
  exact filter_congr fun x _ ↦ by
    rw [Function.comp_apply, mul_sub, two_mul w, lt_sub_iff_add_lt', add_lt_add_iff_right]

/-- A multiset symmetric under `x ↦ w - x` has as many elements below `w / 2` as above it. -/
theorem countP_lt_two_mul_eq_of_map_sub_eq (hs : s.map (w - ·) = s) :
    s.countP (w < 2 * ·) = s.countP (2 * · < w) := by
  rw [countP_eq_card_filter, countP_eq_card_filter, filter_lt_two_mul_of_map_sub_eq hs, card_map]

/-- A multiset symmetric under `x ↦ w - x` has at most half of its elements below `w / 2`. -/
theorem two_mul_countP_lt_le_card_of_map_sub_eq (hs : s.map (w - ·) = s) :
    2 * s.countP (2 * · < w) ≤ card s := by
  have hle : s.countP (w < 2 * ·) ≤ s.countP (fun x ↦ ¬2 * x < w) := by
    simp only [countP_eq_card_filter]
    exact card_le_card (monotone_filter_right s fun _ hx ↦ lt_asymm hx)
  rw [countP_lt_two_mul_eq_of_map_sub_eq hs] at hle
  have := card_eq_countP_add_countP (2 * · < w) s
  omega

end Multiset
