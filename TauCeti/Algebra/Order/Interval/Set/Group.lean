/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# Reflections and absolute values of intervals in an ordered additive group

The reflection `x ↦ a + b - x` maps the closed interval `Icc a b` to itself
(`Set.add_sub_mem_Icc`); in particular `x ↦ b - x` maps `Icc 0 b` to itself
(`Set.mapsTo_const_sub_Icc_zero`).

In a linearly ordered group the set `{x | a < |x|}` is the union of the two rays `(-∞, -a)` and
`(a, ∞)` (`Set.setOf_lt_abs`).
-/

public section

namespace Set

variable {α : Type*} [AddCommGroup α] [PartialOrder α] [IsOrderedAddMonoid α] {a b x : α}

/-- The reflection `x ↦ a + b - x` maps `Icc a b` to itself. -/
theorem add_sub_mem_Icc (hx : x ∈ Icc a b) : a + b - x ∈ Icc a b := by
  rwa [sub_mem_Icc_iff_right, add_sub_cancel_right, add_sub_cancel_left]

/-- The reflection `x ↦ b - x` maps `Icc 0 b` to itself. -/
theorem mapsTo_const_sub_Icc_zero (b : α) : MapsTo (b - ·) (Icc 0 b) (Icc 0 b) :=
  fun _ hx ↦ sub_mem_Icc_zero_iff_right.mpr hx

/-- The set of `x` with `a < |x|` is the union of the rays `(-∞, -a)` and `(a, ∞)`. -/
theorem setOf_lt_abs {α : Type*} [AddGroup α] [LinearOrder α] [AddLeftMono α] [AddRightMono α]
    (a : α) : {x : α | a < |x|} = Iio (-a) ∪ Ioi a := by
  ext x
  simp only [mem_ofPred_eq, mem_union, mem_Iio, mem_Ioi, lt_abs, lt_neg, or_comm]

/-- A point lies outside the symmetric closed interval iff its absolute value exceeds the radius. -/
theorem mem_compl_Icc_neg_self_iff {α : Type*} [AddGroup α] [LinearOrder α]
    [AddLeftMono α] [AddRightMono α] {a x : α} : x ∈ (Icc (-a) a)ᶜ ↔ a < |x| := by
  simp only [mem_compl_iff, mem_Icc, not_and_or, not_le, lt_abs, lt_neg, or_comm]

end Set
