/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Pointwise.Interval
public import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Membership in an open unordered interval

In a linear order, a point lies in the open unordered interval `Set.uIoo a b` exactly when it
lies strictly between `a` and `b` in one of the two orders of the endpoints. This is the
open-interval form of Mathlib's `Set.mem_uIcc`. A function that maps the unordered interval
`uIcc a b` into a set still does so after reflecting the argument about the midpoint
(`Set.MapsTo.comp_const_sub_uIcc`). The unordered intervals along a chain `a, b, c, d` of four
points together form the closed interval between the least and the greatest of the four
(`Set.uIcc_union_uIcc_union_uIcc`).
-/

public section

open scoped Interval

namespace Set

variable {α : Type*} [LinearOrder α] {a b x : α}

/-- A point lies in the open unordered interval `uIoo a b` exactly when it lies strictly between
`a` and `b`, in either order. -/
theorem mem_uIoo : x ∈ uIoo a b ↔ a < x ∧ x < b ∨ b < x ∧ x < a := by
  simp [uIoo_eq_union]

/-- The unordered intervals along a chain `a, b, c, d` of four points together form the closed
interval between the least and the greatest of the four. -/
theorem uIcc_union_uIcc_union_uIcc (a b c d : α) :
    [[a, b]] ∪ [[b, c]] ∪ [[c, d]] = Icc (min (min a b) (min c d)) (max (max a b) (max c d)) := by
  simp only [← Icc_min_max]
  rw [Icc_union_Icc' (by simp) (by simp), Icc_union_Icc' (by simp) (by simp)]
  congr 1
  · simp only [min_assoc, min_left_comm b]
    rw [← min_assoc c, min_self, ← min_assoc b, min_self]
  · simp only [max_assoc, max_left_comm b]
    rw [← max_assoc c, max_self, ← max_assoc b, max_self]

/-- Reflecting the argument of a function about the midpoint of `uIcc a b` carries `uIcc b a`
to the set that `uIcc a b` was mapped into. -/
theorem MapsTo.comp_const_sub_uIcc {α β : Type*} [AddCommGroup α] [LinearOrder α]
    [IsOrderedAddMonoid α] {a b : α} {f : α → β} {s : Set β} (h : MapsTo f (uIcc a b) s) :
    MapsTo (fun t ↦ f (a + b - t)) (uIcc b a) s := fun t ht ↦ h (by
  have : t ∈ (fun x ↦ a + b - x) ⁻¹' uIcc a b := by
    simpa only [preimage_const_sub_uIcc, add_sub_cancel_left, add_sub_cancel_right] using ht
  exact this)

end Set
