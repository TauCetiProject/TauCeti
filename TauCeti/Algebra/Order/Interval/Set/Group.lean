/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# Reflection of a closed interval in an ordered additive group

The reflection `x ↦ a + b - x` maps the closed interval `Icc a b` to itself
(`Set.add_sub_mem_Icc`); in particular `x ↦ b - x` maps `Icc 0 b` to itself
(`Set.mapsTo_const_sub_Icc_zero`).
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

end Set
