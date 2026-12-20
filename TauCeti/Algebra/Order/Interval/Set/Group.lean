/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Set.Group

/-!
# Reflection and translation of a closed interval in an ordered additive group

The reflection `x ↦ a + b - x` maps the closed interval `Icc a b` to itself
(`Set.add_sub_mem_Icc`); in particular `x ↦ b - x` maps `Icc 0 b` to itself
(`Set.mapsTo_const_sub_Icc_zero`). Translating by `v ≥ 0` carries `Icc a c'` into `Icc a c` when
`c' + v ≤ c` (`Set.mapsTo_add_const_Icc`).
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

/-- Translating by `v ≥ 0` carries `Icc a c'` into `Icc a c` when `c' + v ≤ c`. -/
theorem mapsTo_add_const_Icc {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {a c c' v : β} (hv : 0 ≤ v) (hc : c' + v ≤ c) :
    MapsTo (· + v) (Icc a c') (Icc a c) :=
  fun _ hx ↦ ⟨le_add_of_le_of_nonneg hx.1 hv, (add_le_add_left hx.2 v).trans hc⟩

end Set
