/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Set.Monoid

/-!
# Translation of a closed interval in an ordered additive monoid

Translating by `v ≥ 0` carries `Icc a c'` into `Icc a c` when `c' + v ≤ c`
(`Set.mapsTo_add_const_Icc`).
-/

public section

namespace Set

variable {β : Type*} [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]

/-- Translating by `v ≥ 0` carries `Icc a c'` into `Icc a c` when `c' + v ≤ c`. -/
theorem mapsTo_add_const_Icc {a c c' v : β} (hv : 0 ≤ v) (hc : c' + v ≤ c) :
    MapsTo (· + v) (Icc a c') (Icc a c) :=
  fun _ hx ↦ ⟨le_add_of_le_of_nonneg hx.1 hv, (add_le_add_left hx.2 v).trans hc⟩

end Set
