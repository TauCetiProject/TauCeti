/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Order.Interval.Set.Disjoint

/-!
# Disjoint centered intervals

Two half-open intervals are disjoint if their centers are separated by at least the sum of
their half-widths.
-/

public section

namespace Set

/-- Half-open intervals centered at `x` and `y` are disjoint if the sum of their half-widths
is at most `|x - y|`. -/
theorem Ioc_disjoint_Ioc_of_add_le_abs_sub {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {x y r s : G} (h : r + s ≤ |x - y|) :
    Disjoint (Ioc (x - r) (x + r)) (Ioc (y - s) (y + s)) := by
  rcases le_abs.mp h with hxy | hyx
  · refine (Ioc_disjoint_Ioc_of_le (le_sub_iff_add_le.mpr ?_)).symm
    simpa only [add_assoc, add_comm, add_left_comm] using le_sub_iff_add_le.mp hxy
  · rw [neg_sub] at hyx
    refine Ioc_disjoint_Ioc_of_le (le_sub_iff_add_le.mpr ?_)
    simpa only [add_assoc, add_comm, add_left_comm] using le_sub_iff_add_le.mp hyx

end Set
