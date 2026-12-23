/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Convex.Segment

/-!
# Convex hulls of sets of scalars

The convex hull of the integers in an archimedean linearly ordered field is the whole field:
every scalar `y` lies on the segment between an integer below `y` and an integer above it.

## Main results

* `TauCeti.convexHull_range_intCast`: the convex hull of the integers is the whole field.
-/

public section

open Set

namespace TauCeti

/-- In an archimedean linearly ordered field, for instance `ℝ`, the convex hull of the integers is
the whole field. -/
theorem convexHull_range_intCast {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Archimedean 𝕜] : convexHull 𝕜 (range ((↑) : ℤ → 𝕜)) = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  -- `y` lies on the segment between integers `m < y` and `n > y`
  obtain ⟨m, hm⟩ := exists_int_lt y
  obtain ⟨n, hn⟩ := exists_int_gt y
  refine segment_subset_convexHull (mem_range_self m) (mem_range_self n) ?_
  rw [segment_eq_Icc (hm.trans hn).le]
  exact ⟨hm.le, hn.le⟩

end TauCeti
