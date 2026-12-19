/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Order.Transversal

/-!
# Sifting checks for `M₂₄`: levels `2` to `6`

This file runs, by `decide +kernel`, the sifting checks `TauCeti.Sporadic.M24.siftPairCheck` for
the products of an element of `transversal j` with an element of `transversal i`, for
`2 ≤ i ≤ j ≤ 6`: each such product sifts through the lists of
`TauCeti.Sporadic.M24.transversal` from the lower of the two levels on. Each kernel computation
checks one pair of levels, which keeps its reduction cache small. The checks are spread over four
modules that Lake can build in parallel, and combined into the order of `M₂₄` in
`TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Order`.
-/

public section

namespace TauCeti.Sporadic.M24

/-- The products of elements of `transversal 2` and `transversal 2` sift. -/
theorem siftPairCheck_2_2 : siftPairCheck 2 2 = true := by
  decide +kernel

/-- The products of elements of `transversal 3` and `transversal 2` sift. -/
theorem siftPairCheck_2_3 : siftPairCheck 2 3 = true := by
  decide +kernel

/-- The products of elements of `transversal 4` and `transversal 2` sift. -/
theorem siftPairCheck_2_4 : siftPairCheck 2 4 = true := by
  decide +kernel

/-- The products of elements of `transversal 5` and `transversal 2` sift. -/
theorem siftPairCheck_2_5 : siftPairCheck 2 5 = true := by
  decide +kernel

/-- The products of elements of `transversal 6` and `transversal 2` sift. -/
theorem siftPairCheck_2_6 : siftPairCheck 2 6 = true := by
  decide +kernel

/-- The products of elements of `transversal 3` and `transversal 3` sift. -/
theorem siftPairCheck_3_3 : siftPairCheck 3 3 = true := by
  decide +kernel

/-- The products of elements of `transversal 4` and `transversal 3` sift. -/
theorem siftPairCheck_3_4 : siftPairCheck 3 4 = true := by
  decide +kernel

/-- The products of elements of `transversal 5` and `transversal 3` sift. -/
theorem siftPairCheck_3_5 : siftPairCheck 3 5 = true := by
  decide +kernel

/-- The products of elements of `transversal 6` and `transversal 3` sift. -/
theorem siftPairCheck_3_6 : siftPairCheck 3 6 = true := by
  decide +kernel

/-- The products of elements of `transversal 4` and `transversal 4` sift. -/
theorem siftPairCheck_4_4 : siftPairCheck 4 4 = true := by
  decide +kernel

/-- The products of elements of `transversal 5` and `transversal 4` sift. -/
theorem siftPairCheck_4_5 : siftPairCheck 4 5 = true := by
  decide +kernel

/-- The products of elements of `transversal 6` and `transversal 4` sift. -/
theorem siftPairCheck_4_6 : siftPairCheck 4 6 = true := by
  decide +kernel

/-- The products of elements of `transversal 5` and `transversal 5` sift. -/
theorem siftPairCheck_5_5 : siftPairCheck 5 5 = true := by
  decide +kernel

/-- The products of elements of `transversal 6` and `transversal 5` sift. -/
theorem siftPairCheck_5_6 : siftPairCheck 5 6 = true := by
  decide +kernel

/-- The products of elements of `transversal 6` and `transversal 6` sift. -/
theorem siftPairCheck_6_6 : siftPairCheck 6 6 = true := by
  decide +kernel

end TauCeti.Sporadic.M24
