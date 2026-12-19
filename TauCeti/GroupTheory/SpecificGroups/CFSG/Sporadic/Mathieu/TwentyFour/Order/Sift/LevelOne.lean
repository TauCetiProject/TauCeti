/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Order.Transversal

/-!
# Sifting checks for `M₂₄`: level `1`

This file runs, by `decide +kernel`, the sifting checks `TauCeti.Sporadic.M24.siftPairCheck` for
the products of an element of one of the lists `transversal 1`, …, `transversal 6`
with an element of `transversal 1`: each such product sifts through the lists of
`TauCeti.Sporadic.M24.transversal` from the lower of the two levels on. Each kernel computation
checks one pair of levels, which keeps its reduction cache small. The checks are spread over four
modules that Lake can build in parallel, and combined into the order of `M₂₄` in
`TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Order`.
-/

public section

namespace TauCeti.Sporadic.M24

/-- The products of elements of `transversal 1` and `transversal 1` sift. -/
theorem siftPairCheck_1_1 : siftPairCheck 1 1 = true := by
  decide +kernel

/-- The products of elements of `transversal 2` and `transversal 1` sift. -/
theorem siftPairCheck_1_2 : siftPairCheck 1 2 = true := by
  decide +kernel

/-- The products of elements of `transversal 3` and `transversal 1` sift. -/
theorem siftPairCheck_1_3 : siftPairCheck 1 3 = true := by
  decide +kernel

/-- The products of elements of `transversal 4` and `transversal 1` sift. -/
theorem siftPairCheck_1_4 : siftPairCheck 1 4 = true := by
  decide +kernel

/-- The products of elements of `transversal 5` and `transversal 1` sift. -/
theorem siftPairCheck_1_5 : siftPairCheck 1 5 = true := by
  decide +kernel

/-- The products of elements of `transversal 6` and `transversal 1` sift. -/
theorem siftPairCheck_1_6 : siftPairCheck 1 6 = true := by
  decide +kernel

end TauCeti.Sporadic.M24
