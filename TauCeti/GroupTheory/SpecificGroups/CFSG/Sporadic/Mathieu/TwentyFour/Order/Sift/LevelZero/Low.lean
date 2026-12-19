/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Order.Transversal

/-!
# Sifting checks for `M₂₄`: level `0` against levels `0` to `2`

This file runs, by `decide +kernel`, the sifting checks `TauCeti.Sporadic.M24.siftPairCheck` for
the products of an element of one of the lists `transversal 0`, `transversal 1`,
`transversal 2` with an element of `transversal 0`: each such product sifts through the lists of
`TauCeti.Sporadic.M24.transversal` from the lower of the two levels on. Each kernel computation
checks one pair of levels, which keeps its reduction cache small. The checks are spread over four
modules that Lake can build in parallel, and combined into the order of `M₂₄` in
`TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Order`.
-/

public section

namespace TauCeti.Sporadic.M24

/-- The products of elements of `transversal 0` and `transversal 0` sift. -/
theorem siftPairCheck_0_0 : siftPairCheck 0 0 = true := by
  decide +kernel

/-- The products of elements of `transversal 1` and `transversal 0` sift. -/
theorem siftPairCheck_0_1 : siftPairCheck 0 1 = true := by
  decide +kernel

/-- The products of elements of `transversal 2` and `transversal 0` sift. -/
theorem siftPairCheck_0_2 : siftPairCheck 0 2 = true := by
  decide +kernel

end TauCeti.Sporadic.M24
