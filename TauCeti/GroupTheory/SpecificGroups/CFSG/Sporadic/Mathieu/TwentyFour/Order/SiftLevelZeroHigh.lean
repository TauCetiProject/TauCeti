/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Order.Transversal

/-!
# Sifting checks for `M₂₄`: level `0` against levels `3` to `6`

This file runs, by `decide +kernel`, the sifting checks `TauCeti.Sporadic.M24.siftPairCheck` for
the products of an element of one of the lists `transversal 3`, …, `transversal 6`
with an element of `transversal 0`: each such product sifts through the lists of
`TauCeti.Sporadic.M24.transversal` from the lower of the two levels on. Each kernel computation
checks one pair of levels, which keeps its reduction cache small. The checks are spread over four
modules that Lake can build in parallel, and combined into the order of `M₂₄` in
`TauCeti.GroupTheory.SpecificGroups.CFSG.Sporadic.Mathieu.TwentyFour.Order`.
-/

public section

namespace TauCeti.Sporadic.M24

/-- The products of elements of `transversal 3` and `transversal 0` sift. -/
theorem siftPairCheck_0_3 : siftPairCheck 0 3 = true := by
  decide +kernel

/-- The products of elements of `transversal 4` and `transversal 0` sift. -/
theorem siftPairCheck_0_4 : siftPairCheck 0 4 = true := by
  decide +kernel

/-- The products of elements of `transversal 5` and `transversal 0` sift. -/
theorem siftPairCheck_0_5 : siftPairCheck 0 5 = true := by
  decide +kernel

/-- The products of elements of `transversal 6` and `transversal 0` sift. -/
theorem siftPairCheck_0_6 : siftPairCheck 0 6 = true := by
  decide +kernel

end TauCeti.Sporadic.M24
