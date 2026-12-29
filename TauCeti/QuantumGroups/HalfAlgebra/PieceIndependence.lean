/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.HalfAlgebra.Grading

/-!
# Independence of the graded pieces of the half algebra

The multidegree components of Lusztig's half algebra, for a symmetric bicharacter with values in a
commutative ring, are the pieces of a grading, so they form an independent family of submodules.

## Main results

* `TauCeti.iSupIndep_halfGradedPiece`: the components are independent.
-/

public section

namespace TauCeti

/-- The multidegree components of the half algebra of a symmetric `χ` over a commutative ring form
an independent family. -/
theorem iSupIndep_halfGradedPiece {I R : Type*} [CommRing R] [DecidableEq I] (χ : I → I → R)
    (hχ : ∀ i j, χ i j = χ j i) : iSupIndep (halfGradedPiece χ hχ) :=
  (DirectSum.Decomposition.isInternal (halfGradedPiece χ hχ)).submodule_iSupIndep

end TauCeti
