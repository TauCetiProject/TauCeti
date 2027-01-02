/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The unitary group `U(1)` is commutative

The unitary group `U(n)` over a commutative star ring is commutative when the index type `n` has at
most one element, because `1 × 1` matrices commute. Mathlib's instance for subgroups of a
commutative group then applies to the subgroups of `U(1)`.

## Main results

* `Matrix.UnitaryGroup.isMulCommutative_of_subsingleton`: `U(1)` is commutative.
-/

public section

namespace Matrix.UnitaryGroup

/-- The unitary group over an index type with at most one element, in particular `U(1)`, is
commutative. -/
instance isMulCommutative_of_subsingleton {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [Subsingleton n]
    [CommRing 𝕜] [StarRing 𝕜] : IsMulCommutative (unitaryGroup n 𝕜) :=
  .of_setLike_mul_comm fun A _ B _ ↦ by
    ext i j
    simp [Matrix.mul_apply, Subsingleton.elim _ i, mul_comm]

end Matrix.UnitaryGroup
