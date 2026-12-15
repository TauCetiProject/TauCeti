/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Claude
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# The Euclidean norm of the image of a vector through the rows of a matrix

The coordinates of the image `A v` of a vector under a rectangular matrix are the scalar products
`Aᵢ ⬝ v` of the rows of `A` with `v`, so the squared Euclidean norm of `A v` is the sum of the
squared norms of these scalar products. This is the form in which bounds on the rows of a matrix,
one row at a time, combine into a bound on `‖A v‖`.

## Main results

* `Matrix.norm_toEuclideanLin_sq`: `‖A v‖ ^ 2 = ∑ i, ‖Aᵢ ⬝ v‖ ^ 2`.
-/

public section

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- The squared Euclidean norm of the image of a vector `v` under a matrix `A` is the sum over
the rows of `A` of the squared norms of their scalar products with `v`. -/
theorem norm_toEuclideanLin_sq (A : Matrix m n 𝕜) (v : EuclideanSpace 𝕜 n) :
    ‖toEuclideanLin A v‖ ^ 2 = ∑ i, ‖A i ⬝ᵥ v‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ofLp_toLpLin, mulVec]

end Matrix
