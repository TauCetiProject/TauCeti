/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The composition of the operators of two matrices

`Matrix.toEuclideanCLM` is an isomorphism of star algebras, so it turns products of matrices into
products of operators on Euclidean space. The product of two operators is their composition
`S ∘L T`, and `Matrix.toEuclideanCLM_comp_toEuclideanCLM` states multiplicativity for compositions.
-/

public section

namespace Matrix

/-- The composition of the operators of two matrices is the operator of the product matrix. -/
theorem toEuclideanCLM_comp_toEuclideanCLM {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (x y : Matrix n n 𝕜) :
    toEuclideanCLM (𝕜 := 𝕜) x ∘L toEuclideanCLM (𝕜 := 𝕜) y = toEuclideanCLM (𝕜 := 𝕜) (x * y) := by
  rw [map_mul, ContinuousLinearMap.mul_def]

end Matrix
