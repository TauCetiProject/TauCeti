/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Sylvester.Basic
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic

/-!
# The matrix Sylvester map as a Sylvester operator

The Sylvester map `Matrix.sylvesterMap A B : X ↦ A * X - X * B` on `m × n` matrices over a
complete nontrivially normed field is the matrix form of the Sylvester operator
`ContinuousLinearMap.sylvester` on continuous linear maps between the `ℓ^p` spaces on `n` and on
`m`: sending a matrix to the operator it defines intertwines the two.

## Main results

* `Matrix.toContinuousLinearMap_toLpLin_sylvesterMap`: the operator of `sylvesterMap A B X` is
  the Sylvester operator of the operators of `A` and `B`, applied to the operator of `X`.
-/

public section

open scoped ENNReal

namespace Matrix

variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The Sylvester map on matrices is the matrix form of the Sylvester operator: for every
`p ∈ [1, ∞]`, the operator on `ℓ^p` of `A * X - X * B` is `A.sylvester B` applied to the operator
of `X`, where `A`, `B` and `X` also denote the operators of these matrices. -/
theorem toContinuousLinearMap_toLpLin_sylvesterMap (A : Matrix m m 𝕜) (B : Matrix n n 𝕜)
    (X : Matrix m n 𝕜) :
    LinearMap.toContinuousLinearMap (toLpLin p p (sylvesterMap A B X)) =
      (LinearMap.toContinuousLinearMap (toLpLin p p A)).sylvester
        (LinearMap.toContinuousLinearMap (toLpLin p p B))
        (LinearMap.toContinuousLinearMap (toLpLin p p X)) := by
  ext v : 1
  simp [toLpLin_mul_same]

end Matrix
