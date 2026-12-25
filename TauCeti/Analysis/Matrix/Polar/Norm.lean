/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.Matrix.OpUnitBall
public import TauCeti.Analysis.Matrix.Polar.Rectangular
import TauCeti.Analysis.InnerProductSpace.Polar.Norm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The operator norm of the matrix polar factor

The canonical polar factor `Matrix.polarFactor` of a real or complex matrix is a contraction for
the `ℓ²` operator norm, and has norm one unless the matrix is zero. These are the matrix forms of
`LinearMap.opNorm_polarFactor_le_one` and `LinearMap.opNorm_polarFactor_of_ne_zero`.
In particular the polar factor of a real matrix lies in the operator-norm unit ball
`TauCeti.opUnitBall`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {m n 𝕜 : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- The canonical polar factor of a matrix is a contraction for the `ℓ²` operator norm. -/
theorem l2_opNorm_polarFactor_le_one (A : Matrix m n 𝕜) : ‖A.polarFactor‖ ≤ 1 := by
  rw [← opNorm_toEuclideanLin, toEuclideanLin_polarFactor]
  exact (toEuclideanLin A).opNorm_polarFactor_le_one

/-- The polar factor of every real matrix lies in the operator-norm unit ball. -/
theorem polarFactor_mem_opUnitBall (A : Matrix m n ℝ) :
    A.polarFactor ∈ TauCeti.opUnitBall m n := by
  rw [TauCeti.mem_opUnitBall, ← TauCeti.UnitarilyInvariantSeminorm.opNorm_apply,
    opNorm_toEuclideanLin]
  exact A.l2_opNorm_polarFactor_le_one

/-- The canonical polar factor of a nonzero matrix has `ℓ²` operator norm one. -/
theorem l2_opNorm_polarFactor_of_ne_zero {A : Matrix m n 𝕜} (hA : A ≠ 0) :
    ‖A.polarFactor‖ = 1 := by
  rw [← opNorm_toEuclideanLin, toEuclideanLin_polarFactor]
  exact LinearMap.opNorm_polarFactor_of_ne_zero
    ((LinearEquiv.map_ne_zero_iff toEuclideanLin).2 hA)

end Matrix
