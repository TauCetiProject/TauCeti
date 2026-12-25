/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Operator.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# The operator-norm unit ball of real matrices

`TauCeti.opUnitBall m n` is the closed unit ball of the Euclidean operator norm
`‖A‖_op = ‖(toEuclideanLin A).toContinuousLinearMap‖` on real `m × n` matrices, as a set of
matrices. It is stated without a norm instance on matrices, so it can be used together with
the scoped Frobenius norm.

## Main results

* `TauCeti.convex_opUnitBall`: the ball is convex.
* `TauCeti.mem_opUnitBall_of_frobenius_norm_le_one`: it contains the Frobenius unit ball.
* `TauCeti.mem_opUnitBall_of_transpose_mul_self_eq_one`: it contains every matrix with
  orthonormal columns.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius

namespace TauCeti

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The closed unit ball `{A | ‖A‖_op ≤ 1}` of the Euclidean operator norm on real
`m × n` matrices. The operator norm is that of `Matrix.toEuclideanLin A`, the right side of
`Matrix.l2_opNorm_def`. -/
def opUnitBall (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] : Set (Matrix m n ℝ) :=
  {A | ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ 1}

@[simp]
theorem mem_opUnitBall {A : Matrix m n ℝ} :
    A ∈ opUnitBall m n ↔ ‖(Matrix.toEuclideanLin A).toContinuousLinearMap‖ ≤ 1 :=
  Iff.rfl

theorem zero_mem_opUnitBall : (0 : Matrix m n ℝ) ∈ opUnitBall m n := by
  simp

/-- The operator-norm unit ball is convex. -/
theorem convex_opUnitBall : Convex ℝ (opUnitBall m n) := by
  have h := (convex_closedBall (0 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) 1).linear_preimage
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  convert h using 1
  ext A
  simp

/-- A matrix of Frobenius norm at most one lies in the operator-norm unit ball. -/
theorem mem_opUnitBall_of_frobenius_norm_le_one {A : Matrix m n ℝ} (hA : ‖A‖ ≤ 1) :
    A ∈ opUnitBall m n := by
  rw [mem_opUnitBall]
  refine (LinearMap.norm_toContinuousLinearMap_le_frobenius _).trans ?_
  rwa [Matrix.frobenius_toEuclideanLin]

/-- A matrix with orthonormal columns lies in the operator-norm unit ball. -/
theorem mem_opUnitBall_of_transpose_mul_self_eq_one {X : Matrix m n ℝ} (hX : Xᵀ * X = 1) :
    X ∈ opUnitBall m n := by
  have hX' : Xᴴ * X = 1 := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [mem_opUnitBall, ← Matrix.toEuclideanLinearIsometry_toLinearMap hX']
  exact (Matrix.toEuclideanLinearIsometry hX').norm_toContinuousLinearMap_le

end TauCeti
