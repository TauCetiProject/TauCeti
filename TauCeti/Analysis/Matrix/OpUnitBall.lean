/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.EuclideanLin
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius.Basic
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The operator-norm unit ball of real matrices

Let `B` be the set of real `m × n` matrices of Euclidean operator norm at most one
(`TauCeti.opUnitBall`). It is convex (`TauCeti.convex_opUnitBall`), it is symmetric
(`TauCeti.neg_mem_opUnitBall`), and it contains every matrix with orthonormal columns
(`TauCeti.mem_opUnitBall_of_transpose_mul_self_eq_one`), so it contains the Stiefel manifold
`{X | Xᵀ X = 1}` together with all segments between its points. It also contains the Frobenius
unit ball (`TauCeti.mem_opUnitBall_of_frobenius_norm_le_one`).

The operator norm of a matrix `A` is `‖(toEuclideanLin A).toContinuousLinearMap‖`, the right side
of Mathlib's `Matrix.l2_opNorm_def`; no operator-norm instance on matrices is opened, so the ball
can be used together with the scoped Frobenius norm. Multiplication on either side
by a matrix in the ball does not increase the Frobenius norm.
-/

public section

open Matrix

namespace TauCeti

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

/-- The unit ball of the Euclidean operator norm, `{A | ‖A‖_op ≤ 1}`, in the real `m × n`
matrices. -/
def opUnitBall (m n : Type*) [Fintype m] [Fintype n] [DecidableEq n] :
    Set (Matrix m n ℝ) :=
  {A | ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ 1}

theorem mem_opUnitBall {A : Matrix m n ℝ} :
    A ∈ opUnitBall m n ↔ ‖(toEuclideanLin A).toContinuousLinearMap‖ ≤ 1 :=
  Iff.rfl

@[simp]
theorem zero_mem_opUnitBall : (0 : Matrix m n ℝ) ∈ opUnitBall m n := by
  simp [mem_opUnitBall]

@[simp]
theorem neg_mem_opUnitBall {A : Matrix m n ℝ} : -A ∈ opUnitBall m n ↔ A ∈ opUnitBall m n := by
  simp only [mem_opUnitBall, map_neg, norm_neg]

/-- The operator-norm unit ball is convex, as the preimage of a closed ball under a linear map. -/
theorem convex_opUnitBall : Convex ℝ (opUnitBall m n) := by
  have h := (convex_closedBall (0 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ m) 1).linear_preimage
    (toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  convert h using 1
  ext A
  simp [mem_opUnitBall]

open scoped Matrix.Norms.Frobenius in
/-- A real matrix of Frobenius norm at most one lies in the operator-norm unit ball. -/
theorem mem_opUnitBall_of_frobenius_norm_le_one {A : Matrix m n ℝ} (hA : ‖A‖ ≤ 1) :
    A ∈ opUnitBall m n := by
  rw [mem_opUnitBall]
  refine (LinearMap.norm_toContinuousLinearMap_le_frobenius _).trans ?_
  rwa [frobenius_toEuclideanLin]

/-- A real matrix with orthonormal columns lies in the operator-norm unit ball. -/
theorem mem_opUnitBall_of_transpose_mul_self_eq_one {X : Matrix m n ℝ} (hX : Xᵀ * X = 1) :
    X ∈ opUnitBall m n := by
  have hX' : Xᴴ * X = 1 := by rwa [conjTranspose_eq_transpose_of_trivial]
  have e : (toEuclideanLin X).toContinuousLinearMap =
      (toEuclideanLinearIsometry hX').toContinuousLinearMap := by
    ext1 v
    rw [LinearMap.coe_toContinuousLinearMap', LinearIsometry.coe_toContinuousLinearMap,
      coe_toEuclideanLinearIsometry]
  rw [mem_opUnitBall, e]
  exact (toEuclideanLinearIsometry hX').norm_toContinuousLinearMap_le

end TauCeti

namespace Matrix

open TauCeti
open scoped Matrix.Norms.Frobenius

variable {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
  [DecidableEq n] {Y : Matrix m n ℝ}

/-- A contraction on the left does not increase the Frobenius norm. -/
theorem frobenius_norm_mul_le_of_mem_opUnitBall (hY : Y ∈ opUnitBall m n)
    (X : Matrix n p ℝ) : ‖Y * X‖ ≤ ‖X‖ := by
  have hy := mem_opUnitBall.mp hY
  have hs : ‖(toEuclideanLin Y).toContinuousLinearMap‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) hy 2
  have h : ((1 : Matrix n n ℝ)ᴴ * 1 - Yᴴ * Y).PosSemidef := by
    simpa using (norm_toContinuousLinearMap_toEuclideanLin_sq_le_iff_posSemidef
      (by norm_num)).mp hs
  simpa using frobenius_norm_mul_le_norm_mul_of_posSemidef_conjTranspose_mul_self_sub X h

/-- A contraction on the right does not increase the Frobenius norm. -/
theorem frobenius_norm_mul_le_of_mem_opUnitBall_right (hY : Y ∈ opUnitBall m n)
    (X : Matrix p m ℝ) : ‖X * Y‖ ≤ ‖X‖ := by
  classical
  have ht : Yᵀ ∈ opUnitBall n m := by
    rw [mem_opUnitBall, norm_toContinuousLinearMap_toEuclideanLin, l2_opNorm_transpose,
      ← norm_toContinuousLinearMap_toEuclideanLin]
    exact mem_opUnitBall.mp hY
  simpa only [← transpose_mul, frobenius_norm_transpose] using
    frobenius_norm_mul_le_of_mem_opUnitBall ht Xᵀ

end Matrix
