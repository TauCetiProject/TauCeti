/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Quadratic forms of real matrices on Euclidean space

`Matrix.matrixQuadraticForm A x` is `⟪x, A x⟫`. This file provides its coordinate formula,
continuity, measurability, and positivity properties. These formulas support centering identities
for finite samples and Gaussian likelihood calculations.

## References

* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., Wiley, 2003,
  Lemma 3.2.2, p. 69.

Adapted from B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD).
-/

public section

open InnerProductSpace
open scoped RealInnerProductSpace

namespace Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The quadratic form `x ↦ xᵀ A x` of a real square matrix on Euclidean space. -/
noncomputable def matrixQuadraticForm (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) : ℝ :=
  ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫

/-- The quadratic form of a matrix is the inner product of a vector with its image. -/
theorem matrixQuadraticForm_def (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    matrixQuadraticForm A x = ⟪x, toEuclideanCLM (𝕜 := ℝ) A x⟫ :=
  (rfl)

/-- The quadratic form of a matrix on coordinates. -/
theorem matrixQuadraticForm_eq_dotProduct (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    matrixQuadraticForm A x = x.ofLp ⬝ᵥ A *ᵥ x.ofLp :=
  inner_toEuclideanCLM A x x

/-- The quadratic form of a matrix vanishes at zero. -/
@[simp]
theorem matrixQuadraticForm_zero_right (A : Matrix d d ℝ) : matrixQuadraticForm A 0 = 0 := by
  simp [matrixQuadraticForm_def]

/-- The quadratic form of the identity matrix is the squared norm. -/
@[simp]
theorem matrixQuadraticForm_one (x : EuclideanSpace ℝ d) : matrixQuadraticForm 1 x = ‖x‖ ^ 2 := by
  simp [matrixQuadraticForm_def]

/-- The quadratic form is homogeneous in the matrix. -/
theorem matrixQuadraticForm_smul (c : ℝ) (A : Matrix d d ℝ) (x : EuclideanSpace ℝ d) :
    matrixQuadraticForm (c • A) x = c * matrixQuadraticForm A x := by
  simp [matrixQuadraticForm_def, real_inner_smul_right]

/-- The quadratic form of a matrix is continuous. -/
@[fun_prop]
theorem continuous_matrixQuadraticForm (A : Matrix d d ℝ) :
    Continuous (matrixQuadraticForm A) :=
  continuous_id.inner (toEuclideanCLM (𝕜 := ℝ) A).continuous

/-- The quadratic form of a matrix is measurable. -/
@[fun_prop]
theorem measurable_matrixQuadraticForm (A : Matrix d d ℝ) :
    Measurable (matrixQuadraticForm A) :=
  (continuous_matrixQuadraticForm A).measurable

/-- The quadratic form of a positive semidefinite matrix is nonnegative. -/
theorem PosSemidef.matrixQuadraticForm_nonneg {A : Matrix d d ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ d) : 0 ≤ matrixQuadraticForm A x := by
  rw [matrixQuadraticForm_eq_dotProduct]
  simpa using hA.dotProduct_mulVec_nonneg x.ofLp

/-- The quadratic form of a positive definite matrix is positive away from zero. -/
theorem PosDef.matrixQuadraticForm_pos {A : Matrix d d ℝ} (hA : A.PosDef) {x : EuclideanSpace ℝ d}
    (hx : x ≠ 0) : 0 < matrixQuadraticForm A x := by
  rw [matrixQuadraticForm_eq_dotProduct]
  simpa using hA.dotProduct_mulVec_pos (x := x.ofLp) fun h ↦ hx (WithLp.ofLp_injective 2 h)

/-- The quadratic form of a positive definite matrix vanishes only at zero. -/
theorem PosDef.matrixQuadraticForm_eq_zero_iff {A : Matrix d d ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ d} : matrixQuadraticForm A x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by_contra fun hx ↦ (hA.matrixQuadraticForm_pos hx).ne' h, by rintro rfl; simp⟩

end Matrix
