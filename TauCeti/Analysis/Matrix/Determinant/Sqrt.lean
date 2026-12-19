/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Square roots of real determinants

The square root of the determinant of a real matrix is homogeneous under nonnegative scaling.
-/

public section

namespace Matrix

/-- Scaling a real square matrix by a nonnegative scalar multiplies the square root of its
determinant by the corresponding power of the square root of the scalar. -/
theorem sqrt_det_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (c • A).det = Real.sqrt c ^ Fintype.card ι * Real.sqrt A.det := by
  have hpow : c ^ Fintype.card ι = (Real.sqrt c ^ Fintype.card ι) ^ 2 := by
    rw [← pow_mul, Nat.mul_comm (Fintype.card ι) 2, pow_mul, Real.sq_sqrt hc]
  rw [Matrix.det_smul, Real.sqrt_mul (pow_nonneg hc _), hpow,
    Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _)]

end Matrix
