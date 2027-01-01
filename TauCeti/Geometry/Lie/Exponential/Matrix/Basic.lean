/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Exponential.Units.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InverseTranspose
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Matrix exponentials as units

The Banach-algebra exponential `TauCeti.expUnit` on finite square matrices respects inverse
transpose. The first statement uses Mathlib's scoped `L∞` operator norm, and applies to matrices
over any complete normed commutative rational algebra. The second is for real or complex matrices
with the scoped `L²` operator norm. The norm is part of the data of `TauCeti.expUnit`, so neither
statement can be used for the other norm. Also for the `L²` operator norm, the entries of
`s ↦ exp (s X)` have the entries of `X` as derivatives at `0`, and the exponential of a real matrix
has positive determinant.

## Main results

* `Matrix.inverseTranspose_expUnit`: inverse transpose sends `expUnit X` to `expUnit (-Xᵀ)`.
* `Matrix.inverseTranspose_expUnit_l2`: the same for the `L²` operator norm.
* `Matrix.hasDerivAt_expUnit_smul_entry`: the derivatives of the entries of `exp (s X)` at `0`.
* `Matrix.expUnit_mem_GLPos`: `det (exp X) > 0` for a real matrix `X`.
-/

public section

open scoped Matrix

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n]

namespace Matrix

section LInfty

open scoped Matrix.Norms.Operator

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℚ R] [CompleteSpace R]

/-- Inverse transpose carries the exponential of `X` to the exponential of `-Xᵀ`. -/
@[simp]
theorem inverseTranspose_expUnit (X : Matrix n n R) :
    GeneralLinearGroup.inverseTranspose (TauCeti.expUnit X) = TauCeti.expUnit (-Xᵀ) := by
  apply Units.ext
  rw [GeneralLinearGroup.coe_inverseTranspose, ← TauCeti.expUnit_neg, TauCeti.expUnit_coe,
    TauCeti.expUnit_coe]
  -- The entrywise topology in `Matrix.exp_transpose` agrees definitionally with the
  -- operator-norm topology used in `TauCeti.expUnit`.
  have h := (Matrix.exp_transpose (-X)).symm
  rw [Matrix.transpose_neg] at h
  convert h using 1 <;> rfl

end LInfty

section L2

open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal

/-- Inverse transpose carries the exponential of `X` to the exponential of `-Xᵀ`, for the
exponential defined by the `L²` operator norm on real or complex matrices. -/
@[simp]
theorem inverseTranspose_expUnit_l2 {𝕜 : Type*} [RCLike 𝕜] (X : Matrix n n 𝕜) :
    GeneralLinearGroup.inverseTranspose (TauCeti.expUnit X) = TauCeti.expUnit (-Xᵀ) := by
  ext1
  rw [GeneralLinearGroup.coe_inverseTranspose, ← TauCeti.expUnit_neg, TauCeti.expUnit_coe,
    TauCeti.expUnit_coe, ← exp_transpose, transpose_neg]

/-- The entries of the one-parameter subgroup `s ↦ exp (s X)` of invertible real or complex matrices
have the entries of `X` as derivatives at `0`. -/
theorem hasDerivAt_expUnit_smul_entry {𝕜 : Type*} [RCLike 𝕜] (X : Matrix n n 𝕜) (i j : n) :
    HasDerivAt (fun s : ℝ ↦ (TauCeti.expUnit (s • X) : GL n 𝕜) i j) (X i j) 0 := by
  have h := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ 𝕜 i j)).hasFDerivAt
    |>.comp_hasDerivAt (0 : ℝ) (hasDerivAt_exp_smul_const X (0 : ℝ))
  simpa [Function.comp_def, TauCeti.expUnit_coe] using h

/-- The exponential of a real matrix has positive determinant. -/
theorem expUnit_mem_GLPos (X : Matrix n n ℝ) : (TauCeti.expUnit X : GL n ℝ) ∈ GLPos n ℝ := by
  rw [mem_glpos, GeneralLinearGroup.val_det_apply, TauCeti.expUnit_coe, det_exp,
    ← Real.exp_eq_exp_ℝ]
  exact Real.exp_pos _

end L2

end Matrix
