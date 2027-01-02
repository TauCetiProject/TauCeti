/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Derivative of the square root of a determinant

For a real matrix curve of nonzero determinant, the derivative of the square root of the
determinant is the square root times half the trace of the inverse times the velocity. This
is the volume derivative for a moving Gram matrix.
-/

public section

open scoped Matrix.Norms.Operator

/-- Jacobi's formula for the square root of a nonzero determinant along a matrix curve. -/
theorem HasDerivAt.sqrt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {s : ℝ}
    (hA : HasDerivAt A B s) (hdet : (A s).det ≠ 0) :
    HasDerivAt (fun t ↦ Real.sqrt (A t).det)
      (Real.sqrt (A s).det * (((A s)⁻¹ * B).trace / 2)) s := by
  refine ((hA.matrix_det hdet.isUnit).sqrt hdet).congr_deriv ?_
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · simp [Real.sqrt_eq_zero_of_nonpos hneg.le]
  · have hs := (Real.sqrt_pos.2 hpos).ne'
    field_simp
    rw [Real.sq_sqrt hpos.le, mul_comm]

/-- The derivative of the square root of a nonzero determinant with an exponential weight. -/
theorem HasDerivAt.exp_neg_mul_sqrt_matrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {L : ℝ → ℝ} {d s : ℝ}
    (hA : HasDerivAt A B s) (hdet : (A s).det ≠ 0) (hL : HasDerivAt L d s) :
    HasDerivAt (fun r ↦ Real.exp (-L r) * Real.sqrt (A r).det)
      (Real.exp (-L s) * Real.sqrt (A s).det * (((A s)⁻¹ * B).trace / 2 - d)) s := by
  refine (hL.neg.exp.mul (hA.sqrt_matrix_det hdet)).congr_deriv ?_
  simp only [Pi.neg_apply]
  ring
