/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Matrix.LogDet.TraceInequality
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# A determinant–trace bound for the Gaussian likelihood

For positive definite `E` and positive `n`, the covariance factor in a Gaussian likelihood
is maximized at `n⁻¹ • E`. The bound also holds for singular positive semidefinite `C`
and at `n = 0` (`Matrix.PosDef.det_rpow_mul_exp_trace_le`).
-/

public section

namespace Matrix

/-- **Covariance maximization (Marden, Lemma 9.1).** For positive definite `E`, positive
semidefinite `C`, and any `0 ≤ n`, the covariance profile `(det C)^(-n/2) exp (-tr (C⁻¹ E) / 2)`
is at most `(det (n⁻¹ • E))^(-n/2) exp (-n * card d / 2)`. -/
theorem PosDef.det_rpow_mul_exp_trace_le {d : Type*} [Fintype d] [DecidableEq d]
    {E C : Matrix d d ℝ} (hE : E.PosDef) (hC : C.PosSemidef) {n : ℝ} (hn : 0 ≤ n) :
    C.det ^ (-n / 2) * Real.exp (-(C⁻¹ * E).trace / 2) ≤
      (n⁻¹ • E).det ^ (-n / 2) * Real.exp (-(n * Fintype.card d) / 2) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp only [neg_zero, zero_div, Real.rpow_zero, one_mul, zero_mul, Real.exp_zero]
    have htr : 0 ≤ (C⁻¹ * E).trace := by
      simpa using hC.inv.trace_transpose_mul_mul_mul_nonneg hE.posSemidef 1
    exact Real.exp_le_one_iff.2 (by linarith)
  set S := n⁻¹ • E
  have hS : S.PosDef := hE.smul (inv_pos.2 hn)
  by_cases hCdet : C.det = 0
  · rw [hCdet, Real.zero_rpow (by linarith), zero_mul]
    exact mul_nonneg (Real.rpow_nonneg hS.det_pos.le _) (Real.exp_nonneg _)
  have hC' : C.PosDef := hC.posDef_iff_det_ne_zero.2 hCdet
  have h := hS.log_det_add_card_le_log_det_add_trace_mul_inv hC'
  have htr : (S * C⁻¹).trace = n⁻¹ * (C⁻¹ * E).trace := by
    rw [trace_mul_comm, show S = n⁻¹ • E from rfl, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [htr] at h
  have h' := mul_le_mul_of_nonneg_left h hn.le
  rw [mul_add, mul_add, mul_inv_cancel_left₀ hn.ne'] at h'
  rw [Real.rpow_def_of_pos hC'.det_pos, Real.rpow_def_of_pos hS.det_pos,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

end Matrix
