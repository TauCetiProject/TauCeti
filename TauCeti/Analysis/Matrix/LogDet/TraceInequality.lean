/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

/-!
# The log-determinant and the trace of a positive definite matrix

For a real positive definite matrix `A` of size `n`, `log det A ≤ tr A - n`, with equality only
at `A = 1`: this is `log t ≤ t - 1` summed over the eigenvalues. Applied to the congruence of `S`
by the inverse square root of `C` it shows that, for positive definite `S` and `C`, the function
`C ↦ log det C + tr (S * C⁻¹)` has the unique minimizer `C = S`, where its value is
`log det S + n`. This is the matrix inequality behind the maximum likelihood estimator of the
covariance of a Gaussian sample.

## Main results

* `Matrix.PosDef.log_det_le_trace_sub_card`, `Matrix.PosDef.log_det_eq_trace_sub_card_iff`:
  `log det A ≤ tr A - n`, with equality exactly at `A = 1`.
* `Matrix.PosDef.log_det_add_card_le_log_det_add_trace_mul_inv`,
  `Matrix.PosDef.log_det_add_card_eq_log_det_add_trace_mul_inv_iff`:
  `log det S + n ≤ log det C + tr (S * C⁻¹)`, with equality exactly at `C = S`.

## References

* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., Wiley, 2003,
  Lemma 3.2.2, p. 69.

Adapted from B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD).
-/

public section

open scoped MatrixOrder

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For a real positive definite matrix `A` of size `n`, `log det A ≤ tr A - n`. -/
theorem PosDef.log_det_le_trace_sub_card {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det ≤ A.trace - Fintype.card ι :=
  (Real.log_le_iff_le_exp hA.det_pos).2
    (by simpa using hA.posSemidef.re_det_le_exp_re_trace_sub_card)

/-- Equality holds in `log det A ≤ tr A - n` for a real positive definite matrix exactly at the
identity matrix. -/
theorem PosDef.log_det_eq_trace_sub_card_iff {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Real.log A.det = A.trace - Fintype.card ι ↔ A = 1 := by
  refine ⟨fun he ↦ ?_, by rintro rfl; simp⟩
  have hlog : Real.log A.det = ∑ i, Real.log (hA.isHermitian.eigenvalues i) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    exact Real.log_prod fun i _ ↦ (hA.eigenvalues_pos i).ne'
  have htrace : A.trace - Fintype.card ι = ∑ i, (hA.isHermitian.eigenvalues i - 1) := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Finset.sum_sub_distrib]
    simp
  have hle : ∀ i ∈ Finset.univ, Real.log (hA.isHermitian.eigenvalues i) ≤
      hA.isHermitian.eigenvalues i - 1 :=
    fun i _ ↦ Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i)
  rw [hlog, htrace] at he
  have hone : hA.isHermitian.eigenvalues = fun _ ↦ 1 := by
    funext i
    by_contra hne
    exact (Real.log_lt_sub_one_of_pos (hA.eigenvalues_pos i) hne).ne
      ((Finset.sum_eq_sum_iff_of_le hle).1 he i (Finset.mem_univ _))
  rw [hA.isHermitian.spectral_theorem, hone]
  simp

/-- For real positive definite matrices `S` and `C` of size `n`,
`log det S + n ≤ log det C + tr (S * C⁻¹)`: the right-hand side, as a function of `C`, is
minimal at `C = S`. -/
theorem PosDef.log_det_add_card_le_log_det_add_trace_mul_inv {S C : Matrix ι ι ℝ}
    (hS : S.PosDef) (hC : C.PosDef) :
    Real.log S.det + Fintype.card ι ≤ Real.log C.det + (S * C⁻¹).trace := by
  have h := (hC.posDef_inv_sqrt_mul_mul_inv_sqrt hS).log_det_le_trace_sub_card
  rw [hC.posSemidef.trace_inv_sqrt_mul_mul_inv_sqrt,
    hC.posSemidef.det_inv_sqrt_mul_mul_inv_sqrt, Real.log_div hS.det_pos.ne' hC.det_pos.ne'] at h
  linarith

/-- For real positive definite matrices `S` and `C` of size `n`, equality holds in
`log det S + n ≤ log det C + tr (S * C⁻¹)` exactly when `C = S`. -/
theorem PosDef.log_det_add_card_eq_log_det_add_trace_mul_inv_iff {S C : Matrix ι ι ℝ}
    (hS : S.PosDef) (hC : C.PosDef) :
    Real.log S.det + Fintype.card ι = Real.log C.det + (S * C⁻¹).trace ↔ C = S := by
  have h := (hC.posDef_inv_sqrt_mul_mul_inv_sqrt hS).log_det_eq_trace_sub_card_iff
  rw [hC.posSemidef.trace_inv_sqrt_mul_mul_inv_sqrt,
    hC.posSemidef.det_inv_sqrt_mul_mul_inv_sqrt, Real.log_div hS.det_pos.ne' hC.det_pos.ne',
    hC.inv_sqrt_mul_mul_inv_sqrt_eq_one_iff] at h
  rw [← h]
  constructor <;> intro h' <;> linarith

end Matrix
