/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Analysis.Matrix.Sqrt

/-!
# The log-determinant and the trace of a positive definite matrix

For a real or complex positive definite matrix `A` of size `n`, `log det A ≤ tr A - n`, with
equality only at `A = 1`: this is `log t ≤ t - 1` summed over the eigenvalues. The determinant and
the trace of such a matrix are real, and the statements take their real parts. Applied to the
congruence of `S` by the inverse square root of `C`, the inequality shows that, for positive
definite `S` and `C`, the function `C ↦ log det C + tr (S * C⁻¹)` has the unique minimizer `C = S`,
where its value is `log det S + n`. For real matrices, this is the matrix inequality behind the
maximum likelihood estimator of the covariance of a Gaussian sample.

## Main results

* `Matrix.PosDef.log_re_det_le_re_trace_sub_card`,
  `Matrix.PosDef.log_re_det_eq_re_trace_sub_card_iff`:
  `log det A ≤ tr A - n`, with equality exactly at `A = 1`.
* `Matrix.PosDef.log_re_det_inv_sqrt_mul_mul_inv_sqrt`: the congruence of `S` by the inverse square
  root of `C` has log-determinant `log det S - log det C`, for every `S` with `re (det S) ≠ 0`.
* `Matrix.PosDef.log_re_det_add_card_le_log_re_det_add_re_trace_mul_inv`,
  `Matrix.PosDef.log_re_det_add_card_eq_log_re_det_add_re_trace_mul_inv_iff`:
  `log det S + n ≤ log det C + tr (S * C⁻¹)`, with equality exactly at `C = S`.

## References

* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., Wiley, 2003,
  Lemma 3.2.2, p. 69.

Adapted from B. Braams, `lean-CKSD` (https://github.com/bjbraams/lean-CKSD).
The first inequality for matrices over `RCLike` is as in LML
(https://github.com/anhhuyalex/LML at commit 93778672ff3007b90105bd134be23350752feb30, Apache 2.0),
file `LeanMachineLearning/ForMathlib/LinearAlgebra/Matrix/LogDet.lean`
(`Matrix.PosDef.log_det_le_re_trace_sub_card`).
-/

public section

open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

/-- For a real or complex positive definite matrix `A` of size `n`, `log det A ≤ tr A - n`. The
determinant and the trace are real numbers, written as real parts. -/
theorem PosDef.log_re_det_le_re_trace_sub_card {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    Real.log (RCLike.re A.det) ≤ RCLike.re A.trace - Fintype.card ι :=
  (Real.log_le_iff_le_exp (RCLike.pos_iff.1 hA.det_pos).1).2
    hA.posSemidef.re_det_le_exp_re_trace_sub_card

/-- Equality holds in `log det A ≤ tr A - n` for a real or complex positive definite matrix
exactly at the identity matrix. -/
theorem PosDef.log_re_det_eq_re_trace_sub_card_iff {A : Matrix ι ι 𝕜} (hA : A.PosDef) :
    Real.log (RCLike.re A.det) = RCLike.re A.trace - Fintype.card ι ↔ A = 1 := by
  refine ⟨fun he ↦ ?_, by rintro rfl; simp⟩
  have hlog : Real.log (RCLike.re A.det) = ∑ i, Real.log (hA.isHermitian.eigenvalues i) := by
    rw [hA.isHermitian.re_det_eq_prod_eigenvalues]
    exact Real.log_prod fun i _ ↦ (hA.eigenvalues_pos i).ne'
  have htrace : RCLike.re A.trace - Fintype.card ι =
      ∑ i, (hA.isHermitian.eigenvalues i - 1) := by
    rw [hA.isHermitian.re_trace_eq_sum_eigenvalues, Finset.sum_sub_distrib]
    simp
  have hle : ∀ i ∈ Finset.univ, Real.log (hA.isHermitian.eigenvalues i) ≤
      hA.isHermitian.eigenvalues i - 1 :=
    fun i _ ↦ Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i)
  rw [hlog, htrace] at he
  have hone (i : ι) : hA.isHermitian.eigenvalues i = 1 := by
    by_contra hne
    exact (Real.log_lt_sub_one_of_pos (hA.eigenvalues_pos i) hne).ne
      ((Finset.sum_eq_sum_iff_of_le hle).1 he i (Finset.mem_univ _))
  simpa using hA.isHermitian.eq_smul_one_of_eigenvalues_eq hone

/-- For a real or complex positive definite matrix `C` and a matrix `S` whose determinant has a
nonzero real part, the log-determinant of the congruence of `S` by the inverse square root of `C`
is `log det S - log det C`. -/
theorem PosDef.log_re_det_inv_sqrt_mul_mul_inv_sqrt {S C : Matrix ι ι 𝕜} (hC : C.PosDef)
    (hS : RCLike.re S.det ≠ 0) :
    Real.log (RCLike.re ((CFC.sqrt C)⁻¹ * S * (CFC.sqrt C)⁻¹).det) =
      Real.log (RCLike.re S.det) - Real.log (RCLike.re C.det) := by
  rw [hC.posSemidef.det_inv_sqrt_mul_mul_inv_sqrt, ← hC.isHermitian.ofReal_re_det,
    RCLike.div_re_ofReal, RCLike.ofReal_re]
  exact Real.log_div hS (RCLike.pos_iff.1 hC.det_pos).1.ne'

/-- For real or complex positive definite matrices `S` and `C` of size `n`,
`log det S + n ≤ log det C + tr (S * C⁻¹)`: the right-hand side, as a function of `C`, is
minimal at `C = S`. -/
theorem PosDef.log_re_det_add_card_le_log_re_det_add_re_trace_mul_inv {S C : Matrix ι ι 𝕜}
    (hS : S.PosDef) (hC : C.PosDef) :
    Real.log (RCLike.re S.det) + Fintype.card ι ≤
      Real.log (RCLike.re C.det) + RCLike.re (S * C⁻¹).trace := by
  have h := (hC.posDef_inv_sqrt_mul_mul_inv_sqrt hS).log_re_det_le_re_trace_sub_card
  rw [hC.posSemidef.trace_inv_sqrt_mul_mul_inv_sqrt,
    hC.log_re_det_inv_sqrt_mul_mul_inv_sqrt (RCLike.pos_iff.1 hS.det_pos).1.ne'] at h
  linarith

/-- For real or complex positive definite matrices `S` and `C` of size `n`, equality holds in
`log det S + n ≤ log det C + tr (S * C⁻¹)` exactly when `C = S`. -/
theorem PosDef.log_re_det_add_card_eq_log_re_det_add_re_trace_mul_inv_iff {S C : Matrix ι ι 𝕜}
    (hS : S.PosDef) (hC : C.PosDef) :
    Real.log (RCLike.re S.det) + Fintype.card ι =
      Real.log (RCLike.re C.det) + RCLike.re (S * C⁻¹).trace ↔ C = S := by
  have h := (hC.posDef_inv_sqrt_mul_mul_inv_sqrt hS).log_re_det_eq_re_trace_sub_card_iff
  rw [hC.posSemidef.trace_inv_sqrt_mul_mul_inv_sqrt,
    hC.log_re_det_inv_sqrt_mul_mul_inv_sqrt (RCLike.pos_iff.1 hS.det_pos).1.ne',
    hC.inv_sqrt_mul_mul_inv_sqrt_eq_one_iff] at h
  rw [← h]
  constructor <;> intro h' <;> linarith

end Matrix
