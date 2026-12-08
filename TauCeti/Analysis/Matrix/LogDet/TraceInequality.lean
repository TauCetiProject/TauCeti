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

/-- The congruence of `S` by the inverse square root of a positive definite `C` has the trace
of `S * C⁻¹` and the determinant `det S / det C`, and it is the identity exactly when
`C = S`. -/
private theorem PosDef.inv_sqrt_mul_mul_inv_sqrt_aux {C : Matrix ι ι ℝ} (hC : C.PosDef)
    (S : Matrix ι ι ℝ) :
    ((CFC.sqrt C)⁻¹ * S * (CFC.sqrt C)⁻¹).trace = (S * C⁻¹).trace ∧
      ((CFC.sqrt C)⁻¹ * S * (CFC.sqrt C)⁻¹).det = S.det / C.det ∧
      ((CFC.sqrt C)⁻¹ * S * (CFC.sqrt C)⁻¹ = 1 ↔ C = S) := by
  set R := (CFC.sqrt C)⁻¹
  have hRR : R * R = C⁻¹ := hC.posSemidef.inv_sqrt_mul_inv_sqrt
  have hRC : R * C * R = 1 := by
    have h := hC.conjTranspose_inv_sqrt_mul_mul_inv_sqrt
    rwa [(isHermitian_inv_sqrt C).eq] at h
  have hRunit : IsUnit R :=
    isUnit_nonsing_inv_iff.2 ((isUnit_iff_isUnit_det _).2 hC.isUnit_det_sqrt)
  refine ⟨by rw [trace_mul_cycle, hRR, trace_mul_comm], ?_, fun he ↦ ?_, ?_⟩
  · calc (R * S * R).det = (R * R).det * S.det := by simp only [det_mul]; ring
      _ = S.det / C.det := by rw [hRR, det_nonsing_inv, Ring.inverse_eq_inv]; ring
  · exact (hRunit.mul_right_inj.1 (hRunit.mul_left_inj.1 (he.trans hRC.symm))).symm
  · rintro rfl
    exact hRC

/-- For real positive definite matrices `S` and `C` of size `n`,
`log det S + n ≤ log det C + tr (S * C⁻¹)`: the right-hand side, as a function of `C`, is
minimal at `C = S`. -/
theorem PosDef.log_det_add_card_le_log_det_add_trace_mul_inv {S C : Matrix ι ι ℝ}
    (hS : S.PosDef) (hC : C.PosDef) :
    Real.log S.det + Fintype.card ι ≤ Real.log C.det + (S * C⁻¹).trace := by
  obtain ⟨htr, hdet, -⟩ := hC.inv_sqrt_mul_mul_inv_sqrt_aux S
  have h := (hC.posDef_inv_sqrt_mul_mul_inv_sqrt hS).log_det_le_trace_sub_card
  rw [htr, hdet, Real.log_div hS.det_pos.ne' hC.det_pos.ne'] at h
  linarith

/-- For real positive definite matrices `S` and `C` of size `n`, equality holds in
`log det S + n ≤ log det C + tr (S * C⁻¹)` exactly when `C = S`. -/
theorem PosDef.log_det_add_card_eq_log_det_add_trace_mul_inv_iff {S C : Matrix ι ι ℝ}
    (hS : S.PosDef) (hC : C.PosDef) :
    Real.log S.det + Fintype.card ι = Real.log C.det + (S * C⁻¹).trace ↔ C = S := by
  obtain ⟨htr, hdet, hone⟩ := hC.inv_sqrt_mul_mul_inv_sqrt_aux S
  have h := (hC.posDef_inv_sqrt_mul_mul_inv_sqrt hS).log_det_eq_trace_sub_card_iff
  rw [htr, hdet, Real.log_div hS.det_pos.ne' hC.det_pos.ne', hone] at h
  rw [← h]
  constructor <;> intro h' <;> linarith

end Matrix
