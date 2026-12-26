/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.Exponential.Pade.Residual
public import TauCeti.Analysis.Normed.Algebra.Exponential.ScalingSquaring
import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

/-!
# Backward error for scaling and squaring

For the diagonal Padé approximant `r_m`, let `F` be the absolute Taylor majorant of
`exp(-z) r_m(z) - 1` at `θ = ‖2⁻ˢ A‖`. If `F < 1`, the relative perturbation in
`TauCeti.padeApprox_pow_eq_exp` is at most `-log(1 - F) / θ`. We deduce the spectral
conditions from the majorant alone. The constant coefficient vanishes, so the estimate
also holds when the norm of the identity is greater than one.

## References

* N. J. Higham, *Functions of Matrices: Theory and Computation*, SIAM, 2008,
  Theorem 10.19 and equations (10.30)–(10.31).
-/

public section

open Polynomial NormedSpace
open scoped ENNReal

namespace TauCeti

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- The termwise bound only needs submultiplicativity. At order zero both sides vanish. -/
private theorem norm_residual_term_le (m : ℕ) (x : 𝔸) (i : ℕ) :
    ‖padeResidualCoeff m i • x ^ i‖ ≤ ‖padeResidualCoeff m i‖ * ‖x‖ ^ i := by
  rcases i with _ | i
  · simp [padeResidualCoeff_eq_zero (Nat.zero_le (2 * m))]
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le' x (Nat.succ_pos i)) (norm_nonneg _)

variable [CompleteSpace 𝔸]

/-- Inside the first pole the Padé denominator is invertible. -/
theorem isUnit_aeval_padeDen_of_lt_padeRadius {m : ℕ} {x : 𝔸}
    (h : spectralRadius ℂ x < padeRadius m) : IsUnit (aeval x (padeDen m m)) := by
  rw [← spectrum.zero_notMem_iff ℂ, spectrum.map_polynomial_aeval]
  rintro ⟨z, hz, hz0⟩
  have hr := (Polynomial.mem_roots (padeDen_ne_zero m m)).mpr hz0
  rw [spectralRadius_eq_of_unital, padeRadius_def] at h
  apply (h.trans_le (iInf₂_le z hr)).not_ge
  exact le_iSup₂ (f := fun w (_ : w ∈ spectrum ℂ x) ↦ ‖w‖ₑ) z hz

/-- The Taylor series represents the residual as soon as its scalar majorant converges.
There is no separate assumption on the location of the poles. -/
theorem hasSum_padeResidualCoeff {m : ℕ} {x : 𝔸}
    (h : Summable fun i ↦ ‖padeResidualCoeff m i‖ * ‖x‖ ^ i) :
    HasSum (fun i ↦ padeResidualCoeff m i • x ^ i) (exp (-x) * padeApprox m x - 1) := by
  have hs := h.of_nonneg_of_le (fun i ↦ norm_nonneg _) (norm_residual_term_le m x)
  have hu := isUnit_aeval_padeDen_of_lt_padeRadius
    ((spectralRadius_le_eNorm ℂ x).trans_lt (lt_padeRadius_of_summable (r := ‖x‖₊) h))
  have hc : Commute x (aeval x (padeDen m m)) :=
    Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ _)
      (Commute.refl x)
  rw [hs.of_norm.hasSum_iff, ← hu.mul_right_inj, aeval_padeDen_mul_tsum_padeResidualCoeff hs,
    mul_sub, mul_one, ← mul_assoc, hc.symm.neg_right.exp_right.eq, mul_assoc,
    aeval_padeDen_mul_padeApprox hu]

/-- A finite majorant bounds the residual and puts `x` strictly inside the pole radius. -/
theorem norm_exp_neg_mul_padeApprox_sub_one_le {m : ℕ} {x : 𝔸}
    (h : ∑' i, ‖padeResidualCoeff m i‖ₑ * ‖x‖ₑ ^ i ≠ ∞) :
    ‖exp (-x) * padeApprox m x - 1‖ ≤ (∑' i, ‖padeResidualCoeff m i‖ₑ * ‖x‖ₑ ^ i).toReal ∧
      ‖x‖ₑ < padeRadius m := by
  have hs : Summable fun i ↦ ‖padeResidualCoeff m i‖ * ‖x‖ ^ i := by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm] using
      ENNReal.summable_toReal h
  refine ⟨?_, lt_padeRadius_of_summable (r := ‖x‖₊) hs⟩
  rw [ENNReal.tsum_toReal_eq (fun i ↦ by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm]
  exact (hasSum_padeResidualCoeff hs).norm_le_of_bounded hs.hasSum (norm_residual_term_le m x)

private theorem norm_log_le_of_norm_sub_one_le {y : 𝔸} {F : ℝ≥0∞}
    (hy : ‖y - 1‖ ≤ F.toReal) (hF : F < 1) :
    spectralRadius ℂ (y - 1) < 1 ∧ ‖log y‖ ≤ -Real.log (1 - F.toReal) := by
  let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℂ _
  have hF' : F.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (hF.trans ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr hF
  have hy' := hy.trans_lt hF'
  refine ⟨(spectralRadius_le_eNorm ℂ _).trans_lt ?_,
    (norm_log_le_neg_log_one_sub hy').trans (neg_le_neg (Real.log_le_log
      (sub_pos.mpr hF') (sub_le_sub_left hy 1)))⟩
  rwa [← ofReal_norm, ENNReal.ofReal_lt_one]

/-- **Backward error of scaling and squaring.** For `x = 2⁻ˢ A`, a majorant `F < 1` gives
both spectral inequalities and bounds the relative size of the commuting perturbation
`2ˢ log (exp(-x) r_m(x))`. The relative error and the bound are both zero when `A = 0`. -/
theorem norm_padeBackwardError_le (m s : ℕ) {A : 𝔸}
    (hF : ∑' i, ‖padeResidualCoeff m i‖ₑ * ‖((2 : ℂ) ^ s)⁻¹ • A‖ₑ ^ i < 1) :
    spectralRadius ℂ (exp (-(((2 : ℂ) ^ s)⁻¹ • A)) *
        padeApprox m (((2 : ℂ) ^ s)⁻¹ • A) - 1) < 1 ∧
      spectralRadius ℂ (((2 : ℂ) ^ s)⁻¹ • A) < padeRadius m ∧
      ‖(2 : ℂ) ^ s • log (exp (-(((2 : ℂ) ^ s)⁻¹ • A)) *
          padeApprox m (((2 : ℂ) ^ s)⁻¹ • A))‖ / ‖A‖ ≤
        -Real.log (1 - (∑' i, ‖padeResidualCoeff m i‖ₑ *
          ‖((2 : ℂ) ^ s)⁻¹ • A‖ₑ ^ i).toReal) / ‖((2 : ℂ) ^ s)⁻¹ • A‖ := by
  obtain ⟨he, hr⟩ := norm_exp_neg_mul_padeApprox_sub_one_le
    (hF.trans ENNReal.one_lt_top).ne
  obtain ⟨hg, hl⟩ := norm_log_le_of_norm_sub_one_le he hF
  refine ⟨hg, (spectralRadius_le_eNorm ℂ _).trans_lt hr, ?_⟩
  refine le_trans ?_ (div_le_div_of_nonneg_right hl (norm_nonneg _))
  rw [norm_smul, norm_smul, norm_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  exact le_of_eq (by ring)

end TauCeti
