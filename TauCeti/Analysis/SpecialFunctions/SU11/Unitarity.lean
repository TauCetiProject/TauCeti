/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SU11.BoostMatrixElement
import Mathlib.Analysis.Complex.Poisson
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Unitarity relations of the matrix elements `𝔓^τ_{mn}(cosh t)`

The functions `𝔓^τ_{n+k,n}(cosh t)`, `k ∈ ℤ`, are the Fourier coefficients of
`θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}` (`TauCeti.SU11.fourierCoeffOn_boostFactor_cpow_mul`), where
`A_t(θ) = cosh(t/2) + sinh(t/2) e^{iθ}`. The modulus of that function is `|A_t(θ)|^{2 Re τ}`, so
Parseval's identity computes the row sums of squares for every degree:
`Σ_k |𝔓^τ_{n+k,n}(cosh t)|² = Re 𝔓^{2 Re τ}_{00}(cosh t)`. On the line `Re τ = -1/2` of the
principal series the right side is `𝔓^{-1}_{00}(cosh t) = 1`, the mean over the circle of the
Poisson kernel `1 / |A_t(θ)|² = 1 / (cosh t + sinh t cos θ)`. This gives the unitarity relation of
the rows of the principal series, and the bound `|𝔓^τ_{n+k,n}(cosh t)| ≤ 1` on `Re τ = -1/2`;
at `n = k = 0` that is the bound `|P_{-1/2+iρ}(cosh t)| ≤ 1` of the conical functions. The weight
`n` is any real number, not only a weight `n ∈ -e/2 + ℤ` of the principal series.

## Main declarations

* `TauCeti.SU11.boostMatrixElement_neg_one_zero_zero`: `𝔓^{-1}_{00}(cosh t) = 1`.
* `TauCeti.SU11.hasSum_norm_sq_boostMatrixElement_row_re_zero_zero`: for every `τ ∈ ℂ`,
  `Σ_k |𝔓^τ_{n+k,n}(cosh t)|² = Re 𝔓^{2 Re τ}_{00}(cosh t)`.
* `TauCeti.SU11.hasSum_norm_sq_boostMatrixElement_row`: `Σ_k |𝔓^τ_{n+k,n}(cosh t)|² = 1` for
  `Re τ = -1/2`.
* `TauCeti.SU11.norm_boostMatrixElement_le_one`: `|𝔓^τ_{n+k,n}(cosh t)| ≤ 1` for `Re τ = -1/2`.

## References

* N. Ja. Vilenkin, A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.5.1 (8).
* W. Miller, *Lie Theory and Special Functions*, Academic Press, 1968, (5.161), (5.168)–(5.170).
-/

public section

noncomputable section

open Complex MeasureTheory Set intervalIntegral
open scoped Real ComplexConjugate

namespace TauCeti.SU11

/-- `𝔓^{-1}_{00}(cosh t) = 1`: the integrand is the Poisson kernel
`1 / |A_t(θ)|² = 1 / (cosh t + sinh t cos θ)` of the unit disc at `-tanh(t/2)`, whose mean over
the circle is `1`. -/
theorem boostMatrixElement_neg_one_zero_zero (t : ℝ) : boostMatrixElement (-1) 0 0 t = 1 := by
  have hw : -(Real.tanh (t / 2) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, norm_real, Real.norm_eq_abs]
    exact Real.abs_tanh_lt_one _
  -- On the unit circle, `1 / (cosh t + sinh t cos θ)` is the Poisson kernel at `-tanh(t/2)`.
  have hP (θ : ℝ) : poissonKernel 0 (-(Real.tanh (t / 2) : ℂ)) (circleMap 0 1 θ) =
      (Real.cosh t + Real.sinh t * Real.cos θ)⁻¹ := by
    have hc : 0 < Real.cosh (t / 2) := Real.cosh_pos _
    have hcosh : Real.cosh t = Real.cosh (t / 2) ^ 2 + Real.sinh (t / 2) ^ 2 := by
      rw [← Real.cosh_two_mul, mul_div_cancel₀ t two_ne_zero]
    have hsinh : Real.sinh t = 2 * Real.sinh (t / 2) * Real.cosh (t / 2) := by
      rw [← Real.sinh_two_mul, mul_div_cancel₀ t two_ne_zero]
    have hnorm : ‖circleMap 0 1 θ - -(Real.tanh (t / 2) : ℂ)‖ ^ 2 =
        (Real.cos θ + Real.tanh (t / 2)) ^ 2 + Real.sin θ ^ 2 := by
      rw [circleMap_zero, ofReal_one, one_mul, sub_neg_eq_add, ← normSq_eq_norm_sq, normSq_apply]
      simp only [add_re, add_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re, ofReal_im,
        add_zero]
      ring
    rw [poissonKernel_def]
    simp only [sub_zero]
    rw [hnorm, norm_circleMap_zero, abs_one, one_pow, norm_neg, norm_real, Real.norm_eq_abs, sq_abs,
      Real.tanh_eq_sinh_div_cosh]
    have ha : 1 - (Real.sinh (t / 2) / Real.cosh (t / 2)) ^ 2 = (Real.cosh (t / 2) ^ 2)⁻¹ := by
      field_simp
      linear_combination Real.cosh_sq_sub_sinh_sq (t / 2)
    have hb : (Real.cos θ + Real.sinh (t / 2) / Real.cosh (t / 2)) ^ 2 + Real.sin θ ^ 2 =
        (Real.cosh t + Real.sinh t * Real.cos θ) * (Real.cosh (t / 2) ^ 2)⁻¹ := by
      rw [hcosh, hsinh]
      field_simp
      linear_combination Real.cosh (t / 2) ^ 2 * Real.sin_sq_add_cos_sq θ
    rw [ha, hb, div_mul_cancel_right₀ (inv_ne_zero (pow_ne_zero 2 hc.ne'))]
  have h := (diffContOnCl_const (c := (1 : ℂ))).circleAverage_poissonKernel_smul hw
  simp only [Real.circleAverage_def, Pi.smul_apply', hP, real_smul, mul_one] at h
  refine Eq.trans ?_ h
  rw [boostMatrixElement_def, ofReal_inv]
  congr 1
  refine integral_congr fun θ _ => ?_
  simp only [ofReal_zero, add_zero, sub_zero, sub_self, zero_mul, exp_zero, mul_one,
    cpow_neg_one, ← mul_inv, boostFactor_mul_boostFactor_neg, ofReal_inv]

/-- `|A_t(-θ)^{τ+n} A_t(θ)^{τ-n}|² = A_t(θ)^{2 Re τ} A_t(-θ)^{2 Re τ}`: the imaginary parts of the
exponents cancel against the reflected angle. -/
private theorem norm_sq_boostFactor_cpow_mul (τ : ℂ) (n t θ : ℝ) :
    ((‖boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)‖ ^ 2 : ℝ) : ℂ) =
      boostFactor t θ ^ ((2 * τ.re : ℝ) : ℂ) * boostFactor t (-θ) ^ ((2 * τ.re : ℝ) : ℂ) := by
  rw [ofReal_pow, ← mul_conj', map_mul, conj_boostFactor_cpow, conj_boostFactor_cpow, neg_neg,
    ← add_conj, show boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n) *
        (boostFactor t θ ^ conj (τ + n) * boostFactor t (-θ) ^ conj (τ - n)) =
      boostFactor t θ ^ (τ - n) * boostFactor t θ ^ conj (τ + n) *
        (boostFactor t (-θ) ^ (τ + n) * boostFactor t (-θ) ^ conj (τ - n)) by ring,
    ← cpow_add _ _ (boostFactor_ne_zero t θ), ← cpow_add _ _ (boostFactor_ne_zero t (-θ))]
  simp only [map_add, map_sub, conj_ofReal]
  congr 2 <;> ring

/-- **Row sums of squares.** For every degree `τ`, real `n` and `t`,
`Σ_{k ∈ ℤ} |𝔓^τ_{n+k,n}(cosh t)|² = Re 𝔓^{2 Re τ}_{00}(cosh t)`. This is Parseval's identity
for `θ ↦ A_t(-θ)^{τ+n} A_t(θ)^{τ-n}`, whose Fourier coefficients are the
`𝔓^τ_{n+k,n}(cosh t)` and whose squared modulus is `A_t(θ)^{2 Re τ} A_t(-θ)^{2 Re τ}`. -/
theorem hasSum_norm_sq_boostMatrixElement_row_re_zero_zero (τ : ℂ) (n t : ℝ) :
    HasSum (fun k : ℤ => ‖boostMatrixElement τ (n + k) n t‖ ^ 2)
      (boostMatrixElement (2 * τ.re : ℝ) 0 0 t).re := by
  have hf : Continuous fun θ => boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n) :=
    ((continuous_boostFactor t).comp continuous_neg |>.cpow continuous_const
      fun θ => boostFactor_mem_slitPlane t (-θ)).mul
      ((continuous_boostFactor t).cpow continuous_const fun θ => boostFactor_mem_slitPlane t θ)
  have hL2 : MemLp (fun θ => boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)) 2
      (volume.restrict (Ioc 0 (2 * π))) :=
    (hf.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top
  have h := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2
  simp only [fourierCoeffOn_boostFactor_cpow_mul] at h
  have hval : (((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..2 * π,
      ‖boostFactor t (-θ) ^ (τ + n) * boostFactor t θ ^ (τ - n)‖ ^ 2 : ℝ) : ℂ) =
        boostMatrixElement (2 * τ.re : ℝ) 0 0 t := by
    rw [ofReal_mul, ofReal_inv, ← intervalIntegral.integral_ofReal, boostMatrixElement_def]
    congr 1
    refine integral_congr fun θ _ => ?_
    simp only [norm_sq_boostFactor_cpow_mul, ofReal_zero, add_zero, sub_zero, sub_self, zero_mul,
      exp_zero, mul_one]
  rwa [sub_zero, smul_eq_mul, ← ofReal_re (_ * _), hval] at h

/-- **Unitarity relation of the rows of the principal series.** For `Re τ = -1/2` and real `n`,
`Σ_{k ∈ ℤ} |𝔓^τ_{n+k,n}(cosh t)|² = 1`. -/
theorem hasSum_norm_sq_boostMatrixElement_row {τ : ℂ} (hτ : τ.re = -1 / 2) (n t : ℝ) :
    HasSum (fun k : ℤ => ‖boostMatrixElement τ (n + k) n t‖ ^ 2) 1 := by
  have h := hasSum_norm_sq_boostMatrixElement_row_re_zero_zero τ n t
  rwa [hτ, show ((2 * (-1 / 2) : ℝ) : ℂ) = -1 by norm_num, boostMatrixElement_neg_one_zero_zero,
    one_re] at h

/-- **Bound on the principal series.** `|𝔓^τ_{n+k,n}(cosh t)| ≤ 1` for `Re τ = -1/2`, real `n`
and `k ∈ ℤ`. At `n = k = 0` this bounds the conical function
`𝔓^{-1/2+iρ}_{00}(cosh t) = P_{-1/2+iρ}(cosh t)` by `1`. -/
theorem norm_boostMatrixElement_le_one {τ : ℂ} (hτ : τ.re = -1 / 2) (n : ℝ) (k : ℤ) (t : ℝ) :
    ‖boostMatrixElement τ (n + k) n t‖ ≤ 1 :=
  (sq_le_one_iff₀ (norm_nonneg _)).mp <|
    le_hasSum (hasSum_norm_sq_boostMatrixElement_row hτ n t) k fun _ _ => by positivity

end TauCeti.SU11
