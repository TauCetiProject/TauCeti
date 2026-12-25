/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TemperedDistribution.PrincipalValue.Basic
public import TauCeti.Analysis.Distribution.TemperedDistribution.Weighted
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Weighted
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The principal value of `1/x` as the derivative of `log |x|`

The logarithm defines a tempered distribution on the line with weight `(1 + x²)⁻¹`.
Its derivative is `TemperedDistribution.principalValueInv`, defined by the integral of
`(φ(x) - φ(-x)) / x` on the positive half-line. Folding the integral against `φ'` onto
that half-line gives a single boundary term `log x (φ(x) - φ(-x))` which vanishes at both ends.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Exercise 2.3.4(d), p. 132.
* V. Serov, *Fourier Series, Fourier Transform and Their Applications to Mathematical Physics*,
  Example 18.12, p. 155.
-/

public section

open Filter MeasureTheory Set Topology
open scoped SchwartzMap

namespace TemperedDistribution

variable (φ : 𝓢(ℝ, ℂ))

private theorem continuousAt_log_smul_sub_comp_neg :
    ContinuousAt (fun x ↦ Real.log x • (φ x - φ (-x))) 0 := by
  let f := fun x : ℝ ↦ φ x - φ (-x)
  have hf : DifferentiableAt ℝ f 0 :=
    φ.differentiableAt.sub (φ.differentiableAt.comp 0 differentiableAt_id.neg)
  have he : (fun x ↦ Real.log x • (φ x - φ (-x))) =
      fun x ↦ (x * Real.log x) • dslope f 0 x := by
    funext x
    rw [mul_comm, mul_smul]
    have h := sub_smul_dslope_of_zero (f := f) (a := 0) (by simp [f]) x
    rw [sub_zero] at h
    rw [h]
  rw [he]
  exact Real.continuous_mul_log.continuousAt.smul (continuousAt_dslope_same.mpr hf)

private theorem tendsto_log_smul_sub_comp_neg :
    Tendsto (fun x ↦ Real.log x • (φ x - φ (-x))) atTop (𝓝 0) := by
  have h := φ.isBigO_cocompact_rpow (-1)
  have hneg := h.comp_tendsto (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  simp only [Function.comp_def, norm_neg] at hneg
  refine ((Asymptotics.isBigO_refl Real.log atTop).smul
    ((h.mono atTop_le_cocompact).sub hneg)).trans_tendsto ?_
  refine Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  simp only [id, smul_eq_mul, Real.rpow_neg_one, Real.norm_of_nonneg hx, div_eq_mul_inv]

/-- The distributional derivative of the locally integrable logarithm is the principal value
of `1/x`. -/
theorem derivCLM_ofIntegrableWeighted_log_abs :
    derivCLM ℂ (ofIntegrableWeighted (fun x : ℝ ↦ (Real.log |x| : ℂ)) 1) =
      principalValueInv := by
  have hlog : Integrable (fun x : ℝ ↦ ((1 + ‖x‖ ^ 2) ^ 1)⁻¹ • (Real.log |x| : ℂ)) := by
    have h := TauCeti.integrable_log_norm_mul_rpow_neg_one_add_norm_sq
      (μ := (volume : Measure ℝ)) (r := 2) (by simp)
    norm_num [Real.norm_eq_abs, Real.rpow_neg_one] at h
    simpa [Real.norm_eq_abs, ← Complex.coe_smul, smul_eq_mul, mul_comm] using h.ofReal (𝕜 := ℂ)
  ext φ
  rw [derivCLM_apply_apply, map_neg, ofIntegrableWeighted_apply hlog, principalValueInv_apply]
  have hi := (SchwartzMap.derivCLM ℂ ℂ φ).integrable_smul_of_integrable_weighted hlog
  rw [integral_eq_setIntegral_Ioi_add_comp_neg hi]
  have hsum := (hi.add hi.comp_neg).integrableOn (s := Ioi 0)
  have he (x : ℝ) :
      SchwartzMap.derivCLM ℂ ℂ φ x • (Real.log |x| : ℂ) +
        SchwartzMap.derivCLM ℂ ℂ φ (-x) • (Real.log |-x| : ℂ) =
      Real.log x • (deriv φ x + deriv φ (-x)) := by
    simp [SchwartzMap.derivCLM_apply, ← Complex.coe_smul, smul_eq_mul, mul_comm]
  simp only [Pi.add_def, he] at hsum ⊢
  have hv (x : ℝ) :
      HasDerivAt (fun t ↦ φ t - φ (-t)) (deriv φ x + deriv φ (-x)) x := by
    have hneg := (φ.hasDerivAt (-x)).scomp x (hasDerivAt_id' x).neg
    simpa only [Pi.sub_def, Function.comp_def, neg_smul, one_smul, sub_neg_eq_add] using
      (φ.hasDerivAt x).sub hneg
  have h := integral_Ioi_mul_deriv_eq_deriv_mul
    (u := fun x ↦ (Real.log x : ℂ)) (u' := fun x ↦ ((x⁻¹ : ℝ) : ℂ))
    (fun _ hx ↦ (Real.hasDerivAt_log hx.ne').ofReal_comp) (fun x _ ↦ hv x)
    (by simpa only [Pi.mul_def, Complex.real_smul] using hsum)
    (by simpa only [Pi.mul_def, Complex.ofReal_inv, div_eq_mul_inv, mul_comm] using
      φ.integrableOn_sub_comp_neg_div)
    (a' := 0) (b' := 0)
    (by simpa [Pi.mul_def, Complex.real_smul] using
      (continuousAt_log_smul_sub_comp_neg φ).continuousWithinAt (s := Ioi 0) |>.tendsto)
    (by simpa only [Pi.mul_def, Complex.real_smul] using tendsto_log_smul_sub_comp_neg φ)
  rw [neg_eq_iff_eq_neg]
  simpa only [sub_zero, zero_sub, Complex.ofReal_inv, Complex.real_smul, div_eq_mul_inv,
    mul_comm] using h

end TemperedDistribution
