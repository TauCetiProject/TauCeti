/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Fourier.CosineSine
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Cosine and sine transform pairs: the Cauchy kernel and Gaussians

For a complex parameter `a` with `0 < re a`, this file computes the cosine transform of the
Cauchy kernel,

`fourierCos (x ↦ (x ^ 2 + a ^ 2)⁻¹) ξ = (π / a) e^{-2πa|ξ|}`,

and the improper sine integral of `x / (x ^ 2 + a ^ 2)`, which is not integrable on `(0, ∞)`:
for `ξ > 0`,

`2 ∫₀^R sin (2πxξ) x / (x ^ 2 + a ^ 2) dx → π e^{-2πaξ}` as `R → ∞`.

Both come from the transforms of `e^{-2πax}` (`TauCeti.fourierCos_exp_neg`,
`TauCeti.fourierSin_exp_neg`) by Fourier inversion with the variables exchanged: Mathlib's
inversion theorem for the even extension `e^{-2πa|x|}`, whose transform is integrable, and the
Dini inversion theorem `MeasureTheory.Integrable.tendsto_intervalIntegral_fourierInv_fourier` for
the odd extension, which is smooth near every `ξ > 0`.

For `0 < re b` it also computes the transforms of the Gaussian `e^{-πbx²}` and of `x e^{-πbx²}`
from Mathlib's Gaussian Fourier transform `fourier_gaussian_pi` and its derivative in the
frequency. At `b = 1` they are self-dual: `fourierCos (e^{-πx²}) ξ = e^{-πξ²}` and
`fourierSin (x e^{-πx²}) ξ = ξ e^{-πξ²}`.

## Main results

* `TauCeti.fourierCos_inv_sq_add_sq`: the cosine transform of the Cauchy kernel.
* `TauCeti.tendsto_fourierSin_div_sq_add_sq`: the improper sine integral of `x / (x ^ 2 + a ^ 2)`.
* `TauCeti.fourierCos_gaussian_pi`, `TauCeti.fourierSin_mul_gaussian_pi`: the Gaussian pairs.

## References

* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, Example 2.13.1,
  pp. 98-99, rescaled to the normalization of `TauCeti.fourierCos`.

The statements follow B. Braams, `lean-SFIT` (<https://github.com/bjbraams/lean-SFIT>), file
`SFIT/Fourier/CosineSine.lean`; the proofs there go through a bounded-variation inversion theorem,
and the proofs here are different.
-/

public section

open MeasureTheory Set Filter Topology Complex
open scoped Real FourierTransform

namespace TauCeti

variable {a : ℂ}

/-- `x ↦ e^{-2πax}` is integrable on `(0, ∞)` for `0 < re a`. -/
private theorem integrableOn_exp_neg_two_pi_mul (ha : 0 < a.re) :
    IntegrableOn (fun x : ℝ ↦ exp (-(2 * π * a * x))) (Ioi 0) := by
  have hre : (-(2 * π * a)).re < 0 := by
    have : 0 < 2 * π * a.re := by positivity
    simpa using this
  simpa only [neg_mul] using integrableOn_exp_mul_complex_Ioi hre 0

/-- **The cosine transform of the Cauchy kernel**: for `0 < re a` and every real `ξ`,
`fourierCos (x ↦ (x ^ 2 + a ^ 2)⁻¹) ξ = (π / a) e^{-2πa|ξ|}`. -/
theorem fourierCos_inv_sq_add_sq (ha : 0 < a.re) (ξ : ℝ) :
    fourierCos (fun x : ℝ ↦ ((x : ℂ) ^ 2 + a ^ 2)⁻¹) ξ = π / a * exp (-(2 * π * a * |ξ|)) := by
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hf := integrableOn_exp_neg_two_pi_mul ha
  -- The even extension `F` of `e^{-2πax}` has the integrable transform `G`.
  set F : ℝ → ℂ := fun x ↦ exp (-(2 * π * a * (|x| : ℝ)))
  set G : ℝ → ℂ := fun t ↦ a / (π * (a ^ 2 + t ^ 2))
  have h𝓕 : 𝓕 F = G := funext fun t ↦ by
    rw [← fourierCos_eq_fourier hf, fourierCos_exp_neg ha]
  have hG : Integrable G :=
    ((integrable_inv_ofReal_sq_add_sq ha.ne').const_mul (a / π)).congr
      (.of_forall fun t ↦ by
        simp only [G]
        rw [mul_comm, ← div_eq_inv_mul, div_div, add_comm])
  have hinv : 𝓕⁻ G = F := h𝓕 ▸ (by fun_prop : Continuous F).fourierInv_fourier_eq
    (MeasureTheory.integrable_comp_abs hf) (h𝓕 ▸ hG)
  have heven : G.Even := fun t ↦ by simp only [G, ofReal_neg, neg_sq]
  have hfun : (fun x : ℝ ↦ ((x : ℂ) ^ 2 + a ^ 2)⁻¹) = fun x ↦ π / a * G x := by
    ext x
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    simp only [G]
    field_simp
    ring
  rw [hfun, fourierCos_const_mul, heven.fourierCos_eq_fourier hG, ← neg_neg ξ,
    ← Real.fourierInv_eq_fourier_neg, hinv]
  simp only [F, abs_neg, neg_neg]

/-- **The improper sine integral of `x / (x ^ 2 + a ^ 2)`**: for `0 < re a` and `ξ > 0`,
`2 ∫₀^R sin (2πxξ) x / (x ^ 2 + a ^ 2) dx → π e^{-2πaξ}` as `R → ∞`. The integrand is not
integrable on `(0, ∞)`, so this limit, not `TauCeti.fourierSin`, is the sine transform of
`x / (x ^ 2 + a ^ 2)`. -/
theorem tendsto_fourierSin_div_sq_add_sq (ha : 0 < a.re) {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun R : ℝ ↦ 2 * ∫ x in (0 : ℝ)..R,
        (Real.sin (2 * π * x * ξ) : ℂ) * ((x : ℂ) / ((x : ℂ) ^ 2 + a ^ 2)))
      atTop (𝓝 (π * exp (-(2 * π * a * ξ)))) := by
  have hf := integrableOn_exp_neg_two_pi_mul ha
  -- The odd extension `H` of `e^{-2πax}` and its transform `-i t / (π (a ^ 2 + t ^ 2))`.
  set H : ℝ → ℂ := fun x ↦ (Real.sign x : ℂ) * exp (-(2 * π * a * (|x| : ℝ)))
  have hH : Integrable H := by
    simpa only [real_smul] using hf.integrable_sign_smul_comp_abs
  have h𝓕 : 𝓕 H = fun t : ℝ ↦ -I * (t / (π * (a ^ 2 + t ^ 2))) := funext fun t ↦ by
    rw [← fourierSin_exp_neg ha, fourierSin_eq_fourier hf, ← mul_assoc, neg_mul, I_mul_I,
      neg_neg, one_mul]
  -- Near `ξ`, `H (ξ - u)` is the smooth function `e u = e^{-2πa(ξ - u)}`, so the Dini condition
  -- holds: the difference quotient is the continuous slope of `e` at `0`.
  set e : ℝ → ℂ := fun u ↦ exp (-(2 * π * a * ((ξ - u : ℝ) : ℂ)))
  have hq : IntervalIntegrable (fun u : ℝ ↦ (u : ℂ)⁻¹ • (H (ξ - u) - H ξ)) volume
      (-(ξ / 2)) (ξ / 2) := by
    have he : Continuous (dslope e 0) := continuousOn_univ.1 <|
      (continuousOn_dslope univ_mem).2 ⟨by fun_prop, by fun_prop⟩
    refine (he.intervalIntegrable _ _).congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with u hu hu0
    have hu' : 0 < ξ - u := by
      rw [uIoc_of_le (by linarith)] at hu
      linarith [hu.2]
    rw [dslope_of_ne _ hu0, slope_def_module, sub_zero, real_smul, ofReal_inv]
    simp only [H, e, abs_of_pos hu', abs_of_pos hξ, Real.sign_of_pos hu', Real.sign_of_pos hξ,
      sub_zero, ofReal_one, one_mul, smul_eq_mul]
  have hD := (hH.tendsto_intervalIntegral_fourierInv_fourier (by positivity) hq).const_mul (π : ℂ)
  rw [show H ξ = exp (-(2 * π * a * ξ)) by
    simp only [H, abs_of_pos hξ, Real.sign_of_pos hξ, ofReal_one, one_mul]] at hD
  refine hD.congr fun R ↦ ?_
  -- The symmetric integral is the integral over `(0, R)` of the sum of the values at `±t`.
  have hc : Continuous fun t : ℝ ↦ 𝐞 (t * ξ) • 𝓕 H t :=
    (Real.continuous_fourierChar.comp (by fun_prop)).smul
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hH)
  have hsym := intervalIntegral.integral_sub_integral_eq_integral_comp_neg_add
    (hc.intervalIntegrable (-R) R) (hc.intervalIntegrable (-0) 0)
  rw [neg_zero, intervalIntegral.integral_same, sub_zero] at hsym
  rw [hsym, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hD0 : a ^ 2 + (t : ℂ) ^ 2 ≠ 0 := add_comm ((t : ℂ) ^ 2) _ ▸ ofReal_sq_add_sq_ne_zero ha.ne' t
  rw [add_comm ((t : ℂ) ^ 2)]
  simp only [h𝓕, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, ofReal_neg, neg_sq]
  push_cast
  field_simp
  have hsin := two_sin ((π : ℂ) * 2 * t * ξ)
  rw [neg_mul] at hsin
  linear_combination (-(t : ℂ)) * hsin

/-! ### Gaussians -/

variable {b : ℂ}

/-- The Gaussian `x ↦ e^{-πbx²}` is integrable for `0 < re b`. -/
private theorem integrable_gaussian_pi (hb : 0 < b.re) :
    Integrable fun x : ℝ ↦ cexp (-π * b * x ^ 2) := by
  simpa only [neg_mul] using
    integrable_cexp_neg_mul_sq (b := π * b) (by simpa using mul_pos Real.pi_pos hb)

/-- **The cosine transform of a Gaussian**: for `0 < re b`,
`fourierCos (x ↦ e^{-πbx²}) ξ = b^{-1/2} e^{-πξ²/b}`, with the principal square root. At `b = 1`
the Gaussian `e^{-πx²}` is its own cosine transform. -/
theorem fourierCos_gaussian_pi (hb : 0 < b.re) (ξ : ℝ) :
    fourierCos (fun x : ℝ ↦ cexp (-π * b * x ^ 2)) ξ =
      1 / b ^ (1 / 2 : ℂ) * cexp (-π / b * ξ ^ 2) := by
  have heven : Function.Even fun x : ℝ ↦ cexp (-π * b * x ^ 2) := fun x ↦ by
    simp only [ofReal_neg, neg_sq]
  rw [heven.fourierCos_eq_fourier (integrable_gaussian_pi hb), fourier_gaussian_pi hb]

/-- **The sine transform of `x e^{-πbx²}`**: for `0 < re b`,
`fourierSin (x ↦ x e^{-πbx²}) ξ = ξ b^{-3/2} e^{-πξ²/b}`, with the principal square root. At
`b = 1` the function `x e^{-πx²}` is its own sine transform. -/
theorem fourierSin_mul_gaussian_pi (hb : 0 < b.re) (ξ : ℝ) :
    fourierSin (fun x : ℝ ↦ x * cexp (-π * b * x ^ 2)) ξ =
      ξ / (b * b ^ (1 / 2 : ℂ)) * cexp (-π / b * ξ ^ 2) := by
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs : b ^ (1 / 2 : ℂ) ≠ 0 := (cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)).2 hb0
  have hxG : Integrable fun x : ℝ ↦ (x : ℂ) * cexp (-π * b * x ^ 2) := by
    simpa only [neg_mul] using
      integrable_mul_cexp_neg_mul_sq (b := π * b) (by simpa using mul_pos Real.pi_pos hb)
  have hodd : Function.Odd fun x : ℝ ↦ (x : ℂ) * cexp (-π * b * x ^ 2) := fun x ↦ by
    simp only [ofReal_neg, neg_sq, neg_mul]
  -- The derivative of the transform `b^{-1/2} e^{-πt²/b}` of the Gaussian is the transform of
  -- `-2πix` times the Gaussian.
  have h1 := Real.hasDerivAt_fourier (integrable_gaussian_pi hb)
    (by simpa only [real_smul] using hxG) ξ
  have h2 : HasDerivAt (𝓕 fun x : ℝ ↦ cexp (-π * b * x ^ 2))
      (1 / b ^ (1 / 2 : ℂ) * (cexp (-π / b * ξ ^ 2) * (-π / b * (2 * ξ)))) ξ := by
    rw [fourier_gaussian_pi hb]
    have h := ((hasDerivAt_id ξ).ofReal_comp.fun_pow 2).const_mul (-π / b)
    simpa using (h.cexp).const_mul (1 / b ^ (1 / 2 : ℂ))
  have hlin : 𝓕 (fun x : ℝ ↦ (-2 * π * I * x) • cexp (-π * b * x ^ 2)) ξ =
      -2 * π * I * 𝓕 (fun x : ℝ ↦ (x : ℂ) * cexp (-π * b * x ^ 2)) ξ := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    simp only [Circle.smul_def, smul_eq_mul]
    ring
  have hX := hlin ▸ h1.unique h2
  rw [hodd.fourierSin_eq_fourier hxG]
  generalize 𝓕 (fun x : ℝ ↦ (x : ℂ) * cexp (-π * b * x ^ 2)) ξ = X at hX ⊢
  linear_combination (norm := (field_simp; ring))
    (-(1 / (2 * π : ℂ))) * hX

end TauCeti
