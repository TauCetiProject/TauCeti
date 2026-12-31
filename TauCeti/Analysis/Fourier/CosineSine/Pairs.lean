/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Fourier.CosineSine
import TauCeti.Analysis.Calculus.Deriv.Integrable
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.Inversion
import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Function.LpSeminorm.HalfLine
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
from Mathlib's Gaussian Fourier transform `fourier_gaussian_pi` and Tau Ceti’s
`TauCeti.fourier_mul_cexp_neg_mul_norm_sq_real`. At `b = 1` they are self-dual:
`fourierCos (e^{-πx²}) ξ = e^{-πξ²}` and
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
  have hd : DifferentiableAt ℝ H ξ := by
    refine (show DifferentiableAt ℝ (fun x : ℝ ↦ exp (-(2 * π * a * x))) ξ by
      fun_prop).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hξ] with x hx
    simp [H, Real.sign_of_pos hx, abs_of_pos hx]
  obtain ⟨δ, hδ, hq⟩ := hd.exists_intervalIntegrable_inv_smul_sub hH.aestronglyMeasurable
  simp only [real_smul, ofReal_inv] at hq
  have hD := (hH.tendsto_intervalIntegral_fourierInv_fourier hδ.ne' hq).const_mul (π : ℂ)
  rw [show H ξ = exp (-(2 * π * a * ξ)) by
    simp only [H, abs_of_pos hξ, Real.sign_of_pos hξ, ofReal_one, one_mul]] at hD
  refine hD.congr fun R ↦ ?_
  -- The symmetric integral is the integral over `(0, R)` of the sum of the values at `±t`.
  have hc : Continuous fun t : ℝ ↦ 𝐞 (t * ξ) • 𝓕 H t :=
    (Real.continuous_fourierChar.comp (by fun_prop)).smul hH.continuous_fourier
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
  have hxG : Integrable fun x : ℝ ↦ (x : ℂ) * cexp (-π * b * x ^ 2) := by
    simpa only [neg_mul] using
      integrable_mul_cexp_neg_mul_sq (b := π * b) (by simpa using mul_pos Real.pi_pos hb)
  have hodd : Function.Odd fun x : ℝ ↦ (x : ℂ) * cexp (-π * b * x ^ 2) := fun x ↦ by
    simp only [ofReal_neg, neg_sq, neg_mul]
  have h := fourier_mul_cexp_neg_mul_norm_sq_real (b := π * b)
    (by simpa using mul_pos Real.pi_pos hb) ξ
  simp only [Real.norm_eq_abs, ← ofReal_pow, sq_abs, ← neg_mul] at h
  simp only [ofReal_pow] at h
  rw [hodd.fourierSin_eq_fourier hxG, h,
    show (π : ℂ) / (π * b) = b⁻¹ by field_simp,
    inv_cpow _ _ (slitPlane_arg_ne_pi (.inl hb)),
    show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, cpow_add _ _ hb0, cpow_one,
    show -(π : ℂ) ^ 2 * ξ ^ 2 / (π * b) = -π / b * ξ ^ 2 by field_simp]
  linear_combination (-(ξ / (b * b ^ (1 / 2 : ℂ)) * cexp (-π / b * ξ ^ 2))) * I_mul_I

end TauCeti
