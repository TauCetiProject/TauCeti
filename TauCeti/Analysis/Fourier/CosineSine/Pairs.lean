/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Fourier.CosineSine
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.Fourier.CosineSine.Inversion
import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Integral.Bochner.Basic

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
inversion theorem for the even extension `e^{-2πa|x|}`, whose transform is integrable, and
`TauCeti.tendsto_fourierSin_inversion` for the exponential, which is smooth near every `ξ > 0`.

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
`SFIT/Fourier/CosineSine.lean`; the sine integral here also uses bounded-variation
inversion.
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
  have hof : ContDiff ℝ 1 fun x : ℝ ↦ (x : ℂ) := ofRealCLM.contDiff
  have hd : ContDiff ℝ 1 (fun x : ℝ ↦ exp (-(2 * π * a * x))) := by fun_prop
  obtain ⟨C, hC⟩ := hd.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_Icc (ξ - 1) (ξ + 1)) isCompact_Icc
  have hle : ξ - 1 ≤ ξ + 1 := by linarith
  have hbv := hC.locallyBoundedVariationOn _ _ (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
  rw [inter_self] at hbv
  have hc := hd.continuous.continuousAt (x := ξ)
  have h := (tendsto_fourierSin_inversion (integrableOn_exp_neg_two_pi_mul ha) hξ
    ⟨1, one_pos, hbv⟩ hc.continuousWithinAt hc.continuousWithinAt).const_mul (π : ℂ)
  rw [add_self_div_two] at h
  refine h.congr fun R ↦ ?_
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [fourierSin_exp_neg ha, mul_left_comm, div_mul_eq_div_div_swap, mul_div_cancel₀ _ hπ,
    add_comm (a ^ 2), mul_right_comm (2 * π)]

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
