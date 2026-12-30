/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay

/-!
# The physical-frequency Fourier transform

Defines the physical-frequency Fourier transform on `ℝ`,

`TauCeti.physFourier f ω = ∫ t : ℝ, Complex.exp (Complex.I * (ω * t)) * f t`,

relates it explicitly to Mathlib's `-2π` forward transform `𝓕`
(`TauCeti.physFourier_eq_fourier`) and `+2π` inverse transform `𝓕⁻`
(`TauCeti.physFourier_eq_fourierInv`), establishes its scaling rule for arbitrary real dilations
(`TauCeti.physFourier_comp_mul`), and records that modulation by `exp (i ω t)` preserves
integrability (`TauCeti.integrable_cexp_mul_of_integrable`).
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped FourierTransform

namespace TauCeti

/-- The physical-frequency Fourier transform `ω ↦ ∫ t, exp (i ω t) f t`. -/
def physFourier (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * f t

theorem physFourier_def (f : ℝ → ℂ) (ω : ℝ) :
    physFourier f ω = ∫ t : ℝ, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * f t :=
  (rfl)

/-- Bridge between the physical-frequency Fourier transform and Mathlib's forward Fourier
transform `𝓕` (which uses the `-2π` exponent). -/
theorem physFourier_eq_fourier (f : ℝ → ℂ) (ω : ℝ) :
    physFourier f ω = 𝓕 f (-(ω / (2 * Real.pi))) := by
  have h := TauCeti.integral_exp_smul_eq_fourier f (-ω)
  have harg : (2 * Real.pi)⁻¹ • (-ω) = -(ω / (2 * Real.pi)) := by
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [harg] at h
  rw [physFourier_def, ← h]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    neg_mul, neg_neg]
  congr 2
  ring

/-- Bridge between the physical-frequency Fourier transform and Mathlib's inverse Fourier
transform `𝓕⁻` (which uses the `+2π` exponent). -/
theorem physFourier_eq_fourierInv (f : ℝ → ℂ) (ω : ℝ) :
    physFourier f ω = 𝓕⁻ f (ω / (2 * Real.pi)) := by
  rw [physFourier_eq_fourier, Real.fourierInv_eq_fourier_neg]

/-- Scaling rule for the physical-frequency Fourier transform under an arbitrary real dilation
`c : ℝ`. -/
theorem physFourier_comp_mul (f : ℝ → ℂ) (c ω : ℝ) :
    physFourier (fun t ↦ f (c * t)) ω = ((|c| : ℝ) : ℂ)⁻¹ * physFourier f (ω / c) := by
  rw [physFourier_eq_fourierInv, physFourier_eq_fourierInv]
  have hf : (fun t : ℝ ↦ f (c * t)) = fun t ↦ f (c • t) := funext fun t ↦ by rw [smul_eq_mul]
  rw [hf, TauCeti.fourierInv_comp_smul]
  simp only [Module.finrank_self, pow_one, Complex.real_smul, Complex.ofReal_inv, smul_eq_mul]
  refine congrArg (((|c| : ℝ) : ℂ)⁻¹ * ·) (congrArg (𝓕⁻ f) ?_)
  simp only [div_eq_mul_inv]
  ring

/-- Multiplying an integrable complex function on `ℝ` by `t ↦ exp (i ω t)` preserves
integrability. -/
theorem integrable_cexp_mul_of_integrable (ω : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (fun t : ℝ ↦ Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * f t) := by
  refine (TauCeti.integrable_exp_neg_inner_smul hf (-ω)).congr (.of_forall fun t ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
    neg_mul, neg_neg]
  congr 2
  ring

end TauCeti
