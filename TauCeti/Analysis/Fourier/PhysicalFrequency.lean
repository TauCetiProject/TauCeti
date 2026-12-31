/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# The physical-frequency Fourier transform

Defines the physical-frequency Fourier transform on `ℝ` with values in any complex normed space
`E`,

`TauCeti.physFourier f ω = ∫ t : ℝ, Complex.exp (Complex.I * (ω * t)) • f t`,

relates it explicitly to Mathlib's `-2π` forward transform `𝓕`
(`TauCeti.physFourier_eq_fourier`) and `+2π` inverse transform `𝓕⁻`
(`TauCeti.physFourier_eq_fourierInv`), records its vanishing on the zero function
(`TauCeti.physFourier_zero`) and its zero-frequency value (`TauCeti.physFourier_apply_zero`),
establishes its scaling rule for arbitrary real dilations
(`TauCeti.physFourier_comp_mul`), decomposes functions satisfying a reflection identity
`f (-t) = s • f t` almost everywhere on `(0, ∞)`
(`TauCeti.physFourier_eq_integral_Ioi_add_smul`), and records that modulation by
`exp (i ω t)` preserves integrability with respect to any measure on `ℝ`
(`TauCeti.integrable_cexp_smul_iff`).
-/

public section

noncomputable section

open Complex MeasureTheory
open scoped FourierTransform

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The physical-frequency Fourier transform `ω ↦ ∫ t, exp (i ω t) • f t`. -/
def physFourier (f : ℝ → E) (ω : ℝ) : E :=
  ∫ t : ℝ, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) • f t

theorem physFourier_def (f : ℝ → E) (ω : ℝ) :
    physFourier f ω = ∫ t : ℝ, Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) • f t :=
  (rfl)

/-- The physical-frequency Fourier transform of the zero function vanishes. -/
@[simp]
theorem physFourier_zero : physFourier (0 : ℝ → E) = 0 :=
  funext fun _ ↦ by simp [physFourier_def]

/-- At zero frequency, the physical-frequency Fourier transform is the Bochner integral. -/
@[simp]
theorem physFourier_apply_zero (f : ℝ → E) : physFourier f 0 = ∫ t : ℝ, f t := by
  simp [physFourier_def]

/-- Bridge between the physical-frequency Fourier transform and Mathlib's forward Fourier
transform `𝓕` (which uses the `-2π` exponent). -/
theorem physFourier_eq_fourier (f : ℝ → E) (ω : ℝ) :
    physFourier f ω = 𝓕 f (-(ω / (2 * Real.pi))) := by
  have h := TauCeti.integral_exp_smul_eq_fourier f (-ω)
  have harg : (2 * Real.pi)⁻¹ • (-ω) = -(ω / (2 * Real.pi)) := by
    simp [smul_eq_mul, div_eq_mul_inv, mul_comm]
  rw [harg] at h
  rw [physFourier_def, ← h]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_neg,
    neg_mul, neg_neg]
  congr 2
  ring

/-- Bridge between the physical-frequency Fourier transform and Mathlib's inverse Fourier
transform `𝓕⁻` (which uses the `+2π` exponent). -/
theorem physFourier_eq_fourierInv (f : ℝ → E) (ω : ℝ) :
    physFourier f ω = 𝓕⁻ f (ω / (2 * Real.pi)) := by
  rw [physFourier_eq_fourier, Real.fourierInv_eq_fourier_neg]

/-- Scaling rule for the physical-frequency Fourier transform under an arbitrary real dilation
`c : ℝ`. -/
theorem physFourier_comp_mul (f : ℝ → E) (c ω : ℝ) :
    physFourier (fun t ↦ f (c * t)) ω = |c|⁻¹ • physFourier f (ω / c) := by
  rw [physFourier_eq_fourierInv, physFourier_eq_fourierInv]
  have hf : (fun t : ℝ ↦ f (c * t)) = fun t ↦ f (c • t) := funext fun t ↦ by rw [smul_eq_mul]
  rw [hf, TauCeti.fourierInv_comp_smul]
  simp only [Module.finrank_self, pow_one]
  refine congrArg (|c|⁻¹ • ·) (congrArg (𝓕⁻ f) ?_)
  simp only [smul_eq_mul, div_eq_mul_inv]
  ring

/-- Multiplying `f : ℝ → E` by `t ↦ exp (i ω t)` preserves integrability with respect to any
measure `μ` on `ℝ`. -/
theorem integrable_cexp_smul_iff {μ : Measure ℝ} (ω : ℝ) {f : ℝ → E} :
    Integrable (fun t : ℝ ↦ Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) • f t) μ ↔
      Integrable f μ := by
  have h := VectorFourier.fourierIntegral_convergent_iff (μ := μ) (f := f)
    Real.continuous_probChar (L := LinearMap.mul ℝ ℝ) continuous_mul (-ω)
  refine (integrable_congr (.of_forall fun t ↦ ?_)).trans h
  simp only [Circle.smul_def, LinearMap.mul_apply', Real.probChar_apply]
  congr 2
  push_cast
  ring

/-- For a function `f : ℝ → E` satisfying `f (-t) = s • f t` almost everywhere on `(0, ∞)` (such as
`s = 1` for even functions and `s = -1` for odd functions), the physical-frequency Fourier transform
splits over `(0, ∞)` as `∫_{t > 0} exp (i ω t) • f t + s • ∫_{t > 0} exp (-i ω t) • f t`. No
integrability hypothesis is needed: if `f` is not integrable then all three integrals vanish. -/
theorem physFourier_eq_integral_Ioi_add_smul {f : ℝ → E} {s : ℂ}
    (hs : ∀ᵐ t ∂volume.restrict (Set.Ioi (0 : ℝ)), f (-t) = s • f t)
    (ω : ℝ) :
    physFourier f ω =
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) • f t) +
      s • ∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (((-ω) * t : ℝ) : ℂ)) • f t := by
  by_cases hf : Integrable f
  · have hpos := (integrable_cexp_smul_iff ω).2 hf
    have hneg := (integrable_cexp_smul_iff (-ω)).2 hf
    have hsneg : IntegrableOn (fun t : ℝ ↦
        s • (Complex.exp (Complex.I * (((-ω) * t : ℝ) : ℂ)) • f t)) (Set.Ioi 0) :=
      hneg.integrableOn.smul s
    rw [physFourier_def, MeasureTheory.integral_eq_setIntegral_Ioi_add_comp_neg hpos,
      ← integral_smul, ← integral_add hpos.integrableOn hsneg]
    refine integral_congr_ae (hs.mono fun t ht ↦ ?_)
    simp only [ht, mul_neg, neg_mul, smul_comm s]
  · have hnot_full : ¬Integrable (fun t : ℝ ↦
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) • f t) :=
      mt (integrable_cexp_smul_iff ω).1 hf
    have hnot_Ioi (ξ : ℝ) : ¬IntegrableOn (fun t : ℝ ↦
        Complex.exp (Complex.I * ((ξ * t : ℝ) : ℂ)) • f t) (Set.Ioi 0) := fun h ↦
      hf ((MeasureTheory.integrable_iff_integrableOn_Ioi_of_ae_neg_eq_smul hs (by simp)).2
        ((integrable_cexp_smul_iff ξ).1 h))
    rw [physFourier_def, integral_undef hnot_full, integral_undef (hnot_Ioi ω),
      integral_undef (hnot_Ioi (-ω)), smul_zero, add_zero]

end TauCeti
