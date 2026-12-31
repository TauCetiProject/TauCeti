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
(`TauCeti.physFourier_eq_fourierInv`), records its zero-frequency value
(`TauCeti.physFourier_zero`), establishes its scaling rule for arbitrary real dilations
(`TauCeti.physFourier_comp_mul`), decomposes functions of definite parity over `(0, ∞)`
(`TauCeti.physFourier_eq_integral_Ioi_add_smul`), and records that modulation by `exp (i ω t)`
preserves integrability (`TauCeti.integrable_cexp_smul_of_integrable`).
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

/-- At zero frequency, the physical-frequency Fourier transform is the Bochner integral. -/
theorem physFourier_zero (f : ℝ → E) : physFourier f 0 = ∫ t : ℝ, f t := by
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

/-- Multiplying an integrable function `f : ℝ → E` by `t ↦ exp (i ω t)` preserves
integrability. -/
theorem integrable_cexp_smul_of_integrable (ω : ℝ) {f : ℝ → E} (hf : Integrable f) :
    Integrable (fun t : ℝ ↦ Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) • f t) := by
  refine (TauCeti.integrable_exp_neg_inner_smul hf (-ω)).congr (.of_forall fun t ↦ ?_)
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_neg,
    neg_mul, neg_neg]
  congr 2
  ring

/-- For a function `f : ℝ → E` satisfying `f (-t) = s • f t` (such as `s = 1` for even functions
and `s = -1` for odd functions), the physical-frequency Fourier transform splits over `(0, ∞)` as
`∫_{t > 0} exp (i ω t) • f t + s • ∫_{t > 0} exp (-i ω t) • f t`. No integrability hypothesis is
needed: if `f` is not integrable then all three integrals vanish. -/
theorem physFourier_eq_integral_Ioi_add_smul {f : ℝ → E} {s : ℂ} (hs : ∀ t, f (-t) = s • f t)
    (ω : ℝ) :
    physFourier f ω =
      (∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) • f t) +
      s • ∫ t in Set.Ioi (0 : ℝ), Complex.exp (Complex.I * (((-ω) * t : ℝ) : ℂ)) • f t := by
  have hunmod (ξ : ℝ) (g : ℝ → E) :
      (fun t : ℝ ↦ Complex.exp (Complex.I * (((-ξ) * t : ℝ) : ℂ)) •
        (Complex.exp (Complex.I * ((ξ * t : ℝ) : ℂ)) • g t)) = g := funext fun t ↦ by
    rw [smul_smul, ← Complex.exp_add]
    have : Complex.I * (((-ξ) * t : ℝ) : ℂ) + Complex.I * ((ξ * t : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [this, Complex.exp_zero, one_smul]
  by_cases hf : Integrable f
  · have hpos := integrable_cexp_smul_of_integrable ω hf
    have hneg := integrable_cexp_smul_of_integrable (-ω) hf
    have hsneg : IntegrableOn (fun t : ℝ ↦
        s • (Complex.exp (Complex.I * (((-ω) * t : ℝ) : ℂ)) • f t)) (Set.Ioi 0) :=
      hneg.integrableOn.smul s
    rw [physFourier_def, MeasureTheory.integral_eq_setIntegral_Ioi_add_comp_neg hpos,
      ← integral_smul, ← integral_add hpos.integrableOn hsneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp only [hs, mul_neg, neg_mul, smul_comm s]
  · have hnot_full : ¬Integrable (fun t : ℝ ↦
        Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) • f t) := fun h ↦
      hf (hunmod ω f ▸ integrable_cexp_smul_of_integrable (-ω) h)
    have hnot_Ioi (ξ : ℝ) : ¬IntegrableOn (fun t : ℝ ↦
        Complex.exp (Complex.I * ((ξ * t : ℝ) : ℂ)) • f t) (Set.Ioi 0) := fun h ↦ by
      have hfIoi : IntegrableOn f (Set.Ioi 0) := by
        rw [IntegrableOn]
        have hcont : Continuous fun t : ℝ ↦ Complex.exp (Complex.I * (((-ξ) * t : ℝ) : ℂ)) := by
          fun_prop
        have hmul : Integrable (fun t : ℝ ↦
            Complex.exp (Complex.I * (((-ξ) * t : ℝ) : ℂ)) •
              (Complex.exp (Complex.I * ((ξ * t : ℝ) : ℂ)) • f t))
            (volume.restrict (Set.Ioi 0)) :=
          h.norm.mono' (hcont.aestronglyMeasurable.smul h.aestronglyMeasurable)
            (.of_forall fun t ↦ by
              rw [norm_smul,
                show Complex.I * (((-ξ) * t : ℝ) : ℂ) = (((-ξ) * t : ℝ) : ℂ) * Complex.I by ring,
                Complex.norm_exp_ofReal_mul_I, one_mul])
        rwa [hunmod ξ f] at hmul
      have hfIio : IntegrableOn f (Set.Iio 0) := by
        have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage_emb
          measurableEmbedding_neg (Set.Ioi (0 : ℝ))
        rw [Set.neg_preimage, Set.neg_Ioi, neg_zero] at hmp
        have hcomp : IntegrableOn (fun t : ℝ ↦ f (-t)) (Set.Iio 0) :=
          (hmp.integrable_comp_emb measurableEmbedding_neg).2 hfIoi
        have hne : s ≠ 0 := fun hs0 ↦ by
          have : f = 0 := funext fun t ↦ by simpa [hs0] using hs (-t)
          exact hf (this ▸ integrable_zero _ _ _)
        have h1 : IntegrableOn (fun t : ℝ ↦ s • f t) (Set.Iio 0) :=
          hcomp.congr_fun (fun t _ ↦ hs t) measurableSet_Iio
        have h2 : IntegrableOn (fun t : ℝ ↦ s⁻¹ • (s • f t)) (Set.Iio 0) := h1.smul s⁻¹
        exact h2.congr_fun (fun t _ ↦ inv_smul_smul₀ hne (f t)) measurableSet_Iio
      have hunion : Set.Ioi (0 : ℝ) ∪ Set.Iio 0 = {0}ᶜ := Set.union_comm _ _ ▸ Set.Iio_union_Ioi
      have hcompl : IntegrableOn f {0}ᶜ := hunion ▸ hfIoi.union hfIio
      rw [IntegrableOn, restrict_compl_singleton] at hcompl
      exact hf hcompl
    rw [physFourier_def, integral_undef hnot_full, integral_undef (hnot_Ioi ω),
      integral_undef (hnot_Ioi (-ω)), smul_zero, add_zero]

end TauCeti
