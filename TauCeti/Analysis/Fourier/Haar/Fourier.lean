/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Haar.Basic
public import TauCeti.Analysis.Fourier.Interval
public import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Integral.Dilation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fourier transform of the Haar correlation

The Fourier transform of the Haar step is a phase times the product of a sine and a sinc.
Correlating a generator with the Haar step multiplies its Fourier transform by the conjugate
of this expression. In particular, the even correlation of the Haar step with itself has a
nonnegative Fourier transform. On the reference frequency band its reciprocal is bounded
by `π² / 4`. This allows the Haar convolution to be inverted on a dyadic frequency band.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§5.1 and 5.3.
-/

public section

noncomputable section

open MeasureTheory Set ComplexConjugate ContinuousLinearMap
open scoped FourierTransform Convolution

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The Fourier transform of a Haar correlation is the conjugate Haar transform times the
Fourier transform of the generator. -/
theorem fourier_shiftCorrelation {k : ℝ → F} (hk : Integrable k) (ξ : ℝ) :
    𝓕 (shiftCorrelation k) ξ =
      conj (𝓕 (fun u ↦ (haarStep u : ℂ)) ξ) • 𝓕 k ξ := by
  rw [shiftCorrelation_eq_convolution,
    Real.fourier_convolution_eq integrable_haarStep.comp_neg hk, Real.conj_fourier_apply]
  simp only [Complex.conj_ofReal]

/-- The Haar step has Fourier transform `i exp(-π i ξ) sin(π ξ/2) sinc(π ξ/2)`.
The sinc form includes frequency zero. -/
theorem fourier_haarStep (ξ : ℝ) :
    𝓕 (fun u ↦ (haarStep u : ℂ)) ξ =
      Complex.I * Complex.exp (-(Real.pi * ξ : ℝ) * Complex.I) *
        Real.sin (Real.pi * ξ / 2) * Real.sinc (Real.pi * ξ / 2) := by
  let f (a b : ℝ) : ℝ → ℂ := (Icc a b).indicator 1
  have heq : (fun u ↦ (haarStep u : ℂ)) =ᵐ[volume] f 0 (1 / 2) - f (1 / 2) 1 := by
    have h₁ := indicator_ae_eq_of_ae_eq_set (μ := volume)
      (f := (1 : ℝ → ℂ)) (Ico_ae_eq_Icc (a := (0 : ℝ)) (b := 1 / 2))
    have h₂ := indicator_ae_eq_of_ae_eq_set (μ := volume)
      (f := (1 : ℝ → ℂ)) (Ico_ae_eq_Icc (a := (1 / 2 : ℝ)) (b := 1))
    filter_upwards [h₁, h₂] with u hu hv
    simp only [haarStep_apply, f, indicator, mem_Icc, Pi.sub_apply] at *
    split_ifs at * <;> norm_num at * <;> grind
  have hi (a b : ℝ) : Integrable (f a b) := by
    exact (integrableOn_const measure_Icc_lt_top.ne).integrable_indicator measurableSet_Icc
  rw [Real.fourier_congr_ae heq, (hi 0 (1 / 2)).fourier_sub (hi (1 / 2) 1)]
  simp only [Pi.sub_apply, f, fourier_indicator_Icc_one (by norm_num : (0 : ℝ) ≤ 1 / 2),
    fourier_indicator_Icc_one (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  let t : ℝ := Real.pi * ξ / 2
  have h₁ : -(Real.pi * (0 + 1 / 2) * ξ : ℝ) = -t := by dsimp [t]; ring
  have h₂ : -(Real.pi * (1 / 2 + 1) * ξ : ℝ) = -2 * t - t := by dsimp [t]; ring
  have h₃ : Real.pi * (1 / 2 - 0) * ξ = t := by dsimp [t]; ring
  have h₄ : Real.pi * (1 - 1 / 2) * ξ = t := by dsimp [t]; ring
  have hphase : -(Real.pi * ξ : ℝ) = -2 * t := by dsimp [t]; ring
  simp only [← Complex.ofReal_neg]
  rw [h₁, h₂, h₃, h₄, hphase]
  have hexp : Complex.exp ((-2 * t - t : ℝ) * Complex.I) =
      Complex.exp ((-2 * t : ℝ) * Complex.I) * Complex.exp ((-t : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hexp' : Complex.exp ((-t : ℝ) * Complex.I) =
      Complex.exp ((-2 * t : ℝ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [Complex.ofReal_sin, Complex.sin]
  simp only [← Complex.ofReal_neg]
  rw [hexp, hexp']
  dsimp only [t]
  ring_nf
  simp
  ring

/-- The transform of the even Haar correlation is the squared modulus of the Haar transform. -/
theorem fourier_shiftCorrelation_haarStep (ξ : ℝ) :
    𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ =
      ((Real.sin (Real.pi * ξ / 2) ^ 2 * Real.sinc (Real.pi * ξ / 2) ^ 2 : ℝ) : ℂ) := by
  have hcast : (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) =
      shiftCorrelation (fun t ↦ (haarStep t : ℂ)) := by
    ext t
    simpa only [shiftCorrelation_def, Complex.real_smul, smul_eq_mul,
      ← Complex.ofReal_mul] using
      (integral_complex_ofReal (μ := volume)
        (f := fun u ↦ haarStep u * haarStep (t + u))).symm
  rw [hcast, fourier_shiftCorrelation integrable_haarStep.ofReal, fourier_haarStep]
  simp only [smul_eq_mul, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hphase : conj (Complex.exp (-(Real.pi * ξ : ℝ) * Complex.I)) *
      Complex.exp (-(Real.pi * ξ : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  calc
    _ = (-Complex.I * Complex.I) *
        (conj (Complex.exp (-(Real.pi * ξ : ℝ) * Complex.I)) *
          Complex.exp (-(Real.pi * ξ : ℝ) * Complex.I)) *
        (Real.sin (Real.pi * ξ / 2) : ℂ) ^ 2 *
        (Real.sinc (Real.pi * ξ / 2) : ℂ) ^ 2 := by
          simp only [Complex.ofReal_mul]
          ring
    _ = _ := by rw [hphase]; simp

/-- The multiplier given by the Fourier transform of the even Haar correlation at
frequency `r * ξ` acts by convolution with the correlation dilated by `r`. -/
theorem fourierInv_smul_fourier_shiftCorrelation_haarStep
    {g : ℝ → F} (hg : Integrable g) {r : ℝ} (hr : 0 < r) :
    𝓕⁻ (fun ξ ↦ 𝓕 (fun t ↦ (shiftCorrelation (E := ℝ) haarStep t : ℂ)) (r * ξ) • g ξ) =
      (fun t ↦ r⁻¹ * shiftCorrelation haarStep (t / r)) ⋆ 𝓕⁻ g := by
  let k := fun t ↦ (shiftCorrelation (E := ℝ) haarStep t : ℂ)
  have hk : Integrable k := (integrable_shiftCorrelation integrable_haarStep).ofReal
  funext x
  have h := Real.convolution_fourierInv_eq (lsmul ℂ ℂ)
    (hk.inv_pow_finrank_smul_comp_inv_smul r) hg x
  simp only [lsmul_apply, fourier_inv_pow_finrank_smul_comp_inv_smul k hr] at h
  simpa only [k, convolution_def, lsmul_apply, Module.finrank_self, pow_one, smul_eq_mul,
    div_eq_inv_mul, Complex.real_smul, ← Complex.ofReal_mul, Complex.coe_smul] using h.symm

/-- The Fourier transform of the even Haar correlation is unchanged by taking the absolute
value of the frequency. -/
@[simp]
theorem fourier_shiftCorrelation_haarStep_abs (ξ : ℝ) :
    𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) |ξ| =
      𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ := by
  rcases le_or_gt 0 ξ with hξ | hξ
  · rw [abs_of_nonneg hξ]
  · simp only [abs_of_neg hξ, fourier_shiftCorrelation_haarStep, mul_neg, neg_div,
      Real.sin_neg, Real.sinc_neg, neg_sq]

/-- The Fourier transform of the even Haar correlation is bounded below by `4 / π²`
on the reference band `[1/2, 1]`. In particular it has no zeros there. -/
theorem le_norm_fourier_shiftCorrelation_haarStep {ξ : ℝ} (hξ : ξ ∈ Icc (1 / 2) 1) :
    4 / Real.pi ^ 2 ≤
      ‖𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ‖ := by
  have hξpos : 0 < ξ := by linarith [hξ.1]
  have htpos : 0 < Real.pi * ξ / 2 := by positivity
  have hcos := Real.one_sub_mul_le_cos
    (x := Real.pi * (1 - ξ)) (by nlinarith [Real.pi_pos, hξ.2])
    (by nlinarith [Real.pi_pos, hξ.1])
  have hangle : Real.pi * (1 - ξ) = Real.pi - Real.pi * ξ := by ring
  rw [hangle, Real.cos_pi_sub] at hcos
  have hcancel : 2 / Real.pi * (Real.pi - Real.pi * ξ) = 2 - 2 * ξ := by
    field_simp
  rw [hcancel] at hcos
  have hsin := Real.cos_two_mul (Real.pi * ξ / 2)
  have hsin' := Real.sin_sq_add_cos_sq (Real.pi * ξ / 2)
  have hdouble : 2 * (Real.pi * ξ / 2) = Real.pi * ξ := by ring
  rw [hdouble] at hsin
  have hs : ξ ≤ Real.sin (Real.pi * ξ / 2) ^ 2 := by linarith
  rw [fourier_shiftCorrelation_haarStep, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Real.sinc_of_ne_zero htpos.ne']
  have hsq : ξ ^ 2 ≤ (Real.sin (Real.pi * ξ / 2) ^ 2) ^ 2 :=
    pow_le_pow_left₀ hξpos.le hs 2
  apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).2
  field_simp
  nlinarith

/-- The reciprocal of the even Haar correlation's Fourier transform has modulus at most
`π² / 4` on `[1/2, 1]`. -/
theorem norm_inv_fourier_shiftCorrelation_haarStep_le {ξ : ℝ}
    (hξ : ξ ∈ Icc (1 / 2) 1) :
    ‖(𝓕 (fun t ↦ ((shiftCorrelation (E := ℝ) haarStep t : ℝ) : ℂ)) ξ)⁻¹‖ ≤
      Real.pi ^ 2 / 4 := by
  rw [norm_inv]
  have h := le_norm_fourier_shiftCorrelation_haarStep hξ
  have hpos : 0 < 4 / Real.pi ^ 2 := by positivity
  calc
    _ ≤ (4 / Real.pi ^ 2)⁻¹ := inv_anti₀ hpos h
    _ = _ := by field_simp

end TauCeti
