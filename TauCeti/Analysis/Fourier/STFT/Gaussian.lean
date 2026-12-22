/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.STFT.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
public import Mathlib.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The unit Gaussian window

On a real inner product space `E` of dimension `d`, the unit Gaussian window is
`γ(t) = 2^(d/4) exp(-π ‖t‖²)`. It is the Schwartz Gaussian `exp(-π ‖t‖²)` normalised to have
`L²` norm one, and it is its own Fourier transform.

Completing the square computes its short-time Fourier transform with itself:
`V_γ γ(x, ω) = e(-⟪x, ω⟫ / 2) exp(-π (‖x‖² + ‖ω‖²) / 2)`, where `e(s) = exp(2πis)`. In particular
`V_γ γ` is integrable on phase space and the integral of its modulus is `2^d`. The Gaussian is the
reference window defining Feichtinger's algebra, and this computation shows that the Gaussian
itself belongs to that algebra.

See Gröchenig, *Foundations of Time-Frequency Analysis*, Chapter 3, and Jakobsen,
*On a (no longer) new Segal algebra*, §4.
-/

public section

noncomputable section

open MeasureTheory Complex Module
open scoped InnerProductSpace FourierTransform ComplexConjugate Real SchwartzMap

namespace TauCeti.TimeFrequencyAnalysis

section Definition

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unit Gaussian window `γ(t) = 2^(d/4) exp(-π ‖t‖²)` on a real inner product space of
dimension `d`, as a complex Schwartz function. Its `L²` norm is one
(`TauCeti.TimeFrequencyAnalysis.norm_toLp_unitGaussian`). -/
def unitGaussian : 𝓢(E, ℂ) :=
  (((2 : ℝ) ^ ((finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) •
    SchwartzMap.gaussian (b := π) (by simpa using Real.pi_pos)

variable {E}

/-- The unit Gaussian window is the real function `t ↦ 2^(d/4) exp(-π ‖t‖²)`. -/
@[simp]
theorem unitGaussian_apply (t : E) :
    unitGaussian E t = ((2 ^ ((finrank ℝ E : ℝ) / 4) * Real.exp (-π * ‖t‖ ^ 2) : ℝ) : ℂ) := by
  simp [unitGaussian, Complex.ofReal_exp]

end Definition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The unit Gaussian window is its own Fourier transform. -/
@[simp]
theorem fourier_unitGaussian : 𝓕 (unitGaussian E) = unitGaussian E := by
  simp [unitGaussian]

/-- The `L²` class of the unit Gaussian window is its own `L²` Fourier transform. -/
theorem fourier_toLp_unitGaussian :
    𝓕 ((unitGaussian E).toLp 2) = (unitGaussian E).toLp 2 := by
  rw [SchwartzMap.toLp_fourier_eq, fourier_unitGaussian]

/-- The unit Gaussian window has `L²` norm one. -/
@[simp]
theorem norm_toLp_unitGaussian : ‖(unitGaussian E).toLp 2‖ = 1 := by
  have hπ : 0 < ((π : ℝ) : ℂ).re := by simpa using Real.pi_pos
  have hsq := TauCeti.norm_toLp_gaussian_sq (V := E) hπ
  have hsmul : (unitGaussian E).toLp 2 =
      (((2 : ℝ) ^ ((finrank ℝ E : ℝ) / 4) : ℝ) : ℂ) •
        (SchwartzMap.gaussian (V := E) hπ).toLp 2 := by
    rw [unitGaussian, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul,
      SchwartzMap.toLpCLM_apply]
  have hc : ((2 : ℝ) ^ ((finrank ℝ E : ℝ) / 4)) ^ 2 * (π / (2 * π)) ^ ((finrank ℝ E : ℝ) / 2) =
      1 := by
    rw [show π / (2 * π) = (2 : ℝ)⁻¹ by field_simp, Real.inv_rpow (by norm_num),
      ← Real.rpow_mul_natCast (by norm_num), Nat.cast_ofNat,
      show (finrank ℝ E : ℝ) / 4 * 2 = finrank ℝ E / 2 by ring]
    exact mul_inv_cancel₀ (by positivity)
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [hsmul, norm_smul, mul_pow, hsq]
  simpa using hc

local notation "γ" => SchwartzMap.toLp (unitGaussian E) 2 (volume : Measure E)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Completing the square: the product of the Gaussian and its translate by `x` is a Gaussian of
twice the parameter centred at `x / 2`. -/
private theorem unitGaussian_mul_conj_sub (x t : E) :
    unitGaussian E t * conj (unitGaussian E (t - x)) =
      ((2 ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(π / 2) * ‖x‖ ^ 2) : ℝ) : ℂ) *
        cexp (-(2 * π : ℂ) * ‖t - (2 : ℝ)⁻¹ • x‖ ^ 2) := by
  rw [unitGaussian_apply, unitGaussian_apply, Complex.conj_ofReal]
  have hc : ((2 : ℝ) ^ ((finrank ℝ E : ℝ) / 4)) * 2 ^ ((finrank ℝ E : ℝ) / 4) =
      2 ^ ((finrank ℝ E : ℝ) / 2) := by
    rw [← Real.rpow_add (by norm_num)]
    ring_nf
  have he : -π * ‖t‖ ^ 2 + -π * ‖t - x‖ ^ 2 =
      -(π / 2) * ‖x‖ ^ 2 + -(2 * π) * ‖t - (2 : ℝ)⁻¹ • x‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real t, norm_smul, real_inner_smul_right]
    norm_num
    ring
  have hexp : cexp (-(2 * π : ℂ) * ‖t - (2 : ℝ)⁻¹ • x‖ ^ 2) =
      (Real.exp (-(2 * π) * ‖t - (2 : ℝ)⁻¹ • x‖ ^ 2) : ℂ) := by
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  rw [hexp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj, mul_mul_mul_comm, hc,
    ← Real.exp_add, he, Real.exp_add]
  ring

/-- **The Gaussian coefficient of the Gaussian.** The short-time Fourier transform of the unit
Gaussian window with itself is `e(-⟪x, ω⟫ / 2) exp(-π (‖x‖² + ‖ω‖²) / 2)`. -/
theorem stft_unitGaussian (x ω : E) :
    stft γ γ (x, ω) =
      (Real.fourierChar (-(⟪x, ω⟫_ℝ / 2)) : ℂ) * Real.exp (-(π / 2) * (‖x‖ ^ 2 + ‖ω‖ ^ 2)) := by
  have hrep := (unitGaussian E).coeFn_toLp two_ne_zero volume
  have hrep' := (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae hrep
  have h2π : 0 < (2 * π : ℂ).re := by simp [Real.pi_pos]
  set K : ℂ := ((2 ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(π / 2) * ‖x‖ ^ 2) : ℝ) : ℂ)
  calc stft γ γ (x, ω)
      = 𝓕 (K • fun t ↦ cexp (-(2 * π : ℂ) * ‖t - (2 : ℝ)⁻¹ • x‖ ^ 2)) ω := by
        rw [stft_eq_fourier, Real.fourier_eq, Real.fourier_eq]
        refine integral_congr_ae ?_
        filter_upwards [hrep, hrep'] with t h1 h2
        rw [h1, h2, unitGaussian_mul_conj_sub]
        simp only [K, Pi.smul_apply, smul_eq_mul]
    _ = K * (Real.fourierChar (-⟪(2 : ℝ)⁻¹ • x, ω⟫_ℝ) •
          ((π / (2 * π) : ℂ) ^ (finrank ℝ E / 2 : ℂ) *
            cexp (-π ^ 2 * ‖ω‖ ^ 2 / (2 * π)))) := by
        rw [Real.fourier_const_smul, Pi.smul_apply,
          TauCeti.fourier_comp_sub_const (fun s : E ↦ cexp (-(2 * π : ℂ) * ‖s‖ ^ 2)),
          fourier_gaussian_innerProductSpace h2π, smul_eq_mul]
    _ = _ := by
        have h1 : ((π : ℂ) / (2 * π)) ^ ((finrank ℝ E : ℂ) / 2) =
            (((2 : ℝ)⁻¹ ^ ((finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cpow (by norm_num)]
          congr 1
          · field_simp
            push_cast
            ring
          · push_cast
            ring
        have h2 : cexp (-π ^ 2 * ‖ω‖ ^ 2 / (2 * π)) = (Real.exp (-(π / 2) * ‖ω‖ ^ 2) : ℂ) := by
          rw [Complex.ofReal_exp]
          congr 1
          push_cast
          field_simp
        have h3 : (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(π / 2) * ‖x‖ ^ 2) *
            ((2 : ℝ)⁻¹ ^ ((finrank ℝ E : ℝ) / 2) * Real.exp (-(π / 2) * ‖ω‖ ^ 2)) =
              Real.exp (-(π / 2) * (‖x‖ ^ 2 + ‖ω‖ ^ 2)) := by
          rw [mul_mul_mul_comm, ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.exp_add]
          norm_num
          ring_nf
        rw [h1, h2, real_inner_smul_left, show -((2 : ℝ)⁻¹ * ⟪x, ω⟫_ℝ) = -(⟪x, ω⟫_ℝ / 2) by ring,
          ← h3, Circle.smul_def, smul_eq_mul]
        simp only [K]
        push_cast
        ring

/-- The modulus of the Gaussian coefficient is the phase-space Gaussian
`exp(-π (‖x‖² + ‖ω‖²) / 2)`. -/
theorem norm_stft_unitGaussian (x ω : E) :
    ‖stft γ γ (x, ω)‖ = Real.exp (-(π / 2) * (‖x‖ ^ 2 + ‖ω‖ ^ 2)) := by
  rw [stft_unitGaussian, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- The modulus of the Gaussian coefficient splits as a product over the two phase-space
coordinates, each factor being the modulus of the Schwartz Gaussian of parameter `π / 2`. -/
private theorem norm_stft_unitGaussian_eq_mul (z : E × E) :
    ‖stft γ γ z‖ = Real.exp (-(π / 2) * ‖z.1‖ ^ 2) * Real.exp (-(π / 2) * ‖z.2‖ ^ 2) := by
  rw [norm_stft_unitGaussian, ← Real.exp_add, mul_add]

/-- The Gaussian coefficient is integrable on phase space. -/
theorem integrable_stft_unitGaussian : Integrable (stft γ γ) := by
  have hb : 0 < ((π / 2 : ℝ) : ℂ).re := by simp [Real.pi_pos]
  have hg : Integrable fun x : E ↦ Real.exp (-(π / 2) * ‖x‖ ^ 2) := by
    simpa only [SchwartzMap.norm_gaussian_apply, ofReal_re] using
      ((SchwartzMap.gaussian (V := E) hb).integrable (μ := volume)).norm
  refine (integrable_norm_iff (continuous_stft γ γ).aestronglyMeasurable).1 ?_
  simp_rw [norm_stft_unitGaussian_eq_mul]
  rw [Measure.volume_eq_prod]
  exact hg.mul_prod hg

/-- The modulus of the Gaussian coefficient has integral `2^d` over phase space. -/
theorem integral_norm_stft_unitGaussian : ∫ z, ‖stft γ γ z‖ = 2 ^ finrank ℝ E := by
  simp_rw [norm_stft_unitGaussian_eq_mul]
  rw [Measure.volume_eq_prod, integral_prod_mul (fun x : E ↦ Real.exp (-(π / 2) * ‖x‖ ^ 2))
    (fun ω : E ↦ Real.exp (-(π / 2) * ‖ω‖ ^ 2)),
    GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    show π / (π / 2) = 2 by field_simp,
    ← Real.rpow_add (by norm_num), add_halves, Real.rpow_natCast]

end TauCeti.TimeFrequencyAnalysis
