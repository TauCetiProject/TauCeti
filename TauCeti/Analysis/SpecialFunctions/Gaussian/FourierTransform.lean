/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import TauCeti.Analysis.SpecialFunctions.Gaussian.Covariance
import TauCeti.Analysis.Fourier.Continuous

/-!
# Fourier transforms of Gaussians

On a finite-dimensional real inner product space `E` of dimension `n`, the Gaussian
`x ↦ exp (π i τ ‖x‖²)` with `0 < im τ` is the case `b = -π i τ` of the Gaussian
`x ↦ exp (-b ‖x‖²)`, `0 < re b`, whose Fourier transform Mathlib's
`fourier_gaussian_innerProductSpace` computes, and which is a Schwartz function
(`SchwartzMap.gaussian`). Summed over a lattice, these Gaussians give its theta series. In the
shape used for the inversion law of theta series,

`𝓕 (x ↦ exp (π i τ ‖x‖²)) y = (τ / i) ^ (-n / 2) * exp (π i (-1 / τ) ‖y‖²)`,

with the complex power `cpow`, and for even `n = 2k` the factor is the integer power
`((-i) ^ k * τ ^ k)⁻¹`.

Damping the Fourier transform of an integrable `f` by the Gaussian `e^{−‖w‖²/c}`, `c > 0`, and
transforming back gives the convolution of `f` with the Gaussian `(π c)^{n/2} e^{−π² c ‖v‖²}`.
As `c → ∞` these convolutions converge to `f` at its points of continuity, by Mathlib's
`Real.tendsto_integral_gaussian_smul'`.

The Gaussian covariance `ρ exp (-(‖x‖ / α)²)` (`TauCeti.gaussianCovariance`) has, for `α > 0`, the
Fourier transform `ρ (√π α)^n exp (-(π α ‖ξ‖)²)`; when `ρ ≥ 0` this is the spectral density of the
covariance.

## Main declarations

* `TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul`: the Fourier transform of
  `x ↦ exp (π i τ ‖x‖²)`, with the factor `(τ / i) ^ (-n / 2)`.
* `TauCeti.fourier_cexp_pi_mul_I_mul_norm_sq_mul_of_finrank_eq`: the same in even rank `2k`, with
  the factor `((-i) ^ k * τ ^ k)⁻¹`.
* `TauCeti.fourierInv_fourier_mul_gaussian`: Gaussian damping on the Fourier side is convolution
  with a Gaussian.
* `TauCeti.fourier_gaussianCovariance`: the Fourier transform of the Gaussian covariance
  `ρ exp (-(‖x‖ / α)²)`, `α > 0`, is `ρ (√π α)^n exp (-(π α ‖ξ‖)²)`.

The damping identity and its proof follow `MSSS/RandomFields/SpaceTime.lean` of B. Braams,
`lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>).

## References

* J.-P. Serre, *A Course in Arithmetic*, Ch. VII §6.
* F. Lavancier, J. Møller and E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. Ser. B 77 (2015), 853–877, Table 2, p. 863 (the Gaussian covariance
  and its spectral density).
-/

public section

open Complex Module MeasureTheory
open scoped Real FourierTransform RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace TauCeti

/-- **The Fourier transform of the Gaussian `x ↦ exp (π i τ ‖x‖²)`**: for `0 < im τ` and
`n = finrank ℝ E`,
`𝓕 (x ↦ exp (π i τ ‖x‖²)) y = (τ / i) ^ (-n / 2) * exp (π i (-1 / τ) ‖y‖²)`,
with the principal branch of the complex power; `τ / i` lies in the right half-plane. -/
theorem fourier_cexp_pi_mul_I_mul_norm_sq_mul {τ : ℂ} (hτ : 0 < τ.im) (y : E) :
    𝓕 (fun x : E ↦ cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ)) y =
      (τ / I) ^ (-(finrank ℝ E : ℂ) / 2) * cexp (π * I * (‖y‖ ^ 2 : ℝ) * (-1 / τ)) := by
  have hb : 0 < (-(π * I * τ)).re := by simpa using mul_pos Real.pi_pos hτ
  have hτ₀ : τ ≠ 0 := by rintro rfl; simp at hτ
  have hfun : (fun x : E ↦ cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ)) =
      fun x : E ↦ cexp (-(-(π * I * τ)) * ‖x‖ ^ 2) := by
    ext x
    push_cast
    ring_nf
  -- `τ / i` has positive real part, so it is off the branch cut of `cpow`.
  have harg : (τ / I).arg ≠ π := by
    rw [Ne, arg_eq_pi_iff, not_and_or, not_lt]
    left
    simpa [div_I] using hτ.le
  have hpow : π / -(π * I * τ) = (τ / I)⁻¹ := by
    field_simp
    ring_nf
    simp [I_sq]
  rw [hfun, fourier_gaussian_innerProductSpace hb, hpow, inv_cpow _ _ harg, neg_div, cpow_neg]
  congr 2
  field_simp
  ring_nf
  simp [I_sq]

/-- **The Fourier transform of the Gaussian `x ↦ exp (π i τ ‖x‖²)` in even rank**: if
`finrank ℝ E = 2 * k` and `0 < im τ`, then
`𝓕 (x ↦ exp (π i τ ‖x‖²)) y = ((-i) ^ k * τ ^ k)⁻¹ * exp (π i (-1 / τ) ‖y‖²)`. -/
theorem fourier_cexp_pi_mul_I_mul_norm_sq_mul_of_finrank_eq {k : ℕ}
    (hk : finrank ℝ E = 2 * k) {τ : ℂ} (hτ : 0 < τ.im) (y : E) :
    𝓕 (fun x : E ↦ cexp (π * I * (‖x‖ ^ 2 : ℝ) * τ)) y =
      ((-I) ^ k * τ ^ k)⁻¹ * cexp (π * I * (‖y‖ ^ 2 : ℝ) * (-1 / τ)) := by
  have hexp : -(finrank ℝ E : ℂ) / 2 = -(k : ℂ) := by
    rw [hk]
    push_cast
    ring
  rw [fourier_cexp_pi_mul_I_mul_norm_sq_mul hτ, hexp, cpow_neg, cpow_natCast, ← mul_pow, div_I]
  congr 2
  ring

/-- **Gaussian damping on the Fourier side**: for integrable `f` and `c > 0`, the inverse Fourier
transform of `w ↦ 𝓕 f w · e^{−‖w‖²/c}` is the convolution of `f` with the Gaussian
`(π c)^{n/2} e^{−π² c ‖v‖²}`, where `n = finrank ℝ E`. -/
theorem fourierInv_fourier_mul_gaussian {f : E → ℂ} (hf : Integrable f) {c : ℝ} (hc : 0 < c)
    (v : E) :
    𝓕⁻ (fun w ↦ 𝓕 f w * cexp ((-c⁻¹ * ‖w‖ ^ 2 : ℝ) : ℂ)) v =
      ∫ w : E, ((π * c : ℂ) ^ (finrank ℝ E / 2 : ℂ) * cexp (-π ^ 2 * c * ‖v - w‖ ^ 2)) • f w := by
  have hb : 0 < ((c⁻¹ : ℝ) : ℂ).re := by simpa only [ofReal_re] using inv_pos.mpr hc
  let g (w : E) := cexp (-(c⁻¹ : ℝ) * ‖w‖ ^ 2 + 2 * π * I * ⟪v, w⟫)
  have hg : Integrable g := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb _ _
  calc
    _ = ∫ w, g w * 𝓕 f w := by
      rw [Real.fourierInv_eq']
      congr 1
      funext w
      simp only [g, smul_eq_mul, exp_add, real_inner_comm w v]
      push_cast
      ring_nf
    _ = ∫ w, 𝓕 g w * f w := by
      have hL : Continuous fun p : E × E ↦ (innerₗ E) p.1 p.2 := by
        simp only [innerₗ_apply_apply]
        fun_prop
      have h := (VectorFourier.integral_fourierIntegral_smul_eq_flip
        Real.continuous_fourierChar hL hg hf).symm
      rw [flip_innerₗ] at h
      exact h
    _ = _ := by
      apply integral_congr_ae <| ae_of_all _ fun w ↦ ?_
      simp only [g, smul_eq_mul]
      rw [fourier_gaussian_innerProductSpace' hb]
      simp only [ofReal_inv, div_inv_eq_mul, neg_mul]
      ring_nf

/-- **The Fourier transform of the Gaussian covariance**: for `α > 0`, the Fourier transform of
the Gaussian covariance `ρ exp (-(‖x‖ / α)²)` on a real inner product space of dimension `n` is
`ρ (√π α)^n exp (-(π α ‖ξ‖)²)`; for `ρ ≥ 0` this is the Gaussian spectral density. -/
theorem fourier_gaussianCovariance (ρ : ℝ) {α : ℝ} (hα : 0 < α) (ξ : E) :
    𝓕 (gaussianCovariance ρ α : E → ℂ) ξ =
      ρ * (√π * α) ^ finrank ℝ E * Real.exp (-(π * α * ‖ξ‖) ^ 2) := by
  set b : ℝ := α⁻¹ ^ 2
  have hb : 0 < (b : ℂ).re := by
    rw [ofReal_re]
    positivity
  -- The Gaussian covariance is `ρ` times Mathlib's Gaussian `exp (-b ‖x‖²)`, `b = α⁻²`.
  have hfun : gaussianCovariance ρ α = (ρ : ℂ) • fun v : E ↦ cexp (-b * ‖v‖ ^ 2) := by
    funext v
    rw [gaussianCovariance_def, ofReal_exp, Pi.smul_apply, smul_eq_mul]
    congr 2
    push_cast [b]
    ring
  -- `(π / b) ^ (n / 2) = (√π α) ^ n`, as complex and real powers of a positive real.
  have hpow : ((π : ℂ) / b) ^ (finrank ℝ E / 2 : ℂ) =
      ((√π * α) ^ finrank ℝ E : ℝ) := by
    have hπb : (π : ℂ) / b = ((√π * α) ^ 2 : ℝ) := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      push_cast [b]
      field_simp
    have hd : (finrank ℝ E / 2 : ℂ) = ((finrank ℝ E / 2 : ℝ) : ℂ) := by simp
    rw [hπb, hd, ← ofReal_cpow (by positivity),
      Real.rpow_div_two_eq_sqrt _ (by positivity), Real.sqrt_sq (by positivity),
      Real.rpow_natCast]
  rw [hfun, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul,
    fourier_gaussian_innerProductSpace hb, hpow, ofReal_exp, mul_assoc]
  push_cast
  congr 3
  push_cast [b]
  field_simp

end TauCeti
