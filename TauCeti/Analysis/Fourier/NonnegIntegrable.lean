/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Nonnegative Fourier transforms are integrable

Let `f : V → ℂ` be integrable on a finite-dimensional real inner product space, continuous at `0`,
and let its Fourier transform `𝓕 f ξ = ∫ e^{−2πi⟪x, ξ⟫} f(x) dx` be a nonnegative real number for
every `ξ` (the order of `ComplexOrder`). Then `𝓕 f` is integrable and `∫ 𝓕 f = f 0`; no
boundedness of `f` is needed. Consequently `𝓕⁻ (𝓕 f) x = f x` at every point `x` where `f` is
continuous.

The proof damps `𝓕 f` by the Gaussians `e^{−‖ξ‖²/c}`. Transforming back gives the convolution of
`f` with a Gaussian approximate identity (`TauCeti.fourierInv_fourier_mul_gaussian`), so the damped
inverse transforms converge to `f` at every continuity point (Mathlib's
`Real.tendsto_integral_gaussian_smul'`); at `0` the damped inverse transform is the integral of
the damped `𝓕 f`. Since `𝓕 f ≥ 0`, these integrals are the integrals of the norms, which increase
to `∫⁻ ‖𝓕 f‖ₑ` by monotone convergence; so that integral is finite, and dominated convergence gives
the value.

## Main results

* `TauCeti.tendsto_fourierInv_fourier_mul_gaussian`: Gaussian summability of the inverse Fourier
  integral at a continuity point.
* `TauCeti.tendsto_integral_fourier_mul_gaussian`: its value at `0`,
  `∫ 𝓕 f ξ · e^{−‖ξ‖²/c} dξ → f 0` as `c → ∞`.
* `TauCeti.integrable_fourier_of_nonneg`: a nonnegative transform is integrable, with
  `∫ 𝓕 f = f 0`.
* `TauCeti.fourierInv_fourier_eq_of_nonneg`: inversion at points of continuity.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Springer, 2014, Exercise 2.2.7, p. 117.
* B. Braams, `lean-SFIT`, file `SFIT/Fourier/L1.lean` (`integrable_fourier_of_nonneg`,
  `integral_fourier_eq_of_nonneg`), <https://github.com/bjbraams/lean-SFIT>: the proof is adapted
  from there.
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Module
open scoped Real FourierTransform ComplexOrder

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- **Gaussian summability** of the inverse Fourier integral: for integrable `f` continuous at
`v`, the inverse transforms of the Gaussian-damped transforms `𝓕 f ξ · e^{−‖ξ‖²/c}` tend to `f v`
as `c → ∞`. -/
theorem tendsto_fourierInv_fourier_mul_gaussian {f : V → ℂ} (hf : Integrable f) {v : V}
    (hv : ContinuousAt f v) :
    Tendsto (fun c : ℝ ↦ 𝓕⁻ (fun ξ ↦ 𝓕 f ξ * cexp ((-c⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) v) atTop
      (𝓝 (f v)) := by
  refine (Real.tendsto_integral_gaussian_smul' hf hv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  exact (fourierInv_fourier_mul_gaussian hf hc v).symm

/-- **Gaussian summability** of the integral of the Fourier transform: for integrable `f`
continuous at `0`, `∫ 𝓕 f ξ · e^{−‖ξ‖²/c} dξ` tends to `f 0` as `c → ∞`. -/
theorem tendsto_integral_fourier_mul_gaussian {f : V → ℂ} (hf : Integrable f)
    (h0 : ContinuousAt f 0) :
    Tendsto (fun c : ℝ ↦ ∫ ξ, 𝓕 f ξ * cexp ((-c⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 (f 0)) := by
  -- At `0` the inverse transform is the integral.
  refine (tendsto_fourierInv_fourier_mul_gaussian hf h0).congr fun c ↦ ?_
  simp [Real.fourierInv_eq]

/-- The Gaussian damping `e^{−‖ξ‖²/(n + 1)}` of a Fourier transform is integrable. -/
private theorem integrable_fourier_mul_gaussian (f : V → ℂ) (n : ℕ) :
    Integrable fun ξ : V ↦ 𝓕 f ξ * cexp ((-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  by_cases hf : ¬Integrable f
  · simp [Real.fourier_eq_zero_of_not_integrable hf]
  rw [not_not] at hf
  have hb : 0 < ((((n : ℝ) + 1)⁻¹ : ℝ) : ℂ).re := by
    rw [ofReal_re]
    positivity
  have hG := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb 0 (0 : V)
  refine (hG.bdd_mul hf.continuous_fourier.aestronglyMeasurable
    (ae_of_all _ fun ξ ↦ Real.norm_fourier_le_integral_norm f ξ)).congr
    (ae_of_all _ fun ξ ↦ ?_)
  simp only [inner_zero_left, ofReal_zero, mul_zero, add_zero]
  push_cast
  ring_nf

/-- **A nonnegative Fourier transform is integrable** (Grafakos, Exercise 2.2.7): if `f` is
integrable, continuous at `0`, and `𝓕 f ξ` is a nonnegative real number for every `ξ`, then `𝓕 f`
is integrable and `∫ 𝓕 f = f 0`. -/
theorem integrable_fourier_of_nonneg {f : V → ℂ} (hf : Integrable f) (h0 : ContinuousAt f 0)
    (hpos : ∀ ξ, 0 ≤ 𝓕 f ξ) : Integrable (𝓕 f) ∧ ∫ ξ, 𝓕 f ξ = f 0 := by
  set e : ℕ → V → ℝ := fun n ξ ↦ Real.exp (-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2)
  set g : ℕ → V → ℂ := fun n ξ ↦ 𝓕 f ξ * cexp ((-((n : ℝ) + 1)⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)
  have hre : ∀ ξ, 0 ≤ (𝓕 f ξ).re := fun ξ ↦ (nonneg_iff.1 (hpos ξ)).1
  have hg : ∀ n ξ, g n ξ = (((𝓕 f ξ).re * e n ξ : ℝ) : ℂ) := fun n ξ ↦ by
    simp only [g, e, ofReal_mul, ofReal_exp]
    rw [← eq_re_of_ofReal_le (hpos ξ)]
  have hnorm : ∀ n ξ, ‖g n ξ‖ = (𝓕 f ξ).re * e n ξ := fun n ξ ↦ by
    rw [hg, norm_real, Real.norm_of_nonneg (mul_nonneg (hre ξ) (Real.exp_pos _).le)]
  have hint := integrable_fourier_mul_gaussian f
  have hc : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have he : ∀ ξ, Tendsto (fun n ↦ e n ξ) atTop (𝓝 1) := fun ξ ↦ by
    have h := (tendsto_inv_atTop_zero.comp hc).neg.mul_const (‖ξ‖ ^ 2)
    rw [neg_zero, zero_mul] at h
    have h2 := (Real.continuous_exp.tendsto 0).comp h
    rw [Real.exp_zero] at h2
    exact h2.congr fun n ↦ by simp only [e, Function.comp_apply, neg_mul]
  have hgξ : ∀ ξ, Tendsto (fun n ↦ g n ξ) atTop (𝓝 (𝓕 f ξ)) := fun ξ ↦ by
    have h := (continuous_ofReal.tendsto _).comp ((he ξ).const_mul (𝓕 f ξ).re)
    rw [mul_one, ← eq_re_of_ofReal_le (hpos ξ)] at h
    exact h.congr fun n ↦ (hg n ξ).symm
  have hD : Tendsto (fun n : ℕ ↦ ∫ ξ, g n ξ) atTop (𝓝 (f 0)) :=
    (tendsto_integral_fourier_mul_gaussian hf h0).comp hc
  have hmono : ∀ ξ, Monotone fun n ↦ ‖g n ξ‖ₑ := fun ξ m n hmn ↦ by
    simp only [← ofReal_norm, hnorm, e]
    have := hre ξ
    gcongr
  have hlin := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hint n).aestronglyMeasurable.eNorm) (ae_of_all _ hmono)
    (ae_of_all _ fun ξ ↦ (hgξ ξ).eNorm)
  have hlin' : Tendsto (fun n ↦ ∫⁻ ξ, ‖g n ξ‖ₑ) atTop (𝓝 (ENNReal.ofReal (f 0).re)) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp
      ((continuous_re.tendsto _).comp hD)).congr fun n ↦ ?_
    rw [Function.comp_apply, Function.comp_apply,
      ← ofReal_integral_norm_eq_lintegral_eNorm (hint n)]
    congr 1
    simp only [hg]
    rw [integral_complex_ofReal, ofReal_re]
    exact integral_congr_ae (ae_of_all _ fun ξ ↦ (hnorm n ξ).symm)
  have hF : Integrable (𝓕 f) := ⟨hf.continuous_fourier.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, tendsto_nhds_unique hlin hlin']
    exact ENNReal.ofReal_lt_top⟩
  refine ⟨hF, tendsto_nhds_unique ?_ hD⟩
  refine tendsto_integral_of_dominated_convergence (fun ξ ↦ ‖𝓕 f ξ‖)
    (fun n ↦ (hint n).aestronglyMeasurable) hF.norm (fun n ↦ ae_of_all _ fun ξ ↦ ?_)
    (ae_of_all _ hgξ)
  rw [hnorm, ← re_eq_norm.2 (hpos ξ)]
  exact mul_le_of_le_one_right (hre ξ) (Real.exp_le_one_iff.2 (by
    rw [neg_mul, neg_nonpos]
    positivity))

/-- **Inversion under a nonnegative transform**: if `f` is integrable, continuous at `0` and at
`x`, and `𝓕 f ξ` is a nonnegative real number for every `ξ`, then `𝓕⁻ (𝓕 f) x = f x`. -/
theorem fourierInv_fourier_eq_of_nonneg {f : V → ℂ} (hf : Integrable f) (h0 : ContinuousAt f 0)
    (hpos : ∀ ξ, 0 ≤ 𝓕 f ξ) {x : V} (hx : ContinuousAt f x) : 𝓕⁻ (𝓕 f) x = f x :=
  hf.fourierInv_fourier_eq (integrable_fourier_of_nonneg hf h0 hpos).1 hx

end TauCeti
