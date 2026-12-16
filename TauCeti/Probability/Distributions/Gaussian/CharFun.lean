/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Bochner.CharFun.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Fourier inversion for the real Gaussian law

The characteristic function of the real Gaussian law `gaussianReal μ v` is
`t ↦ exp (i t μ - v t² / 2)` (Mathlib's `charFun_gaussianReal`). For a nonzero variance it is
integrable, and the Gaussian density is recovered from it by Fourier inversion:

`gaussianPDFReal μ v x = (2π)⁻¹ ∫ exp (-i t x) charFun (gaussianReal μ v) t dt`.

The identity also holds for `v = 0`, where both sides vanish: the density is the zero function by
Lean's conventions, and the integrand has modulus one, so it is not integrable. Fourier-analytic
proofs of local limit theorems compare an inversion integral of this shape with the one giving
local probabilities or densities of normalized sums.

## Main results

* `TauCeti.Probability.norm_charFun_gaussianReal`: the modulus of the characteristic function is
  `exp (-v t² / 2)`.
* `TauCeti.Probability.integrable_charFun_gaussianReal`: the characteristic function of a
  Gaussian law with nonzero variance is integrable.
* `TauCeti.Probability.gaussianPDFReal_eq_integral_cexp_mul_charFun`: the Gaussian density is the
  Fourier inversion integral of the characteristic function.
* `TauCeti.Probability.charFunDensity_gaussianReal`: the inversion density of a Gaussian law is
  its density.
* `TauCeti.Probability.abs_charFunDensity_sub_gaussianPDFReal_le`: the distance between the
  inversion density of a measure and the normal density is at most `(2π)⁻¹` times the `L¹`
  distance between their characteristic functions.
-/

public section

open MeasureTheory ProbabilityTheory Complex
open scoped NNReal Real

namespace TauCeti.Probability

/-- The modulus of the characteristic function of `gaussianReal μ v` at `t` is
`exp (-v t² / 2)`; it does not depend on the mean. -/
@[simp]
theorem norm_charFun_gaussianReal (μ : ℝ) (v : ℝ≥0) (t : ℝ) :
    ‖charFun (gaussianReal μ v) t‖ = Real.exp (-(v * t ^ 2 / 2)) := by
  rw [charFun_gaussianReal, Complex.norm_exp]
  congr 1
  simp [sub_eq_add_neg, ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div]

/-- The characteristic function of a real Gaussian law with nonzero variance is integrable. -/
theorem integrable_charFun_gaussianReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (charFun (gaussianReal μ v)) := by
  refine (integrable_exp_neg_mul_sq (b := v / 2) (by positivity)).mono'
    stronglyMeasurable_charFun.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  rw [norm_charFun_gaussianReal]
  refine le_of_eq (congrArg Real.exp ?_)
  ring

/-- **Fourier inversion for the Gaussian law.** The density of `gaussianReal μ v` at `x` is
`(2π)⁻¹ ∫ exp (-i t x) φ(t) dt`, with `φ` the characteristic function. For `v = 0` both sides
are `0`. -/
theorem gaussianPDFReal_eq_integral_cexp_mul_charFun (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    (gaussianPDFReal μ v x : ℂ) =
      (2 * π : ℂ)⁻¹ * ∫ t : ℝ, cexp (-(t * x * I)) * charFun (gaussianReal μ v) t := by
  simp_rw [charFun_gaussianReal]
  rcases eq_or_ne v 0 with rfl | hv
  · -- The integrand has modulus one, so it is not integrable on the line.
    have hint : ¬ Integrable fun t : ℝ ↦ cexp (-(t * x * I)) * cexp (t * μ * I) := fun h ↦ by
      have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) := by
        simpa [← Complex.exp_add, Complex.norm_exp] using h.norm
      have := ((integrable_const_iff.1 h1).resolve_left one_ne_zero).measure_univ_lt_top
      simp at this
    simp [integral_undef hint]
  have hv' : (0 : ℝ) < v := by positivity
  have hb : 0 < ((v / 2 : ℝ) : ℂ).re := by simpa using hv'
  have hfun : (fun t : ℝ ↦ cexp (-(t * x * I)) * cexp (t * μ * I - v * t ^ 2 / 2)) =
      fun t : ℝ ↦ cexp (I * (μ - x : ℂ) * t) * cexp (-((v / 2 : ℝ) : ℂ) * t ^ 2) := by
    ext t
    rw [← Complex.exp_add, ← Complex.exp_add]
    push_cast
    ring_nf
  have hpow : ((π : ℂ) / ((v / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√(2 * π / v) : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, ← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    field_simp
  rw [hfun, fourierIntegral_gaussian hb, hpow, gaussianPDFReal, Real.sqrt_div' _ hv'.le]
  have hs : (√(2 * π) : ℂ) ^ 2 = 2 * π := by
    norm_cast
    exact Real.sq_sqrt (by positivity)
  have hs₀ : (√(2 * π) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by positivity)).ne'
  have hv₀ : (√v : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hv').ne'
  rw [Real.sqrt_mul (by positivity), ← hs]
  push_cast
  field_simp
  ring_nf

/-- The inversion density of a real Gaussian law is its density. For `v = 0` both sides are
`0`. -/
theorem charFunDensity_gaussianReal (m : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).charFunDensity = gaussianPDFReal m v := by
  funext x
  have h := congrArg Complex.re (gaussianPDFReal_eq_integral_cexp_mul_charFun m v x)
  have h2π : (2 * π : ℂ)⁻¹ = (((2 * π)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.ofReal_re, h2π, Complex.re_ofReal_mul] at h
  rw [Measure.charFunDensity_def, h]

/-- The distance between the inversion density of a finite measure with integrable characteristic
function and the normal density is at most `(2π)⁻¹` times the `L¹` distance between their
characteristic functions. -/
theorem abs_charFunDensity_sub_gaussianPDFReal_le {μ : Measure ℝ}
    (hμ : Integrable (charFun μ)) {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    |μ.charFunDensity x - gaussianPDFReal m v x| ≤
      (2 * π)⁻¹ * ∫ t, ‖charFun μ t - charFun (gaussianReal m v) t‖ := by
  rw [← charFunDensity_gaussianReal]
  exact Measure.abs_charFunDensity_sub_le hμ (integrable_charFun_gaussianReal m hv) x

end TauCeti.Probability
