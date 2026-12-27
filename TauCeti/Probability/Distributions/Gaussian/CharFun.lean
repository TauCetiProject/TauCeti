/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.ODE.ExpQuadratic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import TauCeti.Topology.UniformSpace.UniformConvergence.Rate

/-!
# The characteristic function of the real Gaussian law

The characteristic function of the real Gaussian law `gaussianReal μ v` is
`t ↦ exp (i t μ - v t² / 2)` (Mathlib's `charFun_gaussianReal`). For a nonzero variance it is
integrable, and the Gaussian density is recovered from it by Fourier inversion:

`gaussianPDFReal μ v x = (2π)⁻¹ ∫ exp (-i t x) charFun (gaussianReal μ v) t dt`.

The identity also holds for `v = 0`, where both sides vanish: the density is the zero function by
Lean's conventions, and the integrand has modulus one, so it is not integrable. Fourier-analytic
proofs of local limit theorems compare an inversion integral of this shape with the one giving
local probabilities or densities of normalized sums.

Conversely, a law with a second moment is normal as soon as its characteristic function `φ`
satisfies `φ'' φ - φ' ^ 2 = c φ ^ 2` wherever `φ ≠ 0`, that is, as soon as `log φ` has second
derivative `c` away from the zeros of `φ`. Characterizations of the normal law, such as the one by
the independence of the sample mean and the sum of squared deviations, reduce to this differential
equation.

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
* `TauCeti.Probability.tendstoUniformly_gaussianPDFReal`: the Gaussian densities depend
  continuously, uniformly on the line, on the mean and the nonzero variance.
* `TauCeti.Probability.eq_gaussianReal_of_deriv_charFun`: a law on `ℝ` with a second moment whose
  characteristic function `φ` satisfies `φ'' φ - φ' ^ 2 = c φ ^ 2` wherever `φ ≠ 0` is the normal
  law with its own mean and variance. The proof solves the differential equation with
  `TauCeti.eq_cexp_of_mul_sub_sq_eq_mul_sq`.
-/

public section

open MeasureTheory ProbabilityTheory Complex Filter
open scoped ENNReal NNReal Real Topology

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

/-- The Gaussian density of mean `m` and variance `v` tends to that of mean `m₀` and variance
`v₀ ≠ 0`, uniformly on the line, as `(m, v)` tends to `(m₀, v₀)`. This fails at `v₀ = 0`, where the
limit is the zero function while the maximum of the density tends to infinity as `v → 0` with
`v ≠ 0`. -/
theorem tendstoUniformly_gaussianPDFReal {m₀ : ℝ} {v₀ : ℝ≥0} (hv₀ : v₀ ≠ 0) :
    TendstoUniformly (fun p : ℝ × ℝ≥0 ↦ gaussianPDFReal p.1 p.2) (gaussianPDFReal m₀ v₀)
      (𝓝 (m₀, v₀)) := by
  -- The distance is at most the `L¹` distance of the characteristic functions, which tends to `0`
  -- by dominated convergence: near `v₀` they are dominated by that of `N(0, v₀ / 2)`.
  have hhalf : v₀ / 2 < v₀ := NNReal.half_lt_self hv₀
  have hev : ∀ᶠ p : ℝ × ℝ≥0 in 𝓝 (m₀, v₀), v₀ / 2 < p.2 :=
    continuous_snd.continuousAt.eventually_const_lt hhalf
  have hlim : Tendsto (fun p : ℝ × ℝ≥0 ↦ ∫ t, ‖charFun (gaussianReal p.1 p.2) t -
      charFun (gaussianReal m₀ v₀) t‖) (𝓝 (m₀, v₀)) (𝓝 0) := by
    rw [← integral_zero ℝ ℝ (μ := volume)]
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ 2 * ‖charFun (gaussianReal 0 (v₀ / 2)) t‖) (.of_forall fun p ↦ ?_) ?_
      ((integrable_charFun_gaussianReal 0 (by simpa using hv₀)).norm.const_mul 2)
      (.of_forall fun t ↦ ?_)
    · exact (stronglyMeasurable_charFun.sub stronglyMeasurable_charFun).norm.aestronglyMeasurable
    · filter_upwards [hev] with p hp
      refine .of_forall fun t ↦ ?_
      have hle {w : ℝ≥0} (n : ℝ) (hw : v₀ / 2 ≤ w) :
          ‖charFun (gaussianReal n w) t‖ ≤ ‖charFun (gaussianReal 0 (v₀ / 2)) t‖ := by
        rw [norm_charFun_gaussianReal, norm_charFun_gaussianReal]
        gcongr
      rw [norm_norm, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hle _ hp.le) (hle _ hhalf.le))
    · have h : Continuous fun p : ℝ × ℝ≥0 ↦ charFun (gaussianReal p.1 p.2) t := by
        simp only [charFun_gaussianReal]
        fun_prop
      simpa using ((h.sub (continuous_const (y := charFun (gaussianReal m₀ v₀) t))).norm).tendsto
        (m₀, v₀)
  have hlim' := hlim.const_mul (2 * π)⁻¹
  rw [mul_zero] at hlim'
  refine tendstoUniformly_of_eventually_norm_sub_le hlim' (hev.mono fun p hp x ↦ ?_)
  rw [Real.norm_eq_abs, ← charFunDensity_gaussianReal p.1]
  exact abs_charFunDensity_sub_gaussianPDFReal_le (integrable_charFun_gaussianReal _ hp.ne_bot)
    hv₀ x

/-- If the characteristic function `φ` of a probability measure `μ` on `ℝ` with a second moment
satisfies `φ'' φ - φ' ^ 2 = c φ ^ 2` wherever `φ ≠ 0`, then `μ` is the normal law with the mean
and the variance of `μ`. -/
theorem eq_gaussianReal_of_deriv_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : MemLp id 2 μ) {c : ℂ}
    (h : ∀ t, charFun μ t ≠ 0 → deriv (deriv (charFun μ)) t * charFun μ t -
      deriv (charFun μ) t ^ 2 = c * charFun μ t ^ 2) :
    μ = gaussianReal (∫ x, x ∂μ) (variance id μ).toNNReal := by
  have hμ2 : MemLp id ((2 : ℕ) : ℝ≥0∞) μ := by simpa using hμ
  have hφd : ContDiff ℝ 2 (charFun μ) := contDiff_charFun hμ2
  have hd1 : deriv (charFun μ) 0 = I * (∫ x, x ∂μ : ℝ) := by
    rw [(hasDerivAt_charFun_zero (hμ.integrable one_le_two)).deriv]
  have hd2 : deriv (deriv (charFun μ)) 0 = -(∫ x, x ^ 2 ∂μ : ℝ) := by
    rw [deriv_deriv_charFun hμ]
    simp
    norm_cast
  have hφ0 : charFun μ 0 = 1 := by simp [charFun_zero]
  have hc : c = -(variance id μ : ℂ) := by
    have h0 := h 0 (by rw [hφ0]; exact one_ne_zero)
    rw [hφ0, hd1, hd2] at h0
    rw [variance_eq_sub hμ]
    simp only [Pi.pow_apply, id_eq] at h0 ⊢
    push_cast
    linear_combination -h0 - ((∫ x, x ∂μ : ℝ) : ℂ) ^ 2 * I_sq
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hdf' : ∀ t, HasDerivAt (deriv (charFun μ)) (deriv (deriv (charFun μ)) t) t := by
    have h' := hφd.differentiable_iteratedDeriv 1 (by norm_num)
    rw [iteratedDeriv_one] at h'
    exact fun t ↦ (h' t).hasDerivAt
  rw [eq_cexp_of_mul_sub_sq_eq_mul_sq (fun t ↦ (hφd.differentiable (by norm_num) t).hasDerivAt)
    hdf' h hφ0 hd1 t, charFun_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _), hc]
  congr 1
  ring

end TauCeti.Probability
