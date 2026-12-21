/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Fourier.Inversion
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Integrable functions with nonnegative Fourier transform

Let `f : V → ℂ` be integrable on a finite-dimensional real inner product space and continuous at
the origin. If its Fourier transform `𝓕 f` is a nonnegative real at every frequency, then `𝓕 f` is
integrable and `∫ 𝓕 f = f 0`. Without the sign condition this fails: the transform of the
indicator of `[-1, 1]` is `sin (2πξ) / (πξ)`, which is not integrable. Without continuity at `0`
the value `f 0` can be changed without changing `𝓕 f`.

Integrability of `𝓕 f` is what Fourier inversion requires, so `f` is then recovered from `𝓕 f` at
every point where it is continuous. This applies, for example, to autocorrelations
`x ↦ ∫ g (x + y) * conj (g y) dy`, whose transforms are `‖𝓕 g‖²`, and to explicit pairs whose
transforms are visibly nonnegative, such as the triangle function with transform `sinc² (πξ)`.

The integrals `∫ 𝓕 f(ξ) e^{−‖ξ‖²/c} dξ` are the values at `0` of Gaussian regularizations of `f`,
so they tend to `f 0` as `c → ∞` (`TauCeti.tendsto_fourierInv_fourier_mul_gaussian`). For a
nonnegative transform they are also the `L¹` norms of the damped transforms, so Fatou's lemma
bounds `∫ ‖𝓕 f‖` by `(f 0).re`, and dominated convergence then identifies `∫ 𝓕 f`.

## Main results

* `TauCeti.integrable_fourier_of_nonneg`: a nonnegative Fourier transform of a function
  continuous at `0` is integrable (for non-integrable `f`, `𝓕 f = 0`).
* `MeasureTheory.Integrable.integral_fourier_of_nonneg`: for integrable `f`, its integral is
  `f 0`.
* `MeasureTheory.Integrable.fourierInv_fourier_eq_of_nonneg`: under the same hypotheses,
  `𝓕⁻ (𝓕 f) x = f x` at every point `x` of continuity of `f`.

## References

* L. Grafakos, *Classical Fourier Analysis*, 3rd ed., Graduate Texts in Mathematics 249,
  Springer, 2014, Exercise 2.2.7, p. 117.
-/

public section

open Complex Filter MeasureTheory Topology
open scoped ComplexOrder FourierTransform

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {f : V → ℂ}

namespace TauCeti

/-- The Gaussian-damped integrals `∫ 𝓕 f(ξ) e^{−‖ξ‖²/c} dξ` tend to `f 0` as `c → ∞`. -/
private theorem tendsto_integral_fourier_mul_cexp (hf : Integrable f) (h0 : ContinuousAt f 0) :
    Tendsto (fun c : ℝ ↦ ∫ ξ, 𝓕 f ξ * cexp ((-c⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 (f 0)) := by
  simpa only [Real.fourierInv_apply_zero] using
    tendsto_fourierInv_fourier_mul_gaussian hf h0

/-- Damping `𝓕 f` by the Gaussian factor `e^{−‖ξ‖²/c}` disappears as `c → ∞`. -/
private theorem tendsto_fourier_mul_cexp (ξ : V) :
    Tendsto (fun c : ℝ ↦ 𝓕 f ξ * cexp ((-c⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 (𝓕 f ξ)) := by
  simpa [neg_mul] using tendsto_const_nhds.mul
    ((tendsto_cexp_neg_mul_sq_norm ξ).comp tendsto_inv_atTop_zero)

/-- **A nonnegative Fourier transform is integrable.** If `f : V → ℂ` is continuous at `0` and
`𝓕 f ξ` is a nonnegative real for every `ξ`, then `𝓕 f` is integrable. (For non-integrable `f`,
`𝓕 f = 0`.) -/
theorem integrable_fourier_of_nonneg (h0 : ContinuousAt f 0) (hpos : ∀ ξ, 0 ≤ 𝓕 f ξ) :
    Integrable (𝓕 f) := by
  by_cases hf : ¬Integrable f
  · simp [Real.fourier_eq_zero_of_not_integrable hf]
  rw [not_not] at hf
  -- Each damped transform is a nonnegative real, so its norm is its real part.
  have hnorm (c : ℝ) (ξ : V) : ‖𝓕 f ξ * cexp ((-c⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ =
      (𝓕 f ξ * cexp ((-c⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)).re := by
    have hξ : 𝓕 f ξ = ((𝓕 f ξ).re : ℂ) := eq_re_of_ofReal_le (r := 0) (by simpa using hpos ξ)
    have hre : 0 ≤ (𝓕 f ξ).re := (nonneg_iff.mp (hpos ξ)).1
    rw [hξ, ← ofReal_exp, ← ofReal_mul, norm_real, ofReal_re,
      Real.norm_of_nonneg (by positivity)]
  -- So for `c > 0` its lower `L¹` integral is the real part of its integral, which tends to
  -- `(f 0).re`.
  have hlim : Tendsto (fun c : ℝ ↦ ∫⁻ ξ, ‖𝓕 f ξ * cexp ((-c⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ₑ) atTop
      (𝓝 (ENNReal.ofReal (f 0).re)) := by
    refine (ENNReal.tendsto_ofReal ((continuous_re.tendsto _).comp
      (tendsto_integral_fourier_mul_cexp hf h0))).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with c hc
    have hint := integrable_fourier_mul_gaussian f hc
    rw [Function.comp_apply, ← ofReal_integral_norm_eq_lintegral_eNorm hint,
      integral_congr_ae (ae_of_all _ (hnorm c))]
    exact congrArg ENNReal.ofReal (integral_re hint).symm
  -- Fatou's lemma bounds the lower integral of `‖𝓕 f‖ₑ` by the limit in `hlim`.
  have hfatou : ∫⁻ ξ, ‖𝓕 f ξ‖ₑ ≤ ENNReal.ofReal (f 0).re := by
    calc ∫⁻ ξ, ‖𝓕 f ξ‖ₑ
        = ∫⁻ ξ, liminf (fun c : ℝ ↦ ‖𝓕 f ξ * cexp ((-c⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ₑ) atTop :=
          lintegral_congr fun ξ ↦ (tendsto_fourier_mul_cexp ξ).eNorm.liminf_eq.symm
      _ ≤ liminf (fun c : ℝ ↦ ∫⁻ ξ, ‖𝓕 f ξ * cexp ((-c⁻¹ * ‖ξ‖ ^ 2 : ℝ) : ℂ)‖ₑ) atTop :=
          lintegral_liminf_le fun c ↦ (hf.continuous_fourier.mul (by fun_prop)).measurable.eNorm
      _ = ENNReal.ofReal (f 0).re := hlim.liminf_eq
  exact ⟨hf.continuous_fourier.aestronglyMeasurable, hfatou.trans_lt ENNReal.ofReal_lt_top⟩

end TauCeti

namespace MeasureTheory.Integrable

/-- **The integral of a nonnegative Fourier transform.** If `f : V → ℂ` is integrable and
continuous at `0`, and `𝓕 f ξ` is a nonnegative real for every `ξ`, then `∫ 𝓕 f = f 0`. -/
theorem integral_fourier_of_nonneg (hf : Integrable f) (h0 : ContinuousAt f 0)
    (hpos : ∀ ξ, 0 ≤ 𝓕 f ξ) : ∫ ξ, 𝓕 f ξ = f 0 := by
  refine tendsto_nhds_unique ?_ (TauCeti.tendsto_integral_fourier_mul_cexp hf h0)
  refine tendsto_integral_filter_of_dominated_convergence (fun ξ ↦ ‖𝓕 f ξ‖)
    (Eventually.of_forall fun c ↦
      (hf.continuous_fourier.mul (by fun_prop)).aestronglyMeasurable) ?_
    (TauCeti.integrable_fourier_of_nonneg h0 hpos).norm
    (ae_of_all _ fun ξ ↦ TauCeti.tendsto_fourier_mul_cexp ξ)
  filter_upwards [eventually_ge_atTop 0] with c hc
  refine ae_of_all _ fun ξ ↦ ?_
  rw [norm_mul, norm_exp_ofReal]
  refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  rw [neg_mul, neg_nonpos]
  positivity

/-- **Fourier inversion under a nonnegative transform.** If `f : V → ℂ` is integrable and
continuous at `0`, and `𝓕 f ξ` is a nonnegative real for every `ξ`, then `𝓕⁻ (𝓕 f) x = f x` at
every point `x` where `f` is continuous. -/
theorem fourierInv_fourier_eq_of_nonneg (hf : Integrable f) (h0 : ContinuousAt f 0)
    (hpos : ∀ ξ, 0 ≤ 𝓕 f ξ) {x : V} (hx : ContinuousAt f x) : 𝓕⁻ (𝓕 f) x = f x :=
  hf.fourierInv_fourier_eq (TauCeti.integrable_fourier_of_nonneg h0 hpos) hx

end MeasureTheory.Integrable
