/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import TauCeti.Probability.StationaryProcess.Periodogram
import TauCeti.Analysis.Bochner.CharFun.Inversion
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.SpecialFunctions.Hat
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Integral.DominatedConvergence

/-!
# The Wiener–Khinchin theorem

Let `X : ℝ → E` be a stationary family in a complex Hilbert space, continuous at `0`, with
autocovariance `C(τ) = ⟪X 0, X τ⟫` and spectral measure `μ`. The periodogram
`T⁻¹ ‖∫₀ᵀ exp (-2πiξt) X t dt‖²` estimates the distribution of the power of `X` over the
frequencies `ξ`, and the **Wiener–Khinchin theorem** says that it converges to `μ` as `T` grows.

* With no further hypothesis, the periodogram converges weakly to `μ` as `T → ∞`
  (`TauCeti.IsInnerStationary.tendsto_integral_mul_periodogram` for test functions,
  `TauCeti.IsInnerStationary.tendsto_withDensity_periodogram` in the space of finite measures).
  Atoms of `μ` are allowed, so pointwise convergence cannot be expected here: at an atom the
  periodogram grows like `T`. Completeness of `E` is needed
  (`TauCeti.IsInnerStationary.not_forall_tendsto_integral_mul_periodogram`).
* If `C` is integrable, `μ` has the density `𝓕 C`, which is real, nonnegative and integrable
  (`TauCeti.IsInnerStationary.spectralMeasure_eq_withDensity_fourier`), and the periodogram
  converges to `𝓕 C ξ` at every frequency `ξ` (`TauCeti.IsInnerStationary.tendsto_periodogram`).

The weak limit holds because the periodogram is `μ` smoothed by the Fejér kernel, an approximate
identity. For the pointwise limit, the periodogram is the Fourier transform of `C` damped by the
triangle `max 0 (1 - |τ| / T)`, which increases to `1`.

Frequencies are ordinary frequencies, in cycles per unit of time. In angular frequency `ω = 2πξ` the
density is `(2π)⁻¹ ∫ C(τ) exp (-iωτ) dτ`.

## References

* G. Lindgren, *Lectures on Stationary Stochastic Processes*, lecture notes, Lund University,
  2006, Theorem 4:3, pp. 83–86 (the periodogram densities) and Theorem 4:4(b), p. 86 (the spectral
  density).
* B. Hajek, *Random Processes for Engineers*, Cambridge University Press, 2015, §8.2.
-/

public section

open Complex Filter MeasureTheory Real
open scoped BoundedContinuousFunction FourierTransform Topology

namespace TauCeti

open HigherPoleTauberian

namespace IsInnerStationary

/-! ### The spectral density -/

section Density

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E] {X : ℝ → E}

/-- The inverse transform of the time-reversed autocovariance, the function that Bochner's theorem
is applied to, is the transform of the autocovariance. -/
private theorem fourierInv_autocov_neg (X : ℝ → E) :
    𝓕⁻ (fun τ ↦ autocov X (-τ)) = 𝓕 (autocov X) := by
  simp [Real.fourierInv_eq_fourier_comp_neg]

/-- The Fourier transform of the autocovariance of a stationary family is real. -/
theorem fourier_autocov_eq_re (hX : IsInnerStationary ℂ X) (ξ : ℝ) :
    𝓕 (autocov X) ξ = ((𝓕 (autocov X) ξ).re : ℂ) := by
  rw [← fourierInv_autocov_neg]
  exact fourierInv_eq_re_of_posSemidef _ hX.isPositiveDefiniteSub_autocov_neg.posSemidef ξ

/-- The Fourier transform of the autocovariance of a stationary family continuous at `0` is
nonnegative. -/
theorem fourier_autocov_re_nonneg (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) (ξ : ℝ) :
    0 ≤ (𝓕 (autocov X) ξ).re := by
  rw [← fourierInv_autocov_neg]
  exact fourierInv_re_nonneg_of_posSemidef _ hX.isPositiveDefiniteSub_autocov_neg.posSemidef
    (hX.continuous_autocov_neg hc) ξ

/-- The Fourier transform of the autocovariance of a stationary family continuous at `0` is
integrable. -/
theorem integrable_fourier_autocov (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) :
    Integrable (𝓕 (autocov X)) := by
  rw [← fourierInv_autocov_neg]
  exact integrable_fourierInv_of_posSemidef _ hX.isPositiveDefiniteSub_autocov_neg.posSemidef
    (hX.continuous_autocov_neg hc)

/-- **The spectral density.** If the autocovariance `C` of a stationary family continuous at `0` is
integrable, the spectral measure has the density `𝓕 C`, a real and nonnegative function by
`TauCeti.IsInnerStationary.fourier_autocov_eq_re` and
`TauCeti.IsInnerStationary.fourier_autocov_re_nonneg`. -/
theorem spectralMeasure_eq_withDensity_fourier (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (hC : Integrable (autocov X)) :
    spectralMeasure X = volume.withDensity fun ξ ↦ ENNReal.ofReal (𝓕 (autocov X) ξ).re := by
  have hchar (v : ℝ) : charFun (spectralMeasure X) ((-2 * π) • v) = autocov X (-v) := by
    rw [← hX.charFun_spectralMeasure hc, smul_eq_mul]
    congr 1
    ring
  have hint : Integrable (charFun (spectralMeasure X)) := by
    rw [← integrable_comp_smul_iff volume _ neg_two_pi_ne_zero]
    simpa only [hchar] using hC.comp_neg
  simpa only [hchar, fourierInv_autocov_neg] using
    Measure.eq_withDensity_re_fourierInv_charFun hint

end Density

/-! ### Convergence of the periodogram -/

section Periodogram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {X : ℝ → E}

/-- **The Wiener–Khinchin theorem, weak form.** For a stationary family continuous at `0`, the
integrals of a bounded continuous function against the periodogram converge to its integral against
the spectral measure as the observation window grows. -/
theorem tendsto_integral_mul_periodogram (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (g : ℝ →ᵇ ℝ) :
    Tendsto (fun T ↦ ∫ ξ, g ξ * periodogram X T ξ) atTop
      (𝓝 (∫ ξ, g ξ ∂spectralMeasure X)) := by
  have hT : Tendsto (fun T : ℝ ↦ π * T) atTop atTop := tendsto_id.const_mul_atTop pi_pos
  have hbound (η v : ℝ) : ‖g (η - v)‖ ≤ ‖g‖ := g.norm_coe_le_norm _
  have hmeas (η : ℝ) : AEStronglyMeasurable fun v ↦ g (η - v) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hswap (T : ℝ) : ∫ ξ, g ξ * periodogram X T ξ =
      ∫ η, (∫ v, squaredSinc (π * T) v • g (η - v)) ∂spectralMeasure X := by
    rw [← hX.integral_periodogram_smul hc T g.continuous.aestronglyMeasurable
      (ae_of_all _ g.norm_coe_le_norm)]
    simp only [smul_eq_mul, mul_comm]
  simp_rw [hswap]
  refine tendsto_integral_filter_of_norm_le_const (.of_forall fun T ↦ ?_) ⟨‖g‖, ?_⟩
    (ae_of_all _ fun η ↦ ?_)
  · refine StronglyMeasurable.aestronglyMeasurable ?_
    exact (Continuous.stronglyMeasurable (f := fun p : ℝ × ℝ ↦
      squaredSinc (π * T) p.2 • g (p.1 - p.2)) (by fun_prop)).integral_prod_right
  · -- The kernel is nonnegative of mass one, so its averages of `g` are bounded by `‖g‖`.
    filter_upwards [hT.eventually_gt_atTop 0] with T hT
    refine ae_of_all _ fun η ↦ (MeasureTheory.norm_integral_smul_le (integrable_squaredSinc _)
      (ae_of_all _ (hbound η))).trans_eq ?_
    simp only [Real.norm_of_nonneg (squaredSinc_nonneg hT.le _), squaredSinc_mass hT, one_mul]
  · simpa [Function.comp_def] using (tendsto_integral_squaredSinc_smul (hmeas η)
      (ae_of_all _ (hbound η)) (Continuous.continuousAt (by fun_prop))).comp hT

/-- The measure with the periodogram as its density is finite. -/
theorem isFiniteMeasure_withDensity_periodogram (hX : IsInnerStationary ℂ X)
    (hc : ContinuousAt X 0) (T : ℝ) :
    IsFiniteMeasure (volume.withDensity fun ξ ↦ ENNReal.ofReal (periodogram X T ξ)) :=
  isFiniteMeasure_withDensity_ofReal (hX.integrable_periodogram hc T).hasFiniteIntegral

/-- **The Wiener–Khinchin theorem in the space of finite measures.** For a stationary family
continuous at `0`, the measures with the periodograms as densities converge weakly to the spectral
measure as the observation window grows. -/
theorem tendsto_withDensity_periodogram (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0) :
    Tendsto (β := FiniteMeasure ℝ)
      (fun T ↦ ⟨volume.withDensity fun ξ ↦ ENNReal.ofReal (periodogram X T ξ),
        hX.isFiniteMeasure_withDensity_periodogram hc T⟩) atTop
      (𝓝 ⟨spectralMeasure X, inferInstance⟩) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦ ?_
  refine (hX.tendsto_integral_mul_periodogram hc g).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with T hT
  rw [FiniteMeasure.toMeasure_mk, MeasureTheory.integral_withDensity_ofReal
    (hX.integrable_periodogram hc T).aemeasurable (ae_of_all _ (periodogram_nonneg X hT))]
  simp only [smul_eq_mul, mul_comm]

/-- **The Wiener–Khinchin theorem, pointwise form.** If the autocovariance `C` of a stationary
family continuous at `0` is integrable, the periodogram converges at every frequency `ξ` to the
spectral density `𝓕 C ξ`, which is real by `TauCeti.IsInnerStationary.fourier_autocov_eq_re`, as the
observation window grows. -/
theorem tendsto_periodogram (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (hC : Integrable (autocov X)) (ξ : ℝ) :
    Tendsto (fun T ↦ periodogram X T ξ) atTop (𝓝 (𝓕 (autocov X) ξ).re) := by
  -- The triangle is the hat function `φ (τ / T)`, which is at most `1` and tends to `φ 0 = 1`.
  have hw (τ : ℝ) : Tendsto (fun T : ℝ ↦ max 0 (1 - |τ| / T)) atTop (𝓝 1) := by
    have h := (continuous_hatFunction.tendsto 0).comp (tendsto_id.const_div_atTop τ)
    rw [hatFunction_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with T hT using hatFunction_div hT τ
  have hle : ∀ᶠ T : ℝ in atTop, ∀ᵐ τ : ℝ, ‖((max 0 (1 - |τ| / T) : ℝ) : ℂ)‖ ≤ 1 := by
    filter_upwards [eventually_ge_atTop 0] with T hT
    refine ae_of_all _ fun τ ↦ ?_
    rw [norm_real, Real.norm_of_nonneg (le_max_left _ _), ← hatFunction_div hT]
    exact hatFunction_le_one _
  have hlim : Tendsto
      (fun T ↦ 𝓕 (fun τ : ℝ ↦ ((max 0 (1 - |τ| / T) : ℝ) : ℂ) * autocov X τ) ξ) atTop
      (𝓝 (𝓕 (autocov X) ξ)) := by
    simp_rw [Real.fourier_real_eq, ← mul_smul_comm]
    simpa only [smul_eq_mul, one_mul] using tendsto_integral_smul_of_tendsto_ae
      (c := fun T τ : ℝ ↦ ((max 0 (1 - |τ| / T) : ℝ) : ℂ)) (d := fun _ ↦ 1)
      (hC.fourierChar_smul (φ := fun τ ↦ -(τ * ξ)) (by fun_prop))
      (.of_forall fun T ↦ Continuous.aestronglyMeasurable (by fun_prop)) hle
      (ae_of_all _ fun τ ↦ by simpa only [ofReal_one] using tendsto_ofReal_iff.2 (hw τ))
  rw [← tendsto_ofReal_iff, ← hX.fourier_autocov_eq_re]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with T hT using (hX.periodogram_eq_fourier hc hT ξ).symm

end Periodogram

/-- Completeness cannot be dropped from
`TauCeti.IsInnerStationary.tendsto_integral_mul_periodogram`: in an incomplete space the periodogram
of a stationary family, continuous at `0` and not zero, does not converge weakly to the spectral
measure, because the integrals defining it are `0` by convention. -/
theorem not_forall_tendsto_integral_mul_periodogram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {X : ℝ → E} (hX : IsInnerStationary ℂ X) (hc : ContinuousAt X 0)
    (hE : ¬CompleteSpace E) (h0 : X 0 ≠ 0) :
    ¬∀ g : ℝ →ᵇ ℝ, Tendsto (fun T ↦ ∫ ξ, g ξ * periodogram X T ξ) atTop
      (𝓝 (∫ ξ, g ξ ∂spectralMeasure X)) := by
  intro h
  have h1 := h 1
  simp only [periodogram_eq_zero_of_not_completeSpace hE, mul_zero, integral_zero,
    tendsto_const_nhds_iff, FunLike.coe_one, Pi.one_apply, integral_const,
    smul_eq_mul, mul_one, hX.spectralMeasure_real_univ hc] at h1
  exact h0 (by simpa using h1.symm)

end IsInnerStationary

end TauCeti
