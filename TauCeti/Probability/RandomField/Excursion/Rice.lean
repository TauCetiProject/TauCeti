/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomField.Excursion.Components
public import TauCeti.Probability.RandomField.Stationary
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.RandomField.Excursion.Bulinskaya
import TauCeti.Probability.RandomField.Excursion.KacRice.RealLine
import TauCeti.Probability.RandomField.GaussianField.StationaryDerivative

/-!
# Rice's formula

Let `f` be a stationary Gaussian process on `ℝ` with mean `m`, variance `σ² > 0` and almost surely
continuously differentiable paths, and let `λ₂ = Var f'(0)` be its second spectral moment. The mean
number of upcrossings of the level `u` by `f` in `[0, T]`, `T ≥ 0`, is

`T (λ₂ / σ²)^(1/2) exp (-(u - m)² / (2 σ²)) / (2 π)`,

and the mean number of points of `[0, T]` on the level `u` is twice that. The second formula is the
Kac–Rice formula: the value and the derivative of `f` at a point are independent, so the density of
the level points is `p(u) E|f'(0)|`, with `p` the density of `f 0`. The first follows without a
further computation: almost surely the level points are transversal and avoid the two ends, so
`N + 1_{u ≤ f T} = 2 N⁺ + 1_{u ≤ f 0}` for the numbers `N` of level points and `N⁺` of upcrossings,
and the two indicators have the same mean by stationarity.

For `σ² = 0` the paths are constant and have no upcrossings.

With the count of the components of the excursion set `{t ∈ [0, L] | u ≤ f t}` in terms of the
upcrossings, this also gives the mean number of these components.

## Main results

* `ProbabilityTheory.IsGaussianProcess.lintegral_encard_levelSet_eq_of_isSecondOrderStationary`: the
  mean number of level points in a Borel set.
* `ProbabilityTheory.IsGaussianProcess.rice_formula`: the mean number of upcrossings.
* `ProbabilityTheory.IsGaussianProcess.lintegral_encard_excursionComponents`: the mean number of
  components of the excursion set.

## References

* R. J. Adler and J. E. Taylor, *Random Fields and Geometry*, Springer Monographs in Mathematics,
  Springer, 2007, (11.1.4)–(11.1.6), p. 265. The proof there is a grid count.
-/

public section

open MeasureTheory Set TauCeti TauCeti.LevelCrossing TauCeti.Probability
open scoped ENNReal NNReal

namespace ProbabilityTheory.IsGaussianProcess

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {f : ℝ → Ω → ℝ}

/-- The density at `u` of a Gaussian law with variance `v`, times the mean absolute value of a
centred Gaussian variable with variance `l`. For `v = 0` both sides are `0`. -/
private theorem gaussianPDF_mul_lintegral_abs_gaussianReal (m u : ℝ) (v l : ℝ≥0) :
    gaussianPDF m v u * ∫⁻ x, ENNReal.ofReal |x| ∂gaussianReal 0 l =
      ENNReal.ofReal (√(l / v) * Real.exp (-(u - m) ^ 2 / (2 * v)) / Real.pi) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hint : Integrable (fun x : ℝ ↦ |x|) (gaussianReal 0 l) :=
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x ↦ abs_nonneg x),
    integral_abs_gaussianReal, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    gaussianPDFReal_def]
  congr 1
  have h : (√(2 * Real.pi * v))⁻¹ * √(2 * l / Real.pi) = √(l / v) / Real.pi := by
    rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_sq Real.pi_pos.le, ← Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le]
    congr 1
    field_simp
  rw [mul_right_comm, h]
  ring

/-- **The mean number of level points of a stationary Gaussian process.** Let `f` be a second-order
stationary Gaussian process on `ℝ` with nonzero variance and almost surely continuously
differentiable paths. The mean number of points `t` of a Borel set `B` with `f t = u` is
`|B| (λ₂ / σ²)^(1/2) exp (-(u - m)² / (2 σ²)) / π`, with `m` the mean and `σ²` the variance of `f 0`
and `λ₂` the variance of `f' 0`. Both sides may be infinite. -/
theorem lintegral_encard_levelSet_eq_of_isSecondOrderStationary (hf : IsGaussianProcess f P)
    (hstat : IsSecondOrderStationary f P) (hvar : Var[f 0; P] ≠ 0)
    (hC1 : ∀ᵐ ω ∂P, ContDiff ℝ 1 (f · ω)) {B : Set ℝ} (hB : MeasurableSet B) (u : ℝ) :
    ∫⁻ ω, ({t ∈ B | f t ω = u}.encard : ℝ≥0∞) ∂P =
      ENNReal.ofReal (√(Var[fun ω ↦ deriv (f · ω) 0; P] / Var[f 0; P]) *
        Real.exp (-(u - P[f 0]) ^ 2 / (2 * Var[f 0; P])) / Real.pi) * volume B := by
  have := hf.isProbabilityMeasure
  have hd (t : ℝ) : ∀ᵐ ω ∂P, DifferentiableAt ℝ (f · ω) t :=
    hC1.mono fun ω hω ↦ hω.differentiable one_ne_zero t
  have hint := hstat.isIntrinsicallyStationary.1
  have hvt (t : ℝ) : Var[f t; P] = Var[f 0; P] :=
    (hstat.variance_eq t).trans (hstat.variance_eq 0).symm
  have h := hf.lintegral_encard_levelSet_eq_of_real isOpen_univ (hC1.mono fun ω hω ↦ hω.contDiffOn)
    hB (subset_univ B) (fun t _ ↦ (hvt t).trans_ne hvar) (r := fun _ ↦ 0)
    (fun t _ ↦ by simpa using hf.indepFun_deriv hstat (hd t)) u
  simp only [zero_mul, sub_zero, add_zero] at h
  rw [h, ← setLIntegral_const]
  refine setLIntegral_congr_fun hB fun t _ ↦ ?_
  -- The derivative has the law `N(0, λ₂)`.
  have hG : HasGaussianLaw (fun ω ↦ deriv (f · ω) t) P :=
    (hf.hasGaussianLaw_prodMk_deriv (hd t)).snd
  have hD := hG.hasLaw_gaussianReal
  rw [hf.integral_deriv_eq_zero hint (hd t), hf.variance_deriv_eq hint (hd t) (hd 0)] at hD
  have hpdf := gaussianPDF_mul_lintegral_abs_gaussianReal P[f 0] u Var[f 0; P].toNNReal
    Var[fun ω ↦ deriv (f · ω) 0; P].toNNReal
  rw [Real.coe_toNNReal _ (variance_nonneg _ _), Real.coe_toNNReal _ (variance_nonneg _ _)] at hpdf
  rw [hvt, hstat.integral_eq t 0, ← hpdf,
    ← hD.lintegral_comp (f := fun x ↦ ENNReal.ofReal |x|) (by fun_prop)]

/-- Almost surely, a Gaussian process with nondegenerate values and differentiable paths is not at
the level `u` at a given point, and is on the level `u` only at points with nonzero derivative. -/
private theorem ae_ne_and_deriv_ne_zero (hf : IsGaussianProcess f P)
    (hstat : IsSecondOrderStationary f P) (hvar : Var[f 0; P] ≠ 0)
    (hC1 : ∀ᵐ ω ∂P, ContDiff ℝ 1 (f · ω)) (u T : ℝ) :
    ∀ᵐ ω ∂P, f 0 ω ≠ u ∧ f T ω ≠ u ∧ ∀ t, f t ω = u → deriv (f · ω) t ≠ 0 := by
  have hvt (t : ℝ) : Var[f t; P] ≠ 0 := by rwa [hstat.variance_eq, ← hstat.variance_eq 0]
  have hne (t : ℝ) : ∀ᵐ ω ∂P, f t ω ≠ u := by
    have hlaw := (hf.hasGaussianLaw_eval t).hasLaw_gaussianReal
    have := nullSingletonClass_gaussianReal (μ := P[f t]) (v := Var[f t; P].toNNReal)
      (Real.toNNReal_pos.2 ((variance_nonneg _ _).lt_of_ne' (hvt t))).ne'
    have h := Measure.ae_ne (gaussianReal P[f t] Var[f t; P].toNNReal) u
    rw [← hlaw.map_eq] at h
    exact ae_of_ae_map hlaw.aemeasurable h
  have hreg := isOpen_univ.ae_forall_deriv_ne_zero_of_hasGaussianLaw
    (fun t _ ↦ hf.hasGaussianLaw_eval t) (fun t _ ↦ hvt t)
    (hC1.mono fun ω hω t _ ↦ hω.differentiable one_ne_zero t) u
  filter_upwards [hne 0, hne T, hreg] with ω h0 hT hω
  exact ⟨h0, hT, fun t ↦ hω t (mem_univ t)⟩

/-- Almost surely, a stationary process with variance `0` and continuous paths is constant. -/
private theorem ae_eq_const_of_variance_eq_zero [IsFiniteMeasure P]
    (hstat : IsSecondOrderStationary f P) (hvar : Var[f 0; P] = 0)
    (hC : ∀ᵐ ω ∂P, Continuous (f · ω)) : ∀ᵐ ω ∂P, (f · ω) = fun _ ↦ P[f 0] := by
  have h (q : ℚ) : ∀ᵐ ω ∂P, f q ω = P[f 0] := by
    have hq : Var[f q; P] = 0 := by rwa [hstat.variance_eq, ← hstat.variance_eq 0]
    rw [← hstat.integral_eq q 0]
    exact ae_eq_integral_of_variance_eq_zero (hstat.isSecondOrderField.memLp q) hq
  filter_upwards [hC, ae_all_iff.2 h] with ω hω hq
  exact hω.ext_on Rat.denseRange_cast continuous_const (by rintro _ ⟨q, rfl⟩; exact hq q)

/-- Almost surely, every component of the excursion set begins at `0` or at an upcrossing. -/
private theorem ae_encard_excursionComponents_eq (hf : IsGaussianProcess f P)
    (hstat : IsSecondOrderStationary f P) (hC1 : ∀ᵐ ω ∂P, ContDiff ℝ 1 (f · ω)) (u : ℝ) {L : ℝ}
    (hL : 0 ≤ L) : ∀ᵐ ω ∂P, (excursionComponents (f · ω) u L).encard =
      (if u ≤ f 0 ω then 1 else 0) + (upcrossings (f · ω) u L).encard := by
  have := hf.isProbabilityMeasure
  by_cases hvar : Var[f 0; P] = 0
  · filter_upwards [ae_eq_const_of_variance_eq_zero hstat hvar
      (hC1.mono fun ω hω ↦ hω.continuous)] with ω hω
    rw [hω, congrFun hω 0, encard_excursionComponents_const _ _ hL, upcrossings_const,
      encard_empty, add_zero]
  · filter_upwards [hC1, hf.ae_ne_and_deriv_ne_zero hstat hvar hC1 u 0] with ω hω ⟨h0, _, hreg⟩
    exact encard_excursionComponents_eq hω hL h0 fun t _ ↦ hreg t

/-- The mean of the indicator of `{u ≤ f t}` does not depend on `t`. -/
private theorem lintegral_ite_le (hf : IsGaussianProcess f P) (hstat : IsSecondOrderStationary f P)
    (u t : ℝ) :
    ∫⁻ ω, (if u ≤ f t ω then 1 else 0) ∂P =
      gaussianReal P[f 0] Var[f 0; P].toNNReal (Ici u) := by
  have hlaw := (hf.hasGaussianLaw_eval t).hasLaw_gaussianReal
  rw [hstat.integral_eq t 0, hstat.variance_eq, ← hstat.variance_eq 0] at hlaw
  rw [← hlaw.map_eq, Measure.map_apply_of_aemeasurable hlaw.aemeasurable measurableSet_Ici,
    ← lintegral_indicator_one₀ (hlaw.aemeasurable.nullMeasurableSet_preimage measurableSet_Ici)]
  refine lintegral_congr fun ω ↦ ?_
  by_cases h : u ≤ f t ω <;> simp [h]

/-- **Rice's formula.** Let `f` be a second-order stationary Gaussian process on `ℝ` with almost
surely continuously differentiable paths. The mean number of upcrossings of the level `u` in
`[0, T]` is `T (λ₂ / σ²)^(1/2) exp (-(u - m)² / (2 σ²)) / (2 π)`, with `m` the mean and `σ²` the
variance of `f 0` and `λ₂` the variance of `f' 0`. It is `0` for `T < 0`, and for `σ² = 0`, when the
paths are constant. -/
theorem rice_formula (hf : IsGaussianProcess f P) (hstat : IsSecondOrderStationary f P)
    (hC1 : ∀ᵐ ω ∂P, ContDiff ℝ 1 (f · ω)) (u T : ℝ) :
    ∫⁻ ω, (upcrossings (f · ω) u T).encard ∂P =
      ENNReal.ofReal (T * √(Var[fun ω ↦ deriv (f · ω) 0; P] / Var[f 0; P]) *
        Real.exp (-(u - P[f 0]) ^ 2 / (2 * Var[f 0; P])) / (2 * Real.pi)) := by
  rcases lt_or_ge T 0 with hT | hT
  · rw [ENNReal.ofReal_of_nonpos]
    · simp [hT]
    · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hT.le (Real.sqrt_nonneg _)) (Real.exp_nonneg _))
        (by positivity)
  have := hf.isProbabilityMeasure
  by_cases hvar : Var[f 0; P] = 0
  · have h : ∀ᵐ ω ∂P, ((upcrossings (f · ω) u T).encard : ℝ≥0∞) = 0 := by
      filter_upwards [ae_eq_const_of_variance_eq_zero hstat hvar
        (hC1.mono fun ω hω ↦ hω.continuous)] with ω hω
      simp [hω]
    simp [lintegral_congr_ae h, hvar]
  have hmeas (t : ℝ) : AEMeasurable (fun ω ↦ (if u ≤ f t ω then 1 else 0 : ℝ≥0∞)) P :=
    (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp_aemeasurable
      (hf.aemeasurable t)
  -- Integrate `N + 1_{u ≤ f T} = 2 N⁺ + 1_{u ≤ f 0}`; the indicators have the same mean.
  have hcount : ∫⁻ ω, (({t ∈ Icc 0 T | f t ω = u}.encard : ℝ≥0∞) + if u ≤ f T ω then 1 else 0) ∂P =
      ∫⁻ ω, (2 * ((upcrossings (f · ω) u T).encard : ℝ≥0∞) + if u ≤ f 0 ω then 1 else 0) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [hC1, hf.ae_ne_and_deriv_ne_zero hstat hvar hC1 u T] with ω hω ⟨h0, hTu, hreg⟩
    have h := encard_levelSet_add_eq_two_mul_encard_upcrossings_add (g := (f · ω))
      hω.continuous.continuousOn hT h0 hTu fun t _ ↦ hreg t
    simpa [apply_ite] using congrArg ((↑) : ℕ∞ → ℝ≥0∞) h
  rw [lintegral_add_right' _ (hmeas T), lintegral_add_right' _ (hmeas 0),
    hf.lintegral_ite_le hstat, hf.lintegral_ite_le hstat,
    ENNReal.add_left_inj (measure_ne_top _ _), lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    hf.lintegral_encard_levelSet_eq_of_isSecondOrderStationary hstat hvar hC1 measurableSet_Icc,
    Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)] at hcount
  rw [← ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top, ← hcount,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  field_simp

/-- **The mean number of components of an excursion set.** Let `f` be a second-order stationary
Gaussian process on `ℝ` with almost surely continuously differentiable paths. For `L ≥ 0` the mean
number of connected components of `{t ∈ [0, L] | u ≤ f t}` is
`P (u ≤ f 0) + L (λ₂ / σ²)^(1/2) exp (-(u - m)² / (2 σ²)) / (2 π)`, with `m` the mean and `σ²` the
variance of `f 0` and `λ₂` the variance of `f' 0`. -/
theorem lintegral_encard_excursionComponents (hf : IsGaussianProcess f P)
    (hstat : IsSecondOrderStationary f P) (hC1 : ∀ᵐ ω ∂P, ContDiff ℝ 1 (f · ω)) (u : ℝ) {L : ℝ}
    (hL : 0 ≤ L) :
    ∫⁻ ω, (excursionComponents (f · ω) u L).encard ∂P =
      gaussianReal P[f 0] Var[f 0; P].toNNReal (Ici u) +
        ENNReal.ofReal (L * √(Var[fun ω ↦ deriv (f · ω) 0; P] / Var[f 0; P]) *
          Real.exp (-(u - P[f 0]) ^ 2 / (2 * Var[f 0; P])) / (2 * Real.pi)) := by
  rw [← hf.rice_formula hstat hC1, ← hf.lintegral_ite_le hstat u 0, ← lintegral_add_left']
  · refine lintegral_congr_ae ?_
    filter_upwards [hf.ae_encard_excursionComponents_eq hstat hC1 u hL] with ω hω
    simpa [apply_ite] using congrArg ((↑) : ℕ∞ → ℝ≥0∞) hω
  · exact (Measurable.ite measurableSet_Ici measurable_const measurable_const).comp_aemeasurable
      (hf.aemeasurable 0)

end ProbabilityTheory.IsGaussianProcess
