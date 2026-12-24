/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Convex.FiniteMean
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.Probability.MonteCarlo.ControlVariate

/-!
# Control variates with an estimated coefficient

A single control `h` with known mean `θ = ∫ h dQ` improves the plain average `Mₙ f` of `f` over a
sample `X₀, …, Xₙ₋₁` of law `Q` to `Mₙ f - β (Mₙ h - θ)`. The variance is least for
`β* = Cov(f, h) / Var h` (`TauCeti.isLeast_variance_sub_mul`), which is seldom known. The
**regression estimator** replaces it by the least-squares slope of the sample,

  `β̂ₙ = ∑ᵢ (f(Xᵢ) - Mₙ f)(h(Xᵢ) - Mₙ h) / ∑ᵢ (h(Xᵢ) - Mₙ h)²`.

Estimating the coefficient costs nothing to first order: for square-integrable `f` and `h` and
independent samples, the error of the regression estimator, multiplied by `√n`, converges in law to
the centered Gaussian of the least variance `Var f - Cov(f, h)² / Var h = (1 - ρ²) Var f`. When
`Var h = 0`, the control is almost surely constant, the estimated coefficient is almost surely `0`
through the convention `x / 0 = 0`, and the limit variance reads `Var f`.

The proof is Owen's decomposition (8.34)

  `√n (μ̂ - μ) = √n (Mₙ f - β* (Mₙ h - θ) - μ) + (β* - β̂ₙ) · √n (Mₙ h - θ)`.

The first term obeys the central limit theorem with the least variance. In the second term
`β̂ₙ → β*` almost surely by the strong law of large numbers, while `√n (Mₙ h - θ)` is bounded in
probability because it converges in law, so the product tends to `0` in probability.

## Main definitions

* `TauCeti.cvCoeffHat f h X n`: the least-squares coefficient `β̂ₙ`.
* `TauCeti.regressionEstimator Q f h X n`: the regression estimator `Mₙ f - β̂ₙ (Mₙ h - ∫ h dQ)`.

## Main statements

* `TauCeti.tendsto_cvCoeffHat_ae`: strong consistency, `β̂ₙ → Cov(f, h) / Var h` almost surely.
* `TauCeti.tendstoInDistribution_regressionEstimator`: asymptotic normality of the regression
  estimator with the least variance.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, chapter 8 (Variance reduction),
  §8.9 (Control variates), (8.29) and (8.34), pp. 29–32; file `Ch-var-basic.pdf` at
  artowen.su.domains/mc.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti

variable {α Ω Ω' : Type*} [MeasurableSpace α] [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The estimated control variate coefficient
`β̂ₙ = ∑ᵢ (f(Xᵢ) - Mₙ f)(h(Xᵢ) - Mₙ h) / ∑ᵢ (h(Xᵢ) - Mₙ h)²`, where `Mₙ` is the average over the
first `n` samples: the least-squares slope of `f` against `h` on these samples. It is `0` when `h`
takes a single value on them. -/
noncomputable def cvCoeffHat (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, (f (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, f (X k ω)) *
      (h (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω))) /
    ∑ i ∈ range n, (h (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω)) ^ 2

/-- The regression estimator `Mₙ f - β̂ₙ (Mₙ h - ∫ h dQ)` of `∫ f dQ`, with one control `h` of known
mean and `Mₙ` the average over the first `n` samples. -/
noncomputable def regressionEstimator (Q : Measure α) (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ)
    (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) -
    cvCoeffHat f h X n ω * ((n : ℝ)⁻¹ * ∑ i ∈ range n, h (X i ω) - ∫ x, h x ∂Q)

omit [MeasurableSpace α] [MeasurableSpace Ω] in
/-- The defining formula of the estimated control variate coefficient. -/
theorem cvCoeffHat_def (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    cvCoeffHat f h X n ω =
      (∑ i ∈ range n, (f (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, f (X k ω)) *
          (h (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω))) /
        ∑ i ∈ range n, (h (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω)) ^ 2 := (rfl)

omit [MeasurableSpace Ω] in
/-- The defining formula of the regression estimator. -/
theorem regressionEstimator_def (Q : Measure α) (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    regressionEstimator Q f h X n ω = (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) -
      cvCoeffHat f h X n ω * ((n : ℝ)⁻¹ * ∑ i ∈ range n, h (X i ω) - ∫ x, h x ∂Q) := (rfl)

omit [MeasurableSpace α] in
/-- The estimated control variate coefficient is almost everywhere measurable. -/
theorem aemeasurable_cvCoeffHat {P : Measure Ω} {f h : α → ℝ} {X : ℕ → Ω → α}
    (hf : ∀ i, AEMeasurable (fun ω ↦ f (X i ω)) P) (hh : ∀ i, AEMeasurable (fun ω ↦ h (X i ω)) P)
    (n : ℕ) : AEMeasurable (cvCoeffHat f h X n) P := by
  have hmean {g : α → ℝ} (hg : ∀ i, AEMeasurable (fun ω ↦ g (X i ω)) P) (i : ℕ) :
      AEMeasurable (fun ω ↦ g (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, g (X k ω)) P :=
    (hg i).sub ((aemeasurable_fun_sum _ fun k _ ↦ hg k).const_mul _)
  rw [funext (cvCoeffHat_def f h X n)]
  exact (aemeasurable_fun_sum _ fun i _ ↦ (hmean hf i).mul (hmean hh i)).div
    (aemeasurable_fun_sum _ fun i _ ↦ (hmean hh i).pow_const 2)

/-- The regression estimator is almost everywhere measurable. -/
theorem aemeasurable_regressionEstimator {P : Measure Ω} (Q : Measure α) {f h : α → ℝ}
    {X : ℕ → Ω → α} (hf : ∀ i, AEMeasurable (fun ω ↦ f (X i ω)) P)
    (hh : ∀ i, AEMeasurable (fun ω ↦ h (X i ω)) P) (n : ℕ) :
    AEMeasurable (regressionEstimator Q f h X n) P := by
  rw [funext (regressionEstimator_def Q f h X n)]
  exact ((aemeasurable_fun_sum _ fun i _ ↦ hf i).const_mul _).sub
    ((aemeasurable_cvCoeffHat hf hh n).mul
      (((aemeasurable_fun_sum _ fun i _ ↦ hh i).const_mul _).sub_const _))

/-- The empirical covariance is the mean of the products minus the product of the means. -/
private theorem inv_mul_sum_sub_mul_sub (a b : ℕ → ℝ) (n : ℕ) :
    (n : ℝ)⁻¹ * ∑ i ∈ range n, (a i - (n : ℝ)⁻¹ * ∑ k ∈ range n, a k) *
        (b i - (n : ℝ)⁻¹ * ∑ k ∈ range n, b k) =
      (n : ℝ)⁻¹ * ∑ i ∈ range n, a i * b i -
        ((n : ℝ)⁻¹ * ∑ k ∈ range n, a k) * ((n : ℝ)⁻¹ * ∑ k ∈ range n, b k) := by
  simpa only [finiteMean_eq_inv_smul_sum, Fintype.card_fin, smul_eq_mul, sum_range] using
    finiteMean_sub_mul_sub (R := ℝ) (fun i : Fin n ↦ a i) fun i ↦ b i

variable {P : Measure Ω} {Q : Measure α} {f h : α → ℝ} {X : ℕ → Ω → α}

/-- The strong law of large numbers for an integrable function of the samples. -/
private theorem tendsto_mean_ae {g : α → ℝ} (hg : Integrable g Q)
    (hX : ∀ i, HasLaw (X i) Q P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ range n, g (X i ω)) atTop
      (𝓝 (∫ x, g x ∂Q)) := by
  have hgm (i : ℕ) : AEMeasurable g (P.map (X i)) := (hX i).map_eq ▸ hg.aemeasurable
  have h := strong_law_ae_real (fun i ↦ g ∘ X i) ((hX 0).integrable_comp hg)
    (fun i j hij ↦ (hindep hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable (hgm i) (hgm j))
    fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hgm i)
  rw [← (hX 0).integral_comp hg.aestronglyMeasurable]
  simpa only [Function.comp_apply, div_eq_inv_mul] using h

/-- **Strong consistency of the estimated control variate coefficient.** For square-integrable `f`
and `h` and pairwise independent samples of law `Q`, the least-squares coefficient converges almost
surely to the optimal coefficient `Cov(f, h) / Var h`. When `Var h = 0` both are `0`. -/
theorem tendsto_cvCoeffHat_ae [IsProbabilityMeasure Q] (hf : MemLp f 2 Q) (hh : MemLp h 2 Q)
    (hX : ∀ i, HasLaw (X i) Q P) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ cvCoeffHat f h X n ω) atTop
      (𝓝 (covariance f h Q / variance h Q)) := by
  by_cases hv : variance h Q = 0
  · -- The control is almost surely constant along the whole sample.
    have hc (i : ℕ) : ∀ᵐ ω ∂P, h (X i ω) = ∫ x, h x ∂Q := by
      have hQ := ae_eq_integral_of_variance_eq_zero hh hv
      generalize ∫ x, h x ∂Q = c at hQ ⊢
      rw [← (hX i).map_eq] at hQ
      exact ae_of_ae_map (hX i).aemeasurable hQ
    filter_upwards [ae_all_iff.2 hc] with ω hω
    rw [hv, div_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp [cvCoeffHat_def, hω, hn']
  · filter_upwards [tendsto_mean_ae (hf.integrable one_le_two) hX hindep,
      tendsto_mean_ae (hh.integrable one_le_two) hX hindep,
      tendsto_mean_ae (hf.integrable_mul hh) hX hindep,
      tendsto_mean_ae (hh.integrable_mul hh) hX hindep] with ω h1 h2 h3 h4
    have hcov := h3.sub (h1.mul h2)
    have hvar := h4.sub (h2.mul h2)
    rw [← covariance_eq_sub hf hh] at hcov
    rw [← covariance_eq_sub hh hh, covariance_self hh.aemeasurable] at hvar
    refine (hcov.div hvar hv).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ)⁻¹ ≠ 0 := by positivity
    simp only [Pi.div_apply, Pi.mul_apply]
    rw [cvCoeffHat_def, ← inv_mul_sum_sub_mul_sub (fun i ↦ f (X i ω)) (fun i ↦ h (X i ω)),
      ← inv_mul_sum_sub_mul_sub (fun i ↦ h (X i ω)) (fun i ↦ h (X i ω)),
      mul_div_mul_left _ _ hn']
    simp only [sq]

/-- The central limit theorem for the mean of a square-integrable function of the samples. -/
private theorem tendstoInDistribution_sqrt_mul_mean_sub [IsProbabilityMeasure P]
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {g : α → ℝ} (hg : MemLp g 2 Q)
    (hX : ∀ i, HasLaw (X i) Q P) (hindep : iIndepFun X P) {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0 (variance g Q).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ range n, g (X i ω) - ∫ x, g x ∂Q)) atTop Y
      (fun _ ↦ P) P' := by
  have hgm (i : ℕ) : AEMeasurable g (P.map (X i)) := (hX i).map_eq ▸ hg.aemeasurable
  have hY' : HasLaw Y (gaussianReal 0 (variance (g ∘ X 0) P).toNNReal) P' := by
    rwa [← variance_map (hgm 0) (hX 0).aemeasurable, (hX 0).map_eq]
  refine (tendstoInDistribution_inv_sqrt_mul_sum_sub (X := fun i ↦ g ∘ X i) hY'
    ((hX 0).memLp_comp hg) (hindep.comp₀ (fun _ ↦ g) (fun i ↦ (hX i).aemeasurable) hgm)
    fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hgm i)).congr
      (fun n ↦ .of_forall fun ω ↦ ?_) .rfl
  simp only [Function.comp_apply]
  rw [show ∫ ω, g (X 0 ω) ∂P = ∫ x, g x ∂Q from (hX 0).integral_comp hg.aestronglyMeasurable]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  field_simp
  rw [Real.sq_sqrt hn'.le]

/-- **Asymptotic normality of the regression estimator.** For square-integrable `f` and `h` and
independent samples of law `Q`, the error of the regression estimator of `∫ f dQ` with the control
`h`, multiplied by `√n`, converges in law to the centered Gaussian whose variance
`Var f - Cov(f, h)² / Var h = (1 - ρ²) Var f` is the least one a control variate coefficient can
give. When `Var h = 0` the variance reads `Var f`. -/
theorem tendstoInDistribution_regressionEstimator [IsProbabilityMeasure P] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (Q : Measure α) {f h : α → ℝ}
    (hf : MemLp f 2 Q) (hh : MemLp h 2 Q) {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) Q P)
    (hindep : iIndepFun X P) {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      (variance f Q - covariance f h Q ^ 2 / variance h Q).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (regressionEstimator Q f h X n ω - ∫ x, f x ∂Q)) atTop Y
      (fun _ ↦ P) P' := by
  have : IsProbabilityMeasure Q := (hX 0).isProbabilityMeasure_iff.1 inferInstance
  set β := covariance f h Q / variance h Q
  have hfm (i : ℕ) : AEMeasurable (fun ω ↦ f (X i ω)) P := ((hX i).memLp_comp hf).aemeasurable
  have hhm (i : ℕ) : AEMeasurable (fun ω ↦ h (X i ω)) P := ((hX i).memLp_comp hh).aemeasurable
  -- The estimator with the optimal coefficient obeys the central limit theorem.
  have hopt := tendstoInDistribution_sqrt_mul_mean_sub (g := fun x ↦ f x - β * h x)
    (hf.sub (hh.const_mul β)) hX hindep
    (by rwa [variance_sub_covariance_div_variance_mul hf hh])
  -- The error of the control is bounded in probability, and the coefficient is consistent.
  have hbdd := (tendstoInDistribution_sqrt_mul_mean_sub hh hX hindep
    (Y := id) (P' := gaussianReal 0 (variance h Q).toNNReal) .id).isBoundedInProbabilityAlong
  have hcoef : TendstoInMeasure P (fun n ω ↦ β - cvCoeffHat f h X n ω) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ((aemeasurable_cvCoeffHat hfm hhm n).const_sub β).aestronglyMeasurable) ?_
    filter_upwards [tendsto_cvCoeffHat_ae hf hh hX fun i j hij ↦ hindep.indepFun hij] with ω hω
    simpa [β] using hω.const_sub β
  have hrem := tendstoInProbability_iff_tendstoInMeasure.1
    (hbdd.smul_tendstoInProbability_zero (tendstoInProbability_iff_tendstoInMeasure.2 hcoef))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hopt ?_ fun n ↦ ?_
  · refine hrem.congr (fun n ↦ .of_forall fun ω ↦ ?_) .rfl
    simp only [Pi.sub_apply, smul_eq_mul, regressionEstimator_def, sum_sub_distrib, ← mul_sum]
    rw [integral_sub (hf.integrable one_le_two) ((hh.integrable one_le_two).const_mul β),
      integral_const_mul]
    ring
  · exact ((aemeasurable_regressionEstimator Q hfm hhm n).sub_const _).const_mul _

end TauCeti
