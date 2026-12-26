/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Probability.Independence.Integrable
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.Probability.CentralLimitTheorem.Ratio
import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.Probability.MonteCarlo.ControlVariate
import TauCeti.Probability.StrongLaw

/-!
# Control variates with an estimated coefficient

A single control `h` with known mean `θ = ∫ h dQ` turns the plain average `Mₙ f` of `f` over a
sample `X₀, …, Xₙ₋₁` of law `Q` into `Mₙ f - β (Mₙ h - θ)`, which has a smaller variance for a
suitable coefficient `β`. The variance is least for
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

At a finite sample size, `β̂ₙ` minimizes the sum of the squares of the centered residuals. If the
control takes one value on the sample, the estimator is the plain average. If it takes two and
`f = a + b h`, then `β̂ₙ = b` and the estimator is `a + b θ`.

## Main definitions

* `TauCeti.cvCoeffHat f h X n`: the least-squares coefficient `β̂ₙ`.
* `MeasureTheory.Measure.regressionEstimator Q f h X n`: the regression estimator
  `Mₙ f - β̂ₙ (Mₙ h - ∫ h dQ)`.

## Main statements

* `TauCeti.isMinOn_cvCoeffHat`: `β̂ₙ` is a least-squares slope of the sample.
* `TauCeti.cvCoeffHat_of_forall_eq` and
  `MeasureTheory.Measure.regressionEstimator_of_forall_eq`: a control that is constant on the
  sample.
* `TauCeti.cvCoeffHat_const_add_const_mul` and
  `MeasureTheory.Measure.regressionEstimator_const_add_const_mul`: an affine function of the
  control.
* `MeasureTheory.MemLp.tendsto_cvCoeffHat_ae`: strong consistency, `β̂ₙ → Cov(f, h) / Var h`
  almost surely, for a square-integrable `h` and integrable `f` and `f h`.
* `MeasureTheory.Measure.tendstoInDistribution_regressionEstimator`: asymptotic normality of the
  regression estimator with the least variance.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, chapter 8 (Variance reduction),
  §8.9 (Control variates), (8.29) and (8.34), pp. 29–32; file `Ch-var-basic.pdf` at
  artowen.su.domains/mc.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace TauCeti

variable {α Ω Ω' : Type*}

/-- The estimated control variate coefficient
`β̂ₙ = ∑ᵢ (f(Xᵢ) - Mₙ f)(h(Xᵢ) - Mₙ h) / ∑ᵢ (h(Xᵢ) - Mₙ h)²`, where `Mₙ` is the average over the
first `n` samples: the least-squares slope of `f` against `h` on these samples. It is `0` when `h`
takes a single value on them. -/
noncomputable def cvCoeffHat (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, (f (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, f (X k ω)) *
      (h (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω))) /
    ∑ i ∈ range n, (h (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω)) ^ 2

/-- The defining formula of the estimated control variate coefficient. -/
theorem cvCoeffHat_def (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    cvCoeffHat f h X n ω =
      (∑ i ∈ range n, (f (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, f (X k ω)) *
          (h (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω))) /
        ∑ i ∈ range n, (h (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω)) ^ 2 := (rfl)

/-! ### Finite samples -/

section FiniteSample

variable {f h : α → ℝ} {X : ℕ → Ω → α} {n : ℕ} {ω : Ω}

/-- **The normal equation**: `β̂ₙ ∑ᵢ (h(Xᵢ) - Mₙ h)² = ∑ᵢ (f(Xᵢ) - Mₙ f)(h(Xᵢ) - Mₙ h)`, also when
`h` takes a single value on the sample. -/
theorem cvCoeffHat_mul_sum_sq (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    cvCoeffHat f h X n ω *
        ∑ i ∈ range n, (h (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω)) ^ 2 =
      ∑ i ∈ range n, (f (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, f (X k ω)) *
        (h (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω)) := by
  rw [cvCoeffHat_def]
  refine div_mul_cancel_of_imp fun h0 ↦ sum_eq_zero fun i hi ↦ ?_
  rw [(sum_sq_eq_zero_iff _ _).1 h0 i hi, mul_zero]

/-- A solution `β` of the normal equation minimizes the sum of the squares of `u i - b * v i`. -/
private theorem sum_sq_sub_mul_le {u v : ℕ → ℝ} {β : ℝ}
    (hβ : β * ∑ i ∈ range n, v i ^ 2 = ∑ i ∈ range n, u i * v i) (b : ℝ) :
    ∑ i ∈ range n, (u i - β * v i) ^ 2 ≤ ∑ i ∈ range n, (u i - b * v i) ^ 2 := by
  have hexp (c : ℝ) : ∑ i ∈ range n, (u i - c * v i) ^ 2 =
      ∑ i ∈ range n, u i ^ 2 - 2 * c * ∑ i ∈ range n, u i * v i +
        c ^ 2 * ∑ i ∈ range n, v i ^ 2 := by
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  -- The two sums differ by `(b - β)² ∑ᵢ (v i)²`.
  rw [hexp, hexp, ← hβ]
  linarith [mul_nonneg (sq_nonneg (b - β))
    (sum_nonneg fun i (_ : i ∈ range n) ↦ sq_nonneg (v i))]

/-- **The estimated coefficient is a least-squares slope**: `β̂ₙ` minimizes the sum of the squares
of the centered residuals `(f(Xᵢ) - Mₙ f) - b (h(Xᵢ) - Mₙ h)`. If `h` takes a single value on the
sample, every slope `b` is a minimizer. -/
theorem isMinOn_cvCoeffHat (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    IsMinOn (fun b : ℝ ↦ ∑ i ∈ range n, ((f (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, f (X k ω)) -
      b * (h (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω))) ^ 2) Set.univ
      (cvCoeffHat f h X n ω) :=
  isMinOn_univ_iff.2 fun b ↦ sum_sq_sub_mul_le (cvCoeffHat_mul_sum_sq f h X n ω) b

/-- If the control takes a single value on the sample, the estimated coefficient is `0`. -/
theorem cvCoeffHat_of_forall_eq {c : ℝ} (hc : ∀ i ∈ range n, h (X i ω) = c) :
    cvCoeffHat f h X n ω = 0 := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [cvCoeffHat_def]
  have hmean : (n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω) = c := by
    rw [sum_congr rfl hc]
    simp [hn.ne']
  rw [cvCoeffHat_def, sum_eq_zero fun i hi ↦ by rw [hc i hi, hmean, sub_self, mul_zero], zero_div]

/-- For a constant control the estimated coefficient is `0`. -/
@[simp]
theorem cvCoeffHat_const (c : ℝ) : cvCoeffHat f (fun _ ↦ c) X n ω = 0 :=
  cvCoeffHat_of_forall_eq fun _ _ ↦ rfl

/-- The mean of an affine function of the control over a nonempty sample. -/
private theorem inv_mul_sum_const_add_const_mul (a b : ℝ) (hn : n ≠ 0) :
    (n : ℝ)⁻¹ * ∑ k ∈ range n, (a + b * h (X k ω)) =
      a + b * ((n : ℝ)⁻¹ * ∑ k ∈ range n, h (X k ω)) := by
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum]
  field_simp

/-- For an affine function `a + b h` of a control that takes two different values on the sample, the
estimated coefficient is `b`. -/
theorem cvCoeffHat_const_add_const_mul (a b : ℝ) {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : h (X i ω) ≠ h (X j ω)) : cvCoeffHat (fun x ↦ a + b * h x) h X n ω = b := by
  have hpos : ∑ k ∈ range n, (h (X k ω) - (n : ℝ)⁻¹ * ∑ l ∈ range n, h (X l ω)) ^ 2 ≠ 0 :=
    fun h0 ↦ by
      have h1 := (sum_sq_eq_zero_iff _ _).1 h0
      exact hij ((sub_eq_zero.1 (h1 i (mem_range.2 hi))).trans
        (sub_eq_zero.1 (h1 j (mem_range.2 hj))).symm)
  refine mul_right_cancel₀ hpos ?_
  rw [cvCoeffHat_mul_sum_sq, inv_mul_sum_const_add_const_mul a b (Nat.ne_zero_of_lt hi),
    mul_sum (range n) fun k ↦ (h (X k ω) - (n : ℝ)⁻¹ * ∑ l ∈ range n, h (X l ω)) ^ 2]
  exact sum_congr rfl fun k _ ↦ by ring

end FiniteSample

/-! ### The regression estimator -/

variable [MeasurableSpace α]

/-- The regression estimator `Mₙ f - β̂ₙ (Mₙ h - ∫ h dQ)` of `∫ f dQ`, with one control `h` of known
mean and `Mₙ` the average over the first `n` samples. -/
noncomputable def _root_.MeasureTheory.Measure.regressionEstimator (Q : Measure α) (f h : α → ℝ)
    (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) -
    cvCoeffHat f h X n ω * ((n : ℝ)⁻¹ * ∑ i ∈ range n, h (X i ω) - ∫ x, h x ∂Q)

/-- The defining formula of the regression estimator. -/
theorem _root_.MeasureTheory.Measure.regressionEstimator_def (Q : Measure α) (f h : α → ℝ)
    (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    Q.regressionEstimator f h X n ω = (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) -
      cvCoeffHat f h X n ω * ((n : ℝ)⁻¹ * ∑ i ∈ range n, h (X i ω) - ∫ x, h x ∂Q) := (rfl)

/-- If the control takes a single value on the sample, the regression estimator is the plain
average. -/
theorem _root_.MeasureTheory.Measure.regressionEstimator_of_forall_eq (Q : Measure α)
    {f h : α → ℝ} {X : ℕ → Ω → α} {n : ℕ} {ω : Ω} {c : ℝ} (hc : ∀ i ∈ range n, h (X i ω) = c) :
    Q.regressionEstimator f h X n ω = (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) := by
  rw [Measure.regressionEstimator_def, cvCoeffHat_of_forall_eq hc, zero_mul, sub_zero]

/-- For a constant control the regression estimator is the plain average. -/
@[simp]
theorem _root_.MeasureTheory.Measure.regressionEstimator_const (Q : Measure α) (f : α → ℝ)
    (c : ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    Q.regressionEstimator f (fun _ ↦ c) X n ω = (n : ℝ)⁻¹ * ∑ i ∈ range n, f (X i ω) :=
  Q.regressionEstimator_of_forall_eq fun _ _ ↦ rfl

/-- For an affine function `a + b h` of a control that takes two different values on the sample, the
regression estimator is `a + b ∫ h dQ`. If `Q` is a probability measure and `h` is integrable, this
is the integral of `a + b h`. -/
theorem _root_.MeasureTheory.Measure.regressionEstimator_const_add_const_mul (Q : Measure α)
    {h : α → ℝ} (a b : ℝ) {X : ℕ → Ω → α} {n : ℕ} {ω : Ω} {i j : ℕ} (hi : i < n) (hj : j < n)
    (hij : h (X i ω) ≠ h (X j ω)) :
    Q.regressionEstimator (fun x ↦ a + b * h x) h X n ω = a + b * ∫ x, h x ∂Q := by
  rw [Measure.regressionEstimator_def, cvCoeffHat_const_add_const_mul a b hi hj hij,
    inv_mul_sum_const_add_const_mul a b (Nat.ne_zero_of_lt hi)]
  ring

/-! ### Asymptotics -/

variable [MeasurableSpace Ω] [MeasurableSpace Ω']

omit [MeasurableSpace α] in
/-- The estimated control variate coefficient of `n` samples is almost everywhere measurable if `f`
and `h` are along these samples. -/
theorem aemeasurable_cvCoeffHat {P : Measure Ω} {f h : α → ℝ} {X : ℕ → Ω → α} {n : ℕ}
    (hf : ∀ i ∈ range n, AEMeasurable (fun ω ↦ f (X i ω)) P)
    (hh : ∀ i ∈ range n, AEMeasurable (fun ω ↦ h (X i ω)) P) :
    AEMeasurable (cvCoeffHat f h X n) P := by
  have hmean {g : α → ℝ} (hg : ∀ i ∈ range n, AEMeasurable (fun ω ↦ g (X i ω)) P) {i : ℕ}
      (hi : i ∈ range n) :
      AEMeasurable (fun ω ↦ g (X i ω) - (n : ℝ)⁻¹ * ∑ k ∈ range n, g (X k ω)) P :=
    (hg i hi).sub ((aemeasurable_fun_sum _ hg).const_mul _)
  rw [funext (cvCoeffHat_def f h X n)]
  exact (aemeasurable_fun_sum _ fun i hi ↦ (hmean hf hi).mul (hmean hh hi)).div
    (aemeasurable_fun_sum _ fun i hi ↦ (hmean hh hi).pow_const 2)

/-- The regression estimator from `n` samples is almost everywhere measurable if `f` and `h` are
along these samples. -/
theorem _root_.MeasureTheory.Measure.aemeasurable_regressionEstimator (Q : Measure α)
    {P : Measure Ω} {f h : α → ℝ} {X : ℕ → Ω → α} {n : ℕ}
    (hf : ∀ i ∈ range n, AEMeasurable (fun ω ↦ f (X i ω)) P)
    (hh : ∀ i ∈ range n, AEMeasurable (fun ω ↦ h (X i ω)) P) :
    AEMeasurable (Q.regressionEstimator f h X n) P := by
  rw [funext (Q.regressionEstimator_def f h X n)]
  exact ((aemeasurable_fun_sum _ hf).const_mul _).sub
    ((aemeasurable_cvCoeffHat hf hh).mul (((aemeasurable_fun_sum _ hh).const_mul _).sub_const _))

variable {P : Measure Ω} {Q : Measure α} {f h : α → ℝ} {X : ℕ → Ω → α}

/-- For a control that is almost surely constant, all estimated coefficients are almost surely
`0`. -/
private theorem ae_cvCoeffHat_eq_zero {c : ℝ} (hc : ∀ᵐ x ∂Q, h x = c)
    (hX : ∀ i, HasLaw (X i) Q P) : ∀ᵐ ω ∂P, ∀ n, cvCoeffHat f h X n ω = 0 := by
  have hi (i : ℕ) : ∀ᵐ ω ∂P, h (X i ω) = c := by
    rw [← (hX i).map_eq] at hc
    exact ae_of_ae_map (hX i).aemeasurable hc
  filter_upwards [ae_all_iff.2 hi] with ω hω n
  exact cvCoeffHat_of_forall_eq fun i _ ↦ hω i

/-- The consistency for a control of nonzero variance. -/
private theorem tendsto_cvCoeffHat_ae_of_variance_ne_zero [IsProbabilityMeasure Q]
    (hh : MemLp h 2 Q) (hf : Integrable f Q) (hfh : Integrable (fun x ↦ f x * h x) Q)
    (hv : variance h Q ≠ 0) (hX : ∀ i, HasLaw (X i) Q P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ cvCoeffHat f h X n ω) atTop
      (𝓝 (covariance f h Q / variance h Q)) := by
  have hh₁ := hh.integrable one_le_two
  have hcovE : ∫ x, f x * h x ∂Q - (∫ x, f x ∂Q) * ∫ x, h x ∂Q = covariance f h Q := by
    rw [covariance_eq_integral_mul_add hf hh₁ hfh, probReal_univ]
    simp only [Pi.mul_apply]
    ring
  filter_upwards [ae_tendsto_sampleMean_of_hasLaw hX hindep hf,
    ae_tendsto_sampleMean_of_hasLaw hX hindep hh₁,
    ae_tendsto_sampleMean_of_hasLaw hX hindep hfh,
    ae_tendsto_sampleMean_of_hasLaw hX hindep (hh.integrable_mul hh)] with ω h1 h2 h3 h4
  simp only [smul_eq_mul] at h1 h2 h3 h4
  have hcov := h3.sub (h1.mul h2)
  have hvar := h4.sub (h2.mul h2)
  rw [hcovE] at hcov
  rw [← covariance_eq_sub hh hh, covariance_self hh.aemeasurable] at hvar
  refine (hcov.div hvar hv).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ)⁻¹ ≠ 0 := by positivity
  simp only [Pi.div_apply, Pi.mul_apply]
  rw [cvCoeffHat_def, ← inv_mul_sum_range_sub_mul_sub (fun i ↦ f (X i ω)) (fun i ↦ h (X i ω)),
    ← inv_mul_sum_range_sub_mul_sub (fun i ↦ h (X i ω)) (fun i ↦ h (X i ω)),
    mul_div_mul_left _ _ hn']
  simp only [sq]

/-- **Strong consistency of the estimated control variate coefficient.** Let `h` be square
integrable, and `f` and `f h` integrable. For pairwise independent samples of law `Q`, the
least-squares coefficient converges almost surely to the optimal coefficient `Cov(f, h) / Var h`.
When `Var h = 0` both are `0`. -/
theorem _root_.MeasureTheory.MemLp.tendsto_cvCoeffHat_ae (hh : MemLp h 2 Q) (hf : Integrable f Q)
    (hfh : Integrable (fun x ↦ f x * h x) Q) (hX : ∀ i, HasLaw (X i) Q P)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ cvCoeffHat f h X n ω) atTop
      (𝓝 (covariance f h Q / variance h Q)) := by
  have hhm (i : ℕ) : AEStronglyMeasurable h (P.map (X i)) := (hX i).map_eq ▸ hh.aestronglyMeasurable
  -- A control that is almost surely constant.
  have hdeg {c : ℝ} (hv : variance h Q = 0) (hc : ∀ᵐ x ∂Q, h x = c) :
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ cvCoeffHat f h X n ω) atTop
        (𝓝 (covariance f h Q / variance h Q)) := by
    filter_upwards [ae_cvCoeffHat_eq_zero (f := f) hc hX] with ω hω
    simp only [hω, hv, div_zero, tendsto_const_nhds]
  by_cases h0 : ∀ᵐ ω ∂P, h (X 0 ω) = 0
  · have hQ : h =ᵐ[Q] 0 := by
      rw [← eLpNorm_eq_zero_iff two_ne_zero, ← (hX 0).map_eq,
        eLpNorm_map_measure (hhm 0) (hX 0).aemeasurable]
      exact (eLpNorm_congr_ae h0).trans eLpNorm_zero
    exact hdeg (by rw [variance_congr hQ, variance_zero]) hQ
  -- Otherwise the independence of two samples makes `P`, and hence `Q`, a probability measure.
  have : IsProbabilityMeasure P :=
    MemLp.isProbabilityMeasure_of_indepFun _ (h ∘ X 1) two_ne_zero ENNReal.ofNat_ne_top
      ((hX 0).memLp_comp hh) h0 ((hindep zero_ne_one).comp₀ (hX 0).aemeasurable
        (hX 1).aemeasurable (hhm 0).aemeasurable (hhm 1).aemeasurable)
  have : IsProbabilityMeasure Q := (hX 0).isProbabilityMeasure_iff.1 inferInstance
  by_cases hv : variance h Q = 0
  · exact hdeg hv (ae_eq_integral_of_variance_eq_zero hh hv)
  · exact tendsto_cvCoeffHat_ae_of_variance_ne_zero hh hf hfh hv hX hindep

/-- **Asymptotic normality of the regression estimator.** For square-integrable `f` and `h` and
independent samples of law `Q`, the error of the regression estimator of `∫ f dQ` with the control
`h`, multiplied by `√n`, converges in law to the centered Gaussian whose variance
`Var f - Cov(f, h)² / Var h = (1 - ρ²) Var f` is the least one a control variate coefficient can
give. When `Var h = 0` the variance reads `Var f`. -/
theorem _root_.MeasureTheory.Measure.tendstoInDistribution_regressionEstimator (Q : Measure α)
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {f h : α → ℝ} (hf : MemLp f 2 Q) (hh : MemLp h 2 Q) {X : ℕ → Ω → α} (hX : ∀ i, HasLaw (X i) Q P)
    (hindep : iIndepFun X P) {Y : Ω' → ℝ}
    (hY : HasLaw Y (gaussianReal 0
      (variance f Q - covariance f h Q ^ 2 / variance h Q).toNNReal) P') :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) * (Q.regressionEstimator f h X n ω - ∫ x, f x ∂Q)) atTop Y
      (fun _ ↦ P) P' := by
  have : IsProbabilityMeasure Q := (hX 0).isProbabilityMeasure_iff.1 inferInstance
  set β := covariance f h Q / variance h Q
  have hfm (i : ℕ) : AEMeasurable (fun ω ↦ f (X i ω)) P := ((hX i).memLp_comp hf).aemeasurable
  have hhm (i : ℕ) : AEMeasurable (fun ω ↦ h (X i ω)) P := ((hX i).memLp_comp hh).aemeasurable
  -- The estimator with the optimal coefficient obeys the central limit theorem.
  have hopt := MemLp.tendstoInDistribution_sqrt_mul_mean_sub (g := fun x ↦ f x - β * h x)
    (hf.sub (hh.const_mul β)) hX hindep
    (by rwa [variance_sub_covariance_div_variance_mul hf hh])
  -- The error of the control is bounded in probability, and the coefficient is consistent.
  have hbdd := (hh.tendstoInDistribution_sqrt_mul_mean_sub hX hindep
    (Y := id) (P' := gaussianReal 0 (variance h Q).toNNReal) .id).isBoundedInProbabilityAlong
  have hcoef : TendstoInMeasure P (fun n ω ↦ β - cvCoeffHat f h X n ω) atTop 0 := by
    refine tendstoInMeasure_of_tendsto_ae
      (fun n ↦ ((aemeasurable_cvCoeffHat (fun i _ ↦ hfm i)
        fun i _ ↦ hhm i).const_sub β).aestronglyMeasurable) ?_
    filter_upwards [hh.tendsto_cvCoeffHat_ae (hf.integrable one_le_two) (hf.integrable_mul hh) hX
      fun i j hij ↦ hindep.indepFun hij] with ω hω
    simpa [β] using hω.const_sub β
  have hrem := tendstoInProbability_iff_tendstoInMeasure.1
    (hbdd.smul_tendstoInProbability_zero (tendstoInProbability_iff_tendstoInMeasure.2 hcoef))
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hopt ?_ fun n ↦ ?_
  · refine hrem.congr (fun n ↦ .of_forall fun ω ↦ ?_) .rfl
    simp only [Pi.sub_apply, smul_eq_mul, Measure.regressionEstimator_def, sum_sub_distrib,
      ← mul_sum]
    rw [integral_sub (hf.integrable one_le_two) ((hh.integrable one_le_two).const_mul β),
      integral_const_mul]
    ring
  · exact ((Q.aemeasurable_regressionEstimator (fun i _ ↦ hfm i)
      fun i _ ↦ hhm i).sub_const _).const_mul _

end TauCeti
