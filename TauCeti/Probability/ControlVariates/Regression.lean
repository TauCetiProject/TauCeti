/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.Moments.Covariance.Basic
public import TauCeti.Probability.Process.BlockAverage.Limit
import TauCeti.Probability.Process.BlockAverage.Measurable
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Moments.Sample.Studentized

/-!
# Regression estimation with one fitted control variate

For a response and a control with a known mean, fit their least-squares slope on the same
sample used to estimate the response mean. The coefficient converges almost surely to the
population slope under pairwise independence. For independent observations the adjusted
estimate has the same limiting Gaussian law as if the population slope were known.

* `TauCeti.cvCoeffHat` computes the sample slope from empirical first and second moments.
* `TauCeti.regressionEstimator` adjusts the sample mean using this fitted coefficient.
* `TauCeti.tendstoInDistribution_regressionEstimator` proves the central limit theorem
  including the case of zero control variance. The conclusion concerns convergence in law.
  It does not require finite-sample integrability of the fitted coefficient.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, chapter 8, equation (8.34).
-/

public section

open MeasureTheory ProbabilityTheory Filter Real
open scoped Topology ENNReal

namespace TauCeti

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  {Q : Measure α} {P : Measure Ω} {X : ℕ → Ω → α} {f h : α → ℝ}

open Probability

/-- Least-squares slope estimated from the same observations as the adjusted mean.
The value is zero when the empirical variance vanishes. -/
noncomputable def cvCoeffHat (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  (prefixAverage (fun i ↦ (fun x ↦ f x * h x) ∘ X i) n ω -
      prefixAverage (fun i ↦ f ∘ X i) n ω * prefixAverage (fun i ↦ h ∘ X i) n ω) /
    (prefixAverage (fun i ↦ (fun x ↦ h x ^ 2) ∘ X i) n ω -
      (prefixAverage (fun i ↦ h ∘ X i) n ω) ^ 2)

omit [MeasurableSpace α] [MeasurableSpace Ω] in
/-- Expand the sample slope as the ratio of empirical centered moments. -/
theorem cvCoeffHat_def (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    cvCoeffHat f h X n ω =
      (prefixAverage (fun i ↦ (fun x ↦ f x * h x) ∘ X i) n ω -
        prefixAverage (fun i ↦ f ∘ X i) n ω * prefixAverage (fun i ↦ h ∘ X i) n ω) /
      (prefixAverage (fun i ↦ (fun x ↦ h x ^ 2) ∘ X i) n ω -
        (prefixAverage (fun i ↦ h ∘ X i) n ω) ^ 2) := (rfl)

/-- The regression estimate of the target mean, using a control with known mean. -/
noncomputable def regressionEstimator (Q : Measure α) (f h : α → ℝ)
    (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  prefixAverage (fun i ↦ f ∘ X i) n ω -
    cvCoeffHat f h X n ω * (prefixAverage (fun i ↦ h ∘ X i) n ω - ∫ x, h x ∂Q)

omit [MeasurableSpace Ω] in
/-- The fitted estimate subtracts the product of the fitted slope and the control error. -/
theorem regressionEstimator_def (Q : Measure α) (f h : α → ℝ)
    (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    regressionEstimator Q f h X n ω = prefixAverage (fun i ↦ f ∘ X i) n ω -
      cvCoeffHat f h X n ω * (prefixAverage (fun i ↦ h ∘ X i) n ω - ∫ x, h x ∂Q) := (rfl)

omit [MeasurableSpace α] [MeasurableSpace Ω] in
private theorem sum_centered_mul (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    (∑ i ∈ Finset.range n, (f (X i ω) - prefixAverage (fun j ↦ f ∘ X j) n ω) *
      (h (X i ω) - prefixAverage (fun j ↦ h ∘ X j) n ω)) =
    (∑ i ∈ Finset.range n, f (X i ω) * h (X i ω)) -
      (∑ i ∈ Finset.range n, f (X i ω)) * (∑ i ∈ Finset.range n, h (X i ω)) / n := by
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [prefixAverage_comp_apply, sub_mul, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

omit [MeasurableSpace α] [MeasurableSpace Ω] in
/-- The raw-moment ratio equals the least-squares slope with both variables centered
at their sample means. This includes constant samples and the empty sample. -/
theorem cvCoeffHat_eq_sum_div_sum (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    cvCoeffHat f h X n ω =
      (∑ i ∈ Finset.range n, (f (X i ω) - prefixAverage (fun j ↦ f ∘ X j) n ω) *
        (h (X i ω) - prefixAverage (fun j ↦ h ∘ X j) n ω)) /
      (∑ i ∈ Finset.range n, (h (X i ω) - prefixAverage (fun j ↦ h ∘ X j) n ω) ^ 2) := by
  by_cases hn : n = 0
  · simp [hn, cvCoeffHat, prefixAverage_apply]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [pow_two, sum_centered_mul]
  rw [cvCoeffHat_def]
  simp only [prefixAverage_comp_apply, pow_two]
  symm
  rw [← div_div_div_cancel_right₀ hn']
  congr 1 <;> field_simp

/-- For a nonconstant control, the empirical coefficient tends almost surely to the
variance-minimizing coefficient. Only pairwise independence is needed. -/
private theorem tendsto_cvCoeffHat_ae_of_ne_zero [IsProbabilityMeasure Q]
    (hf : MemLp f 2 Q) (hh : MemLp h 2 Q) (hvar : variance h Q ≠ 0)
    (hX : ∀ i, HasLaw (X i) Q P) (hind : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ cvCoeffHat f h X n ω) atTop
      (𝓝 (covariance f h Q / variance h Q)) := by
  have hf' := hf.integrable (by norm_num)
  have hh' := hh.integrable (by norm_num)
  have hfh : Integrable (fun x ↦ f x * h x) Q := hf.integrable_mul hh
  have hh2 : Integrable (fun x ↦ h x ^ 2) Q := hh.integrable_sq
  filter_upwards [prefixAverage_strongLaw hX hind hf', prefixAverage_strongLaw hX hind hh',
    prefixAverage_strongLaw hX hind hfh, prefixAverage_strongLaw hX hind hh2]
    with ω h1 h2 h3 h4
  rw [covariance_eq_sub hf hh, variance_eq_sub hh]
  rw [variance_eq_sub hh] at hvar
  exact (h3.sub (h1.mul h2)).div (h4.sub (h2.pow 2)) hvar

private theorem ae_cvCoeffHat_zero [IsProbabilityMeasure Q]
    (hh : MemLp h 2 Q) (hvar : variance h Q = 0) (hX : ∀ i, HasLaw (X i) Q P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, cvCoeffHat f h X n ω = 0 := by
  let c := ∫ x, h x ∂Q
  have hall (i : ℕ) : ∀ᵐ ω ∂P, h (X i ω) = c := by
    apply ae_of_ae_map (p := fun x ↦ h x = c) (hX i).aemeasurable
    rw [(hX i).map_eq]
    exact ae_eq_integral_of_variance_eq_zero hh hvar
  filter_upwards [ae_all_iff.2 hall] with ω hw
  intro n
  by_cases hn : n = 0
  · simp [hn, cvCoeffHat, prefixAverage_apply]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp [cvCoeffHat, prefixAverage_apply, Fintype.expect_eq_sum_div_card, hw,
    mul_div_cancel_left₀ _ hn']

/-- The sample slope converges to the population slope, including for a constant control. -/
theorem tendsto_cvCoeffHat_ae [IsProbabilityMeasure Q]
    (hf : MemLp f 2 Q) (hh : MemLp h 2 Q)
    (hX : ∀ i, HasLaw (X i) Q P) (hind : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ cvCoeffHat f h X n ω) atTop
      (𝓝 (covariance f h Q / variance h Q)) := by
  by_cases hvar : variance h Q = 0
  · filter_upwards [ae_cvCoeffHat_zero (f := f) hh hvar hX] with ω hw
    simp [hw, hvar]
  exact tendsto_cvCoeffHat_ae_of_ne_zero hf hh hvar hX hind

/-- With pairwise independent observations the adjusted estimate converges almost surely
to the target mean, even if the fitted coefficient lacks a finite expectation. -/
theorem tendsto_regressionEstimator_ae [IsProbabilityMeasure Q]
    (hf : MemLp f 2 Q) (hh : MemLp h 2 Q)
    (hX : ∀ i, HasLaw (X i) Q P) (hind : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ regressionEstimator Q f h X n ω) atTop (𝓝 (∫ x, f x ∂Q)) := by
  filter_upwards [prefixAverage_strongLaw hX hind (hf.integrable (by norm_num)),
    prefixAverage_strongLaw hX hind (hh.integrable (by norm_num)),
    tendsto_cvCoeffHat_ae hf hh hX hind] with ω ha hb hc
  simpa only [sub_self, mul_zero, sub_zero, regressionEstimator] using
    ha.sub (hc.mul (hb.sub (tendsto_const_nhds (x := ∫ x, h x ∂Q))))

omit [MeasurableSpace α] in
/-- The fitted slope is a.e. measurable whenever the sampled responses and controls are. -/
@[fun_prop] theorem aemeasurable_cvCoeffHat (n : ℕ)
    (hf : ∀ i : Fin n, AEMeasurable (f ∘ X i) P)
    (hh : ∀ i : Fin n, AEMeasurable (h ∘ X i) P) :
    AEMeasurable (cvCoeffHat f h X n) P := by
  have a := prefixAverage_aemeasurable (X := fun i ↦ f ∘ X i) n hf
  have b := prefixAverage_aemeasurable (X := fun i ↦ h ∘ X i) n hh
  have c := prefixAverage_aemeasurable (X := fun i ↦ (fun x ↦ f x * h x) ∘ X i) n
    (fun i ↦ (hf i).mul (hh i))
  have d := prefixAverage_aemeasurable (X := fun i ↦ (fun x ↦ h x ^ 2) ∘ X i) n
    (fun i ↦ (hh i).pow_const 2)
  exact (c.sub (a.mul b)).div (d.sub (b.pow_const 2))

/-- The adjusted sample mean is a.e. measurable under the same coordinatewise hypotheses
as its fitted slope. The known control mean is a constant on the sample space. -/
@[fun_prop] theorem aemeasurable_regressionEstimator (Q : Measure α) (n : ℕ)
    (hf : ∀ i : Fin n, AEMeasurable (f ∘ X i) P)
    (hh : ∀ i : Fin n, AEMeasurable (h ∘ X i) P) :
    AEMeasurable (regressionEstimator Q f h X n) P :=
  (prefixAverage_aemeasurable n hf).sub ((aemeasurable_cvCoeffHat n hf hh).mul
    ((prefixAverage_aemeasurable n hh).sub_const _))

private theorem scaled_control_error [IsProbabilityMeasure Q]
    (hf : MemLp f 2 Q) (hh : MemLp h 2 Q)
    (hX : ∀ i, HasLaw (X i) Q P) (hind : iIndepFun X P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      (√n * (prefixAverage (fun i ↦ h ∘ X i) n ω - ∫ x, h x ∂Q)) *
        (covariance f h Q / variance h Q - cvCoeffHat f h X n ω)) atTop (fun _ ↦ 0) := by
  have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure
  let b := covariance f h Q / variance h Q
  let V := fun n ω ↦ b - cvCoeffHat f h X n ω
  have hm (n : ℕ) : AEMeasurable (V n) P :=
    (aemeasurable_cvCoeffHat n (fun i ↦ ((hX i).memLp_comp hf).aemeasurable)
      (fun i ↦ ((hX i).memLp_comp hh).aemeasurable)).const_sub _
  have hv : TendstoInMeasure P V atTop (fun _ ↦ 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm n).aestronglyMeasurable)
    filter_upwards [tendsto_cvCoeffHat_ae hf hh hX (fun _ _ hij ↦ hind.indepFun hij)] with ω hw
    simpa only [b, sub_self] using (tendsto_const_nhds (x := b)).sub hw
  have hv' := (prefixAverage_clt hh hX hind).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop) hv hm
  simp only [mul_zero] at hv'
  exact hv'.tendstoInMeasure_const

omit [MeasurableSpace Ω] in
private theorem adjusted_mean_identity [IsProbabilityMeasure Q] (hf : MemLp f 2 Q)
    (hh : MemLp h 2 Q) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) (b : ℝ) :
    √n * (regressionEstimator Q f h X n ω - ∫ x, f x ∂Q) -
      √n * (prefixAverage (fun i ↦ (fun x ↦ f x - b * h x) ∘ X i) n ω - ∫ x, f x - b * h x ∂Q) =
    (√n * (prefixAverage (fun i ↦ h ∘ X i) n ω - ∫ x, h x ∂Q)) * (b - cvCoeffHat f h X n ω) := by
  rw [integral_sub (hf.integrable (by norm_num)) ((hh.integrable (by norm_num)).const_mul b),
    integral_const_mul]
  simp only [regressionEstimator, prefixAverage_apply, Fintype.expect_eq_sum_div_card,
    Function.comp_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

/-- The regression estimate based on an estimated control coefficient has the Gaussian
limit of the optimally adjusted sample mean. Only second moments of the two observables
are required. The variance formula includes almost surely constant controls. -/
theorem tendstoInDistribution_regressionEstimator [IsProbabilityMeasure Q]
    (hf : MemLp f 2 Q) (hh : MemLp h 2 Q)
    (hX : ∀ i, HasLaw (X i) Q P) (hind : iIndepFun X P) :
    have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √n * (regressionEstimator Q f h X n ω - ∫ x, f x ∂Q))
      atTop id (fun _ ↦ P)
        (gaussianReal 0 (variance f Q - covariance f h Q ^ 2 / variance h Q).toNNReal) := by
  have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure
  let b := covariance f h Q / variance h Q
  have hg : MemLp (fun x ↦ f x - b * h x) 2 Q := hf.sub (hh.const_mul b)
  rw [← variance_residual hf hh]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (prefixAverage_clt hg hX hind) ?_ ?_
  · have he :
        (fun (n : ℕ) ω ↦ √n * (regressionEstimator Q f h X n ω - ∫ x, f x ∂Q)) -
        (fun (n : ℕ) ω ↦ √n * (prefixAverage (fun i ↦ (fun x ↦ f x - b * h x) ∘ X i) n ω -
          ∫ x, f x - b * h x ∂Q)) =
        fun (n : ℕ) ω ↦ (√n * (prefixAverage (fun i ↦ h ∘ X i) n ω - ∫ x, h x ∂Q)) *
          (b - cvCoeffHat f h X n ω) := by
      exact funext fun n ↦ funext fun ω ↦ adjusted_mean_identity hf hh X n ω b
    rw [he]
    exact scaled_control_error hf hh hX hind
  · intro n
    exact ((aemeasurable_regressionEstimator Q n
      (fun i ↦ ((hX i).memLp_comp hf).aemeasurable)
      (fun i ↦ ((hX i).memLp_comp hh).aemeasurable)).sub_const _).const_mul _

end TauCeti
