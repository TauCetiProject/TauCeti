/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Process.BlockAverage.Basic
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

omit [MeasurableSpace α] [MeasurableSpace Ω] in
private theorem prefixAverage_comp_apply (f : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) :
    prefixAverage (fun i ↦ f ∘ X i) n ω = (∑ i ∈ Finset.range n, f (X i ω)) / n := by
  rw [prefixAverage_apply, Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  simp only [Function.comp_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ f (X i ω))]

/-- Least-squares slope estimated from the same observations as the adjusted mean.
The value is zero when the empirical variance vanishes. -/
@[expose] noncomputable def cvCoeffHat (f h : α → ℝ) (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  (prefixAverage (fun i ω ↦ f (X i ω) * h (X i ω)) n ω -
      prefixAverage (fun i ↦ f ∘ X i) n ω * prefixAverage (fun i ↦ h ∘ X i) n ω) /
    (prefixAverage (fun i ω ↦ h (X i ω) ^ 2) n ω - (prefixAverage (fun i ↦ h ∘ X i) n ω) ^ 2)

/-- The regression estimate of the target mean, using a control with known mean. -/
@[expose] noncomputable def regressionEstimator (Q : Measure α) (f h : α → ℝ)
    (X : ℕ → Ω → α) (n : ℕ) (ω : Ω) : ℝ :=
  prefixAverage (fun i ↦ f ∘ X i) n ω -
    cvCoeffHat f h X n ω * (prefixAverage (fun i ↦ h ∘ X i) n ω - ∫ x, h x ∂Q)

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
  change ((prefixAverage (fun i ↦ (fun x ↦ f x * h x) ∘ X i) n ω -
    prefixAverage (fun i ↦ f ∘ X i) n ω * prefixAverage (fun i ↦ h ∘ X i) n ω) /
    (prefixAverage (fun i ↦ (fun x ↦ h x ^ 2) ∘ X i) n ω -
      (prefixAverage (fun i ↦ h ∘ X i) n ω) ^ 2)) = _
  simp only [prefixAverage_comp_apply, pow_two]
  symm
  rw [← div_div_div_cancel_right₀ hn']
  congr 1 <;> field_simp

private theorem prefixAverage_strongLaw
    (hX : ∀ i, HasLaw (X i) Q P) (hind : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j)
    (hf : Integrable f Q) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ prefixAverage (fun i ↦ f ∘ X i) n ω) atTop (𝓝 (∫ x, f x ∂Q)) := by
  have hm (i : ℕ) : AEMeasurable f (P.map (X i)) := by
    rw [(hX i).map_eq]
    exact hf.aemeasurable
  have ht := strong_law_ae_real (fun i ↦ f ∘ X i) ((hX 0).integrable_comp hf)
    (fun i j hij ↦ (hind hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable (hm i) (hm j))
    (fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hm i))
  rw [(hX 0).integral_comp hf.aestronglyMeasurable] at ht
  simpa only [prefixAverage_comp_apply, Function.comp_apply] using ht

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

private theorem tendstoInMeasure_zero_of_tendstoInDistribution [IsProbabilityMeasure P]
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : ℕ → Ω → ℝ}
    (ht : TendstoInDistribution Z atTop (fun _ ↦ (0 : ℝ)) (fun _ ↦ P) P') :
    TendstoInMeasure P Z atTop (fun _ ↦ 0) := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  let F := {x : ℝ | ε ≤ dist x 0}
  have hc : IsClosed F := isClosed_le continuous_const (by fun_prop)
  have hz : P' ((fun _ : Ω' ↦ (0 : ℝ)) ⁻¹' F) = 0 := by
    simp [Set.preimage, F, hε.not_ge]
  have hb : frontier F ⊆ F := frontier_subset_closure.trans hc.closure_eq.subset
  have H := ht.tendsto_measure_preimage_of_null_frontier (s := F)
    (measure_mono_null (Set.preimage_mono hb) hz)
  rw [hz] at H
  exact H

private theorem prefixAverage_clt [IsProbabilityMeasure P]
    (hf : MemLp f 2 Q) (hX : ∀ i, HasLaw (X i) Q P) (hind : iIndepFun X P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √n * (prefixAverage (fun i ↦ f ∘ X i) n ω - ∫ x, f x ∂Q))
      atTop id (fun _ ↦ P) (gaussianReal 0 (variance f Q).toNNReal) := by
  have hm (i : ℕ) : AEMeasurable f (P.map (X i)) := by
    rw [(hX i).map_eq]
    exact hf.aemeasurable
  have hy : HasLaw id (gaussianReal 0 (variance (f ∘ X 0) P).toNNReal)
      (gaussianReal 0 (variance f Q).toNNReal) := by
    rw [← variance_map (hm 0) (hX 0).aemeasurable, (hX 0).map_eq]
    exact HasLaw.id
  have ht := tendstoInDistribution_sqrt_mul_finiteMean_sub (Z := fun i ↦ f ∘ X i) hy
    ((hX 0).memLp_comp hf) (hind.comp₀ (fun _ ↦ f) (fun i ↦ (hX i).aemeasurable) hm)
    (fun i ↦ ((hX i).identDistrib (hX 0)).comp_of_aemeasurable (hm i))
  rw [(hX 0).integral_comp hf.aestronglyMeasurable] at ht
  simpa only [prefixAverage_apply, Fintype.expect_eq_sum_div_card, finiteMean_eq_inv_smul_sum,
    Fintype.card_fin, smul_eq_mul, div_eq_inv_mul] using ht

private theorem prefixAverage_aemeasurable (hX : ∀ i, HasLaw (X i) Q P)
    (hf : Integrable f Q) (n : ℕ) : AEMeasurable (prefixAverage (fun i ↦ f ∘ X i) n) P := by
  change AEMeasurable (fun ω ↦ prefixAverage (fun i ↦ f ∘ X i) n ω) P
  simp only [prefixAverage_comp_apply]
  exact (Finset.aemeasurable_fun_sum _ fun i _ ↦
    ((hX i).integrable_comp hf).aemeasurable).div_const _

private theorem slope_aemeasurable [IsProbabilityMeasure Q] (hf : MemLp f 2 Q)
    (hh : MemLp h 2 Q) (hX : ∀ i, HasLaw (X i) Q P) (n : ℕ) :
    AEMeasurable (cvCoeffHat f h X n) P := by
  have a := prefixAverage_aemeasurable hX (hf.integrable (by norm_num)) n
  have b := prefixAverage_aemeasurable hX (hh.integrable (by norm_num)) n
  have c := prefixAverage_aemeasurable hX (hf.integrable_mul hh) n
  have d := prefixAverage_aemeasurable hX hh.integrable_sq n
  exact (c.sub (a.mul b)).div (d.sub (b.pow_const 2))

private theorem scaled_control_error [IsProbabilityMeasure Q] [IsProbabilityMeasure P]
    (hf : MemLp f 2 Q) (hh : MemLp h 2 Q)
    (hX : ∀ i, HasLaw (X i) Q P) (hind : iIndepFun X P) :
    TendstoInMeasure P (fun (n : ℕ) ω ↦
      (√n * (prefixAverage (fun i ↦ h ∘ X i) n ω - ∫ x, h x ∂Q)) *
        (covariance f h Q / variance h Q - cvCoeffHat f h X n ω)) atTop (fun _ ↦ 0) := by
  let b := covariance f h Q / variance h Q
  let V := fun n ω ↦ b - cvCoeffHat f h X n ω
  have hm (n : ℕ) : AEMeasurable (V n) P :=
    (slope_aemeasurable hf hh hX n).const_sub _
  have hv : TendstoInMeasure P V atTop (fun _ ↦ 0) := by
    apply tendstoInMeasure_of_tendsto_ae (fun n ↦ (hm n).aestronglyMeasurable)
    filter_upwards [tendsto_cvCoeffHat_ae hf hh hX (fun _ _ hij ↦ hind.indepFun hij)] with ω hw
    simpa only [b, sub_self] using (tendsto_const_nhds (x := b)).sub hw
  have hv' := (prefixAverage_clt hh hX hind).continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun z : ℝ × ℝ ↦ z.1 * z.2) (by fun_prop) hv hm
  simp only [mul_zero] at hv'
  exact tendstoInMeasure_zero_of_tendstoInDistribution hv'

private theorem variance_residual [IsProbabilityMeasure Q] (hf : MemLp f 2 Q)
    (hh : MemLp h 2 Q) :
    variance (fun x ↦ f x - (covariance f h Q / variance h Q) * h x) Q =
      variance f Q - covariance f h Q ^ 2 / variance h Q := by
  rw [variance_fun_sub hf (hh.const_mul _), covariance_const_mul_right, variance_const_mul]
  by_cases hv : variance h Q = 0
  · simp [hv]
  field_simp
  ring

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
    [IsProbabilityMeasure P] (hf : MemLp f 2 Q) (hh : MemLp h 2 Q)
    (hX : ∀ i, HasLaw (X i) Q P) (hind : iIndepFun X P) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √n * (regressionEstimator Q f h X n ω - ∫ x, f x ∂Q))
      atTop id (fun _ ↦ P)
        (gaussianReal 0 (variance f Q - covariance f h Q ^ 2 / variance h Q).toNNReal) := by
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
    have a := prefixAverage_aemeasurable hX (hf.integrable (by norm_num)) n
    have d := prefixAverage_aemeasurable hX (hh.integrable (by norm_num)) n
    exact ((a.sub ((slope_aemeasurable hf hh hX n).mul (d.sub_const _))).sub_const _).const_mul _

end TauCeti
