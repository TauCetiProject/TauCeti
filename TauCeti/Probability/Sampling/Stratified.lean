/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance

/-!
# Stratified sampling

The stratified estimate weights the average of each stratum by its mass. Sampling from
the conditional laws gives an unbiased estimate. With pairwise independent draws its variance
is the sum of the weighted within-stratum variances divided by the respective sample sizes.

See Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 8, equations (8.7) and (8.8).
-/

public section

open MeasureTheory
open scoped ENNReal Function

namespace ProbabilityTheory

variable {α Ω ι : Type*} [MeasurableSpace α] [Fintype ι]

/-- The stratified sample average, indexed by the observations actually drawn in each stratum. -/
noncomputable def stratifiedEstimator (Q : Measure α) (s : α → ι) (n : ι → ℕ)
    (X : (i : (h : ι) × Fin (n h)) → Ω → α) (f : α → ℝ) : Ω → ℝ :=
  ∑ i, fun ω ↦ (Q.real (s ⁻¹' {i.1}) / n i.1) * f (X i ω)

/-- The estimate is the weighted sum of the realized draws. -/
theorem stratifiedEstimator_apply (Q : Measure α) (s : α → ι) (n : ι → ℕ)
    (X : (i : (h : ι) × Fin (n h)) → Ω → α) (f : α → ℝ) (ω : Ω) :
    stratifiedEstimator Q s n X f ω =
      ∑ i : (h : ι) × Fin (n h), Q.real (s ⁻¹' {i.1}) / n i.1 * f (X i ω) := by
  simp only [stratifiedEstimator, Finset.sum_apply]

private theorem memLp_cond_of_memLp {Q : Measure α} {A : Set α} {f : α → ℝ}
    (hf : MemLp f 2 Q) : MemLp f 2 (cond Q A) := by
  by_cases h : Q A = 0
  · simp [cond_eq_zero_of_meas_eq_zero h]
  · exact (hf.restrict A).smul_measure (ENNReal.inv_ne_top.mpr h)

variable [MeasurableSpace Ω] {Q : Measure α}
  {P : Measure Ω} {s : α → ι} {n : ι → ℕ}
  {X : (i : (h : ι) × Fin (n h)) → Ω → α} {f : α → ℝ}

private theorem integrable_cond_of_integrable {A : Set α} (hf : Integrable f Q) :
    Integrable f (cond Q A) := by
  by_cases hz : Q A = 0
  · simp [cond_eq_zero_of_meas_eq_zero hz]
  · exact hf.restrict.smul_measure (ENNReal.inv_ne_top.mpr hz)

private theorem sum_integral_cond_fiber [IsFiniteMeasure Q]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (hs : Measurable s) (hf : Integrable f Q) :
    ∑ h, Q.real (s ⁻¹' {h}) * ∫ x, f x ∂cond Q (s ⁻¹' {h}) = ∫ x, f x ∂Q := by
  have he (h : ι) : Integrable f (Q (s ⁻¹' {h}) • cond Q (s ⁻¹' {h})) :=
    (integrable_cond_of_integrable hf).smul_measure (measure_ne_top _ _)
  conv_rhs => rw [← sum_meas_smul_cond_fiber hs Q, integral_finsetSum_measure (fun h _ ↦ he h)]
  simp [integral_smul_measure, measureReal_def]

/-- The expectation of a stratified estimate is the population mean as long as every stratum
is sampled and each draw has its stratum's conditional law. -/
theorem integral_stratifiedEstimator [IsFiniteMeasure Q]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hs : Measurable s) (hn : ∀ h, n h ≠ 0) (hf : Integrable f Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P) :
    ∫ ω, stratifiedEstimator Q s n X f ω ∂P = ∫ x, f x ∂Q := by
  have hi (h : ι) : Integrable f (cond Q (s ⁻¹' {h})) := integrable_cond_of_integrable hf
  calc
    _ = ∑ i : (h : ι) × Fin (n h), (Q.real (s ⁻¹' {i.1}) / n i.1) *
        ∫ x, f x ∂cond Q (s ⁻¹' {i.1}) := by
      simp only [stratifiedEstimator, Finset.sum_apply]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [integral_const_mul, ← (hX i).integral_comp (hi _).aestronglyMeasurable]
        rfl
      · intro i _
        exact ((hX i).integrable_comp (hi _)).const_mul _
    _ = ∑ h, Q.real (s ⁻¹' {h}) * ∫ x, f x ∂cond Q (s ⁻¹' {h}) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro h _
      simp [hn h, nsmul_eq_mul, div_mul_eq_mul_div, mul_div_cancel₀]
    _ = _ := sum_integral_cond_fiber hs hf

/-- For pairwise independent draws, the sampling variance is the sum of the within-stratum
variances scaled by squared masses and inverse sample sizes. -/
theorem variance_stratifiedEstimator (hf : MemLp f 2 Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    variance (stratifiedEstimator Q s n X f) P =
      ∑ h, Q.real (s ⁻¹' {h}) ^ 2 * variance f (cond Q (s ⁻¹' {h})) / n h := by
  let c := fun h ↦ Q.real (s ⁻¹' {h}) / n h
  have hm (i : (h : ι) × Fin (n h)) : AEMeasurable (fun x ↦ c i.1 * f x) (P.map (X i)) := by
    rw [(hX i).map_eq]
    exact (memLp_cond_of_memLp hf).aemeasurable.const_mul _
  rw [stratifiedEstimator, IndepFun.variance_sum]
  · rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro h _
    have hv (j : Fin (n h)) : variance (fun ω ↦ c h * f (X ⟨h, j⟩ ω)) P =
        c h ^ 2 * variance f (cond Q (s ⁻¹' {h})) := by
      rw [variance_const_mul, ← covariance_self, ← covariance_self]
      · rw [(hX ⟨h, j⟩).covariance_fun_comp (memLp_cond_of_memLp hf).aemeasurable
        (memLp_cond_of_memLp hf).aemeasurable]
      · exact (memLp_cond_of_memLp hf).aemeasurable
      · exact ((hX ⟨h, j⟩).memLp_comp (memLp_cond_of_memLp hf)).aemeasurable
    change ∑ j : Fin (n h), variance (fun ω ↦ c h * f (X ⟨h, j⟩ ω)) P = _
    simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hz : n h = 0
    · simp [c, hz]
    · dsimp [c]
      field_simp
  · intro i _
    exact ((hX i).memLp_comp (memLp_cond_of_memLp hf)).const_mul _
  · intro i _ j _ hij
    exact (hind hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable (hm i) (hm j)

/-- Under proportional allocation, the exact variance gain is the weighted sum of squared
differences between stratum means and the population integral, divided by `N`. When `Q` is a
probability measure, `N` is the total sample size. -/
theorem variance_sub_variance_stratifiedEstimator_of_proportional [IsFiniteMeasure Q]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (hs : Measurable s) (hf : MemLp f 2 Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P) (hind : Pairwise ((· ⟂ᵢ[P] ·) on X))
    {N : ℕ} (hn : ∀ h, (n h : ℝ) = N * Q.real (s ⁻¹' {h})) :
    variance f Q / N - variance (stratifiedEstimator Q s n X f) P =
      (∑ h, Q.real (s ⁻¹' {h}) * ((∫ x, f x ∂cond Q (s ⁻¹' {h})) - ∫ x, f x ∂Q) ^ 2) / N := by
  let m := ∫ x, f x ∂Q
  let g := fun x ↦ f x - m
  have hi : Integrable (fun x ↦ g x ^ 2) Q := (hf.sub (memLp_const m)).integrable_sq
  have he (h : ι) : Q.real (s ⁻¹' {h}) ^ 2 * variance f (cond Q (s ⁻¹' {h})) / n h =
      Q.real (s ⁻¹' {h}) * variance f (cond Q (s ⁻¹' {h})) / N := by
    rw [hn]
    by_cases hz : Q.real (s ⁻¹' {h}) = 0
    · simp [hz]
    · field_simp
  have hv (h : ι) : Q.real (s ⁻¹' {h}) * ∫ x, g x ^ 2 ∂cond Q (s ⁻¹' {h}) -
      Q.real (s ⁻¹' {h}) * variance f (cond Q (s ⁻¹' {h})) =
      Q.real (s ⁻¹' {h}) * ((∫ x, f x ∂cond Q (s ⁻¹' {h})) - m) ^ 2 := by
    by_cases hz : Q (s ⁻¹' {h}) = 0
    · simp [measureReal_def, hz]
    have := cond_isProbabilityMeasure hz
    have hc : MemLp f 2 (cond Q (s ⁻¹' {h})) := memLp_cond_of_memLp hf
    have hg : MemLp g 2 (cond Q (s ⁻¹' {h})) := hc.sub (memLp_const m)
    rw [← variance_sub_const hc.aestronglyMeasurable m, variance_eq_sub hg]
    have hm : (∫ x, g x ∂cond Q (s ⁻¹' {h})) = (∫ x, f x ∂cond Q (s ⁻¹' {h})) - m := by
      simp [g, integral_sub (hc.integrable (by norm_num)) (integrable_const m)]
    rw [hm]
    change _ * _ - _ * ((∫ x, g x ^ 2 ∂_) - _) = _
    ring
  rw [variance_stratifiedEstimator hf hX hind]
  simp_rw [he]
  rw [← Finset.sum_div, ← sub_div, variance_eq_integral hf.aemeasurable]
  change ((∫ x, g x ^ 2 ∂Q) - _) / _ = _
  rw [← sum_integral_cond_fiber hs hi, ← Finset.sum_sub_distrib]
  exact congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun h _ ↦ hv h)

/-- Under proportional allocation the variance is at most `variance f Q / N`. For a probability
measure `Q`, this is the variance of an ordinary sample mean with the same total sample size. -/
theorem variance_stratifiedEstimator_le_of_proportional [IsFiniteMeasure Q]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (hs : Measurable s) (hf : MemLp f 2 Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P) (hind : Pairwise ((· ⟂ᵢ[P] ·) on X))
    {N : ℕ} (hn : ∀ h, (n h : ℝ) = N * Q.real (s ⁻¹' {h})) :
    variance (stratifiedEstimator Q s n X f) P ≤ variance f Q / N := by
  apply sub_nonneg.mp
  rw [variance_sub_variance_stratifiedEstimator_of_proportional hs hf hX hind hn]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
    (Nat.cast_nonneg N)

/-- Neyman's lower bound for the variance at a given total sample size. -/
theorem sq_sum_le_variance_stratifiedEstimator (hn : ∀ h, 0 < n h) (hf : MemLp f 2 Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    (∑ h, Q.real (s ⁻¹' {h}) * √(variance f (cond Q (s ⁻¹' {h})))) ^ 2 / (∑ h, (n h : ℝ)) ≤
      variance (stratifiedEstimator Q s n X f) P := by
  rw [variance_stratifiedEstimator hf hX hind]
  simpa only [mul_pow, Real.sq_sqrt (variance_nonneg _ _)] using
    Finset.sq_sum_div_le_sum_sq_div Finset.univ
      (fun h ↦ Q.real (s ⁻¹' {h}) * √(variance f (cond Q (s ⁻¹' {h}))))
      (g := fun h ↦ (n h : ℝ)) (fun h _ ↦ Nat.cast_pos.mpr (hn h))

/-- Neyman allocation attains the lower bound. The common ratio is expressed without division
so the condition also covers strata with zero variance. -/
theorem variance_stratifiedEstimator_of_allocation (hn : ∀ h, 0 < n h) (hf : MemLp f 2 Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) {r : ℝ}
    (hr : ∀ h, Q.real (s ⁻¹' {h}) * √(variance f (cond Q (s ⁻¹' {h}))) = r * n h) :
    variance (stratifiedEstimator Q s n X f) P =
      (∑ h, Q.real (s ⁻¹' {h}) * √(variance f (cond Q (s ⁻¹' {h})))) ^ 2 / (∑ h, (n h : ℝ)) := by
  rw [variance_stratifiedEstimator hf hX hind]
  have he (h) : Q.real (s ⁻¹' {h}) ^ 2 * variance f (cond Q (s ⁻¹' {h})) / n h =
      r ^ 2 * n h := by
    rw [← Real.sq_sqrt (variance_nonneg f (cond Q (s ⁻¹' {h}))), ← mul_pow, hr]
    field_simp [Nat.ne_of_gt (hn h)]
  simp_rw [he, hr]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow]
  by_cases hz : (∑ h, (n h : ℝ)) = 0
  · simp [hz]
  · field_simp

end ProbabilityTheory
