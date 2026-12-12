/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ConditionalProbability
public import TauCeti.Probability.HasLaw
import TauCeti.Algebra.BigOperators.Field

/-!
# Stratified sampling

The estimate weights each stratum's sample average by its mass. For a finite measure,
sampling from the conditional laws gives an unbiased estimate when every positive-mass stratum
is sampled. With pairwise independent draws, its variance is the sum of the weighted within-stratum
variances divided by the respective sample sizes. The bias identity gives the contribution of
unsampled strata and characterizes unbiasedness for every integrable observable. Proportional
allocation removes the between-stratum variance. The Neyman bound, its excess identity and
equality criterion compare allocations at fixed total sample size.

See Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 8, equations (8.7) and (8.8).
-/

public section

open MeasureTheory
open scoped ENNReal Function

open ProbabilityTheory

namespace TauCeti.Probability

variable {α Ω ι : Type*} [MeasurableSpace α] [Fintype ι]

/-- The stratified sample average, indexed by the observations actually drawn in each stratum. -/
noncomputable def stratifiedEstimator (Q : Measure α) (s : α → ι) (n : ι → ℕ)
    (X : (i : (h : ι) × Fin (n h)) → Ω → α) (f : α → ℝ) : Ω → ℝ :=
  ∑ i, fun ω ↦ (Q.real (s ⁻¹' {i.1}) / n i.1) * f (X i ω)

/-- The estimate is the weighted sum of the realized draws. -/
@[simp] theorem stratifiedEstimator_apply (Q : Measure α) (s : α → ι) (n : ι → ℕ)
    (X : (i : (h : ι) × Fin (n h)) → Ω → α) (f : α → ℝ) (ω : Ω) :
    stratifiedEstimator Q s n X f ω =
      ∑ i : (h : ι) × Fin (n h), Q.real (s ⁻¹' {i.1}) / n i.1 * f (X i ω) := by
  simp only [stratifiedEstimator, Finset.sum_apply]

variable [MeasurableSpace Ω] {Q : Measure α}
  {P : Measure Ω} {s : α → ι} {n : ι → ℕ}
  {X : (i : (h : ι) × Fin (n h)) → Ω → α} {f : α → ℝ}

omit [Fintype ι] in
private theorem memLp_stratifiedDraw {p : ℝ≥0∞} (hf : MemLp f p Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P) (i : (h : ι) × Fin (n h)) :
    MemLp (fun ω ↦ Q.real (s ⁻¹' {i.1}) / n i.1 * f (X i ω)) p P :=
  ((hX i).memLp_comp hf.cond).const_mul _

/-- The stratified estimator inherits every finite or infinite moment bound in the sense
of membership in the same Lᵖ space. Independence is unnecessary. -/
theorem memLp_stratifiedEstimator {p : ℝ≥0∞} (hf : MemLp f p Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P) :
    MemLp (stratifiedEstimator Q s n X f) p P := by
  unfold stratifiedEstimator
  exact memLp_finsetSum' _ fun i _ ↦ memLp_stratifiedDraw hf hX i

/-- Integrability of the observable suffices for integrability of its stratified estimate. -/
theorem integrable_stratifiedEstimator (hf : Integrable f Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P) :
    Integrable (stratifiedEstimator Q s n X f) P :=
  memLp_one_iff_integrable.mp (memLp_stratifiedEstimator (memLp_one_iff_integrable.mpr hf) hX)

/-- The population integral minus the mean stratified estimate is the weighted sum of
the conditional means of exactly those strata from which no draws were taken. -/
theorem integral_sub_integral_stratifiedEstimator [IsFiniteMeasure Q]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hs : Measurable s) (hf : Integrable f Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P) :
    (∫ x, f x ∂Q) - (∫ ω, stratifiedEstimator Q s n X f ω ∂P) =
      ∑ h ∈ Finset.univ.filter (fun h ↦ n h = 0),
        Q.real (s ⁻¹' {h}) * ∫ x, f x ∂cond Q (s ⁻¹' {h}) := by
  classical
  have hi (h : ι) : Integrable f (cond Q (s ⁻¹' {h})) := hf.cond
  have hmean : (∫ ω, stratifiedEstimator Q s n X f ω ∂P) =
      ∑ i : (h : ι) × Fin (n h), (Q.real (s ⁻¹' {i.1}) / n i.1) *
        ∫ x, f x ∂cond Q (s ⁻¹' {i.1}) := by
    simp only [stratifiedEstimator_apply]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_const_mul, ← (hX i).integral_comp (hi _).aestronglyMeasurable]
      simp only [Function.comp_def]
    · intro i _
      exact memLp_one_iff_integrable.mp
        (memLp_stratifiedDraw (memLp_one_iff_integrable.mpr hf) hX i)
  rw [← sum_measureReal_smul_integral_cond_fiber hs hf, hmean, Fintype.sum_sigma,
    ← Finset.sum_sub_distrib, Finset.sum_filter]
  simp only [smul_eq_mul]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hz : n h = 0 <;> simp [hz, nsmul_eq_mul, div_mul_eq_mul_div, mul_div_cancel₀]

/-- The expectation of a stratified estimate is the population integral when every
positive-mass stratum is sampled and each draw has its stratum's conditional law. -/
theorem integral_stratifiedEstimator [IsFiniteMeasure Q]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hs : Measurable s) (hn : ∀ h, Q (s ⁻¹' {h}) ≠ 0 → n h ≠ 0) (hf : Integrable f Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P) :
    ∫ ω, stratifiedEstimator Q s n X f ω ∂P = ∫ x, f x ∂Q := by
  classical
  have hb := integral_sub_integral_stratifiedEstimator hs hf hX
  have hz (h : ι) (hh : h ∈ Finset.univ.filter (fun k ↦ n k = 0)) :
      Q.real (s ⁻¹' {h}) * (∫ x, f x ∂cond Q (s ⁻¹' {h})) = 0 := by
    have hmass : Q (s ⁻¹' {h}) = 0 := by
      by_contra hm
      exact hn h hm (Finset.mem_filter.mp hh).2
    simp [measureReal_def, hmass]
  rw [Finset.sum_eq_zero hz, sub_eq_zero] at hb
  exact hb.symm

/-- Every integrable observable is estimated without bias precisely when each stratum of
nonzero population mass has at least one draw. The constant observable detects missing mass. -/
theorem forall_integral_stratifiedEstimator_eq_iff [IsFiniteMeasure Q]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (hs : Measurable s) (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P) :
    (∀ f : α → ℝ, Integrable f Q →
        (∫ ω, stratifiedEstimator Q s n X f ω ∂P) = ∫ x, f x ∂Q) ↔
      ∀ h, Q (s ⁻¹' {h}) ≠ 0 → n h ≠ 0 := by
  classical
  refine ⟨?_, fun hn f hf ↦ integral_stratifiedEstimator hs hn hf hX⟩
  intro hall h hmass hzero
  have hlaw (k : ι) : Q.real (s ⁻¹' {k}) * (∫ _ : α, (1 : ℝ) ∂cond Q (s ⁻¹' {k})) =
      Q.real (s ⁻¹' {k}) := by
    by_cases hk : Q (s ⁻¹' {k}) = 0
    · simp [measureReal_def, hk]
    have := cond_isProbabilityMeasure hk
    simp
  have hb := integral_sub_integral_stratifiedEstimator hs (integrable_const (1 : ℝ)) hX
  rw [hall _ (integrable_const _), sub_self] at hb
  simp_rw [hlaw] at hb
  have hmem : h ∈ Finset.univ.filter (fun k ↦ n k = 0) := Finset.mem_filter.mpr
    ⟨Finset.mem_univ h, hzero⟩
  have hone := Finset.single_le_sum (f := fun k ↦ Q.real (s ⁻¹' {k}))
    (fun k _ ↦ measureReal_nonneg) hmem
  rw [← hb] at hone
  apply hmass
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm hone measureReal_nonneg)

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
    exact hf.cond.aemeasurable.const_mul _
  rw [stratifiedEstimator, IndepFun.variance_sum]
  · rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro h _
    have hv (j : Fin (n h)) : variance (fun ω ↦ c h * f (X ⟨h, j⟩ ω)) P =
        c h ^ 2 * variance f (cond Q (s ⁻¹' {h})) := by
      rw [variance_const_mul]
      exact congrArg (c h ^ 2 * ·) ((hX ⟨h, j⟩).variance_comp hf.cond.aemeasurable)
    -- Fold the per-stratum coefficient before applying the draw-wise variance formula.
    change ∑ j : Fin (n h), variance (fun ω ↦ c h * f (X ⟨h, j⟩ ω)) P = _
    simp only [hv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases hz : n h = 0
    · simp [c, hz]
    · dsimp [c]
      field_simp
  · intro i _
    exact memLp_stratifiedDraw hf hX i
  · intro i _ j _ hij
    exact (hind hij).comp₀ (hX i).aemeasurable (hX j).aemeasurable (hm i) (hm j)

/-- Under proportional allocation, the exact variance gain is the weighted sum of squared
differences between stratum means and the population integral, divided by `N`. When `Q` is a
probability measure and `N > 0`, this compares sampling variances at the same sample size. -/
theorem variance_div_sub_variance_stratifiedEstimator_of_proportional [IsFiniteMeasure Q]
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
    have hc : MemLp f 2 (cond Q (s ⁻¹' {h})) := hf.cond
    have hg : MemLp g 2 (cond Q (s ⁻¹' {h})) := hc.sub (memLp_const m)
    rw [← variance_sub_const hc.aestronglyMeasurable m, variance_eq_sub hg]
    have hm : (∫ x, g x ∂cond Q (s ⁻¹' {h})) = (∫ x, f x ∂cond Q (s ⁻¹' {h})) - m := by
      simp [g, integral_sub (hc.integrable (by norm_num)) (integrable_const m)]
    rw [hm]
    simp only [Pi.pow_apply]
    ring
  rw [variance_stratifiedEstimator hf hX hind]
  simp_rw [he]
  rw [← Finset.sum_div, ← sub_div, variance_eq_integral hf.aemeasurable]
  -- Express the population variance as the integral of the same centered observable.
  change ((∫ x, g x ^ 2 ∂Q) - _) / _ = _
  rw [← sum_measureReal_smul_integral_cond_fiber hs hi, ← Finset.sum_sub_distrib]
  simp only [smul_eq_mul]
  exact congrArg (· / (N : ℝ)) (Finset.sum_congr rfl fun h _ ↦ hv h)

/-- Under proportional allocation the variance is at most `variance f Q / N`. For a probability
measure `Q` and positive `N`, this is the variance of an ordinary sample mean of size `N`. -/
theorem variance_stratifiedEstimator_le_of_proportional [IsFiniteMeasure Q]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (hs : Measurable s) (hf : MemLp f 2 Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P) (hind : Pairwise ((· ⟂ᵢ[P] ·) on X))
    {N : ℕ} (hn : ∀ h, (n h : ℝ) = N * Q.real (s ⁻¹' {h})) :
    variance (stratifiedEstimator Q s n X f) P ≤ variance f Q / N := by
  apply sub_nonneg.mp
  rw [variance_div_sub_variance_stratifiedEstimator_of_proportional hs hf hX hind hn]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
    (Nat.cast_nonneg N)

/-- The Neyman weight of a stratum is its mass times its conditional standard deviation. -/
noncomputable def neymanWeight (Q : Measure α) (s : α → ι) (f : α → ℝ) (h : ι) : ℝ :=
  Q.real (s ⁻¹' {h}) * √(variance f (cond Q (s ⁻¹' {h})))

omit [Fintype ι] in
@[simp] theorem neymanWeight_apply (Q : Measure α) (s : α → ι) (f : α → ℝ) (h : ι) :
    neymanWeight Q s f h = Q.real (s ⁻¹' {h}) * √(variance f (cond Q (s ⁻¹' {h}))) := by
  rw [neymanWeight]

/-- The excess over Neyman's bound is the sum of squared deviations from the common
weight per draw, with each squared deviation divided by its stratum's draw count.
Unsampled strata are allowed when their weighted standard deviation is zero. -/
theorem variance_stratifiedEstimator_sub_neyman
    (hn : ∀ h, n h = 0 → neymanWeight Q s f h = 0)
    (hf : MemLp f 2 Q) (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    variance (stratifiedEstimator Q s n X f) P -
      (∑ h, neymanWeight Q s f h) ^ 2 / (∑ h, (n h : ℝ)) =
    ∑ h, (neymanWeight Q s f h -
      ((∑ k, neymanWeight Q s f k) /
        (∑ k, (n k : ℝ))) * n h) ^ 2 / n h := by
  let a := neymanWeight Q s f
  let N := ∑ h, (n h : ℝ)
  let A := ∑ h, a h
  classical
  let I := Finset.univ.filter fun h ↦ n h ≠ 0
  have extend (g : ι → ℝ) (hg : ∀ h, n h = 0 → g h = 0) : ∑ h ∈ I, g h = ∑ h, g h := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro h _ hnot
    exact hg h (by simpa [I] using hnot)
  have excess := Finset.sum_sq_div_sub_sq_sum_div I (a := a) (b := fun h ↦ (n h : ℝ))
    (fun h hh ↦ Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hh).2)
  rw [extend a hn, extend (fun h ↦ (n h : ℝ)) (fun h hz ↦ by simp [hz]),
    extend (fun h ↦ a h ^ 2 / n h) (fun h hz ↦ by simp [hz]),
    extend (fun h ↦ (a h - (A / N) * n h) ^ 2 / n h) (fun h hz ↦ by simp [hz])] at excess
  rw [variance_stratifiedEstimator hf hX hind]
  simpa only [A, N, a, neymanWeight_apply, mul_pow, Real.sq_sqrt (variance_nonneg _ _)] using excess

/-- Neyman's lower bound for the variance at a given total sample size. -/
theorem sq_sum_div_le_variance_stratifiedEstimator
    (hn : ∀ h, n h = 0 → neymanWeight Q s f h = 0)
    (hf : MemLp f 2 Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    (∑ h, neymanWeight Q s f h) ^ 2 / (∑ h, (n h : ℝ)) ≤
      variance (stratifiedEstimator Q s n X f) P := by
  apply sub_nonneg.mp
  rw [variance_stratifiedEstimator_sub_neyman hn hf hX hind]
  exact Finset.sum_nonneg fun h _ ↦ div_nonneg (sq_nonneg _) (Nat.cast_nonneg (n h))

/-- Neyman allocation attains the lower bound. The common ratio is expressed without division
so an unsampled stratum may have zero weighted standard deviation. -/
theorem variance_stratifiedEstimator_of_neyman_allocation (hf : MemLp f 2 Q)
    (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) {r : ℝ}
    (hr : ∀ h, neymanWeight Q s f h = r * n h) :
    variance (stratifiedEstimator Q s n X f) P =
      (∑ h, neymanWeight Q s f h) ^ 2 / (∑ h, (n h : ℝ)) := by
  rw [variance_stratifiedEstimator hf hX hind]
  have he (h) : Q.real (s ⁻¹' {h}) ^ 2 * variance f (cond Q (s ⁻¹' {h})) / n h =
      r ^ 2 * n h := by
    rw [← Real.sq_sqrt (variance_nonneg f (cond Q (s ⁻¹' {h}))), ← mul_pow,
      ← neymanWeight_apply, hr]
    by_cases hz : n h = 0
    · simp [hz]
    · field_simp
  simp_rw [he, hr]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_pow]
  by_cases hz : (∑ h, (n h : ℝ)) = 0
  · simp [hz]
  · field_simp

/-- Equality in Neyman's bound is equivalent to a common weighted standard deviation per draw.
This formulation includes zero draws and an identically zero allocation. -/
theorem variance_stratifiedEstimator_eq_neyman_iff
    (hn : ∀ h, n h = 0 → neymanWeight Q s f h = 0)
    (hf : MemLp f 2 Q) (hX : ∀ i, HasLaw (X i) (cond Q (s ⁻¹' {i.1})) P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    variance (stratifiedEstimator Q s n X f) P =
      (∑ h, neymanWeight Q s f h) ^ 2 / (∑ h, (n h : ℝ)) ↔
      ∃ r : ℝ, ∀ h, neymanWeight Q s f h = r * n h := by
  let a := neymanWeight Q s f
  refine ⟨fun heq ↦ ?_, fun ⟨r, hr⟩ ↦
    variance_stratifiedEstimator_of_neyman_allocation hf hX hind hr⟩
  let r := (∑ h, a h) / (∑ h, (n h : ℝ))
  have hsum : ∑ h, (a h - r * n h) ^ 2 / n h = 0 :=
    (variance_stratifiedEstimator_sub_neyman hn hf hX hind).symm.trans (sub_eq_zero.mpr heq)
  have terms := (Finset.sum_eq_zero_iff_of_nonneg fun h _ ↦
    div_nonneg (sq_nonneg (a h - r * n h)) (Nat.cast_nonneg (n h))).mp hsum
  refine ⟨r, fun h ↦ ?_⟩
  by_cases hz : n h = 0
  · rw [hn h hz, hz, Nat.cast_zero, mul_zero]
  · have hc : (n h : ℝ) ≠ 0 := by exact_mod_cast hz
    have hsq := (div_eq_zero_iff.mp (terms h (Finset.mem_univ h))).resolve_right hc
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

end TauCeti.Probability
