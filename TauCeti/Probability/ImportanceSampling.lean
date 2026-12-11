/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Combination
public import TauCeti.Probability.HasLaw
public import TauCeti.Probability.StrongLaw
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Self-normalized importance sampling

A ratio of weighted sums estimates the mean under an unnormalized finite target. Scaling all
target weights by a positive finite constant preserves the ratio at all sample sizes almost surely.
The ratio converges to the normalized mean of the absolutely continuous part of the target.
Under absolute continuity this is the normalized target mean.

## References

* Art B. Owen, *Monte Carlo theory, methods and examples*, Chapter 9, §9.2, Theorem 9.2.
-/

public section

open MeasureTheory Measure Filter
open scoped ENNReal Topology Function

namespace ProbabilityTheory

variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  {p q : Measure α} {P : Measure Ω} {X : ℕ → Ω → α}

/-- Self-normalized importance sampling using the real Radon–Nikodym weights. -/
noncomputable def snisEstimator (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α)
    (n : ℕ) (ω : Ω) : ℝ :=
  (Finset.range n).centerMass (fun i ↦ (p.rnDeriv q (X i ω)).toReal) (fun i ↦ f (X i ω))

omit [MeasurableSpace Ω] in
/-- The estimator is the ratio of the weighted sum to the total weight. -/
theorem snisEstimator_def (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α)
    (n : ℕ) (ω : Ω) : snisEstimator p q f X n ω =
  (∑ i ∈ Finset.range n, (p.rnDeriv q (X i ω)).toReal * f (X i ω)) /
    ∑ i ∈ Finset.range n, (p.rnDeriv q (X i ω)).toReal := by
  simp only [snisEstimator, Finset.centerMass, smul_eq_mul, div_eq_inv_mul]

omit [MeasurableSpace Ω] in
/-- The empty sample gives zero. -/
@[simp] theorem snisEstimator_zero (f : α → ℝ) (ω : Ω) : snisEstimator p q f X 0 ω = 0 := by
  simp [snisEstimator_def]

omit [MeasurableSpace Ω] in
/-- Every sample gives zero for the zero observable. -/
@[simp] theorem snisEstimator_zero_observable (n : ℕ) (ω : Ω) :
    snisEstimator p q (fun _ ↦ 0) X n ω = 0 := by
  simp [snisEstimator_def]

omit [MeasurableSpace Ω] in
/-- A constant observable is reproduced whenever the total real weight is nonzero. -/
theorem snisEstimator_const (m : ℝ) (n : ℕ) (ω : Ω)
    (hw : ∑ i ∈ Finset.range n, (p.rnDeriv q (X i ω)).toReal ≠ 0) :
    snisEstimator p q (fun _ ↦ m) X n ω = m :=
  Finset.centerMass_const hw m

omit [MeasurableSpace Ω] in
/-- Centering the observable centers the estimate when the total real weight is nonzero. -/
theorem snisEstimator_sub_const (f : α → ℝ) (m : ℝ) (n : ℕ) (ω : Ω)
    (hw : ∑ i ∈ Finset.range n, (p.rnDeriv q (X i ω)).toReal ≠ 0) :
    snisEstimator p q f X n ω - m = snisEstimator p q (fun x ↦ f x - m) X n ω := by
  simp only [snisEstimator_def, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp

/-- Each finite-sample estimate is almost everywhere measurable under the common sample law. -/
theorem aemeasurable_snisEstimator {f : α → ℝ} (hX : ∀ i, HasLaw (X i) q P)
    (hf : AEMeasurable (fun x ↦ (p.rnDeriv q x).toReal * f x) q) (n : ℕ) :
    AEMeasurable (snisEstimator p q f X n) P := by
  simp only [funext (snisEstimator_def p q f X n)]
  apply AEMeasurable.div
  · refine Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_
    have hm : AEMeasurable (fun x ↦ (p.rnDeriv q x).toReal * f x) (P.map (X i)) := by
      rwa [(hX i).map_eq]
    exact hm.comp_aemeasurable (hX i).aemeasurable
  · exact Finset.aemeasurable_fun_sum _ fun i _ ↦
      ((p.measurable_rnDeriv q).ennreal_toReal.comp_aemeasurable (hX i).aemeasurable)

/-- Positive finite rescaling of the target preserves every sample-size estimate almost surely. -/
theorem ae_snisEstimator_smul [IsFiniteMeasure p] [p.HaveLebesgueDecomposition q]
    (hX : ∀ i, HasLaw (X i) q P) (f : α → ℝ) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ n, snisEstimator (c • p) q f X n ω = snisEstimator p q f X n ω := by
  have hw (i : ℕ) : ∀ᵐ ω ∂P, (c • p).rnDeriv q (X i ω) = c * p.rnDeriv q (X i ω) := by
    apply (hX i).ae (p := fun x ↦ (c • p).rnDeriv q x = c * p.rnDeriv q x)
    simpa only [Filter.EventuallyEq, Pi.smul_apply, smul_eq_mul] using
      rnDeriv_smul_left_of_ne_top p q hc'
  filter_upwards [ae_all_iff.2 hw] with ω hω
  intro n
  unfold snisEstimator
  refine (Finset.centerMass_congr_weights (w' := c.toReal • fun i ↦ (p.rnDeriv q (X i ω)).toReal)
    (fun i _ ↦ ?_)).trans (Finset.centerMass_smul_left _ _ (ENNReal.toReal_ne_zero.mpr ⟨hc, hc'⟩))
  simp only [hω, ENNReal.toReal_mul, Pi.smul_apply, smul_eq_mul]

/-- For pairwise independent samples with proposal law, the ratio converges almost surely to the
normalized target mean. For the zero target the ratio and the stated limit both vanish. -/
theorem ae_tendsto_snisEstimator [IsFiniteMeasure p] [IsProbabilityMeasure q] (hpq : p ≪ q)
    {f : α → ℝ} (hf : Integrable f p) (hX : ∀ i, HasLaw (X i) q P)
    (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ snisEstimator p q f X n ω) atTop
      (𝓝 ((∫ x, f x ∂p) / p.real Set.univ)) := by
  by_cases hp : p = 0
  · subst p
    have hw (i : ℕ) : ∀ᵐ ω ∂P, (0 : Measure α).rnDeriv q (X i ω) = 0 := by
      apply (hX i).ae (p := fun x ↦ (0 : Measure α).rnDeriv q x = 0)
      simpa only [Filter.EventuallyEq, Pi.zero_apply] using rnDeriv_zero q
    filter_upwards [ae_all_iff.2 hw] with ω hω
    simp [snisEstimator_def, hω]
  have hnum := TauCeti.Probability.strong_law_ae_comp_of_hasLaw hX hind
    ((integrable_toReal_rnDeriv_mul_iff hpq).2 hf)
  simp only [smul_eq_mul, ← div_eq_inv_mul, integral_toReal_rnDeriv_mul hpq] at hnum
  have hden := TauCeti.Probability.strong_law_ae_comp_of_hasLaw hX hind
    (integrable_toReal_rnDeriv (μ := p) (ν := q))
  simp only [smul_eq_mul, ← div_eq_inv_mul, integral_toReal_rnDeriv hpq] at hden
  filter_upwards [hnum, hden] with ω hn hd
  let : NeZero p := ⟨hp⟩
  have hmass : p.real Set.univ ≠ 0 := measureReal_univ_ne_zero
  apply (hn.div hd hmass).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [snisEstimator_def, div_div_div_cancel_right₀, Nat.cast_ne_zero.mpr hn.ne']

/-- A proposal cannot distinguish the target from its absolutely continuous part. One
almost-sure event gives equality of the estimates at all sample sizes. -/
theorem ae_snisEstimator_withDensity_rnDeriv [SigmaFinite q]
    (hX : ∀ i, HasLaw (X i) q P) (f : α → ℝ) :
    ∀ᵐ ω ∂P, ∀ n, snisEstimator (q.withDensity (p.rnDeriv q)) q f X n ω =
      snisEstimator p q f X n ω := by
  have hw (i : ℕ) : ∀ᵐ ω ∂P,
      (q.withDensity (p.rnDeriv q)).rnDeriv q (X i ω) = p.rnDeriv q (X i ω) :=
    (hX i).ae (p := fun x ↦ (q.withDensity (p.rnDeriv q)).rnDeriv q x = p.rnDeriv q x)
      (rnDeriv_withDensity q (measurable_rnDeriv p q))
  filter_upwards [ae_all_iff.2 hw] with ω hω n
  simp only [snisEstimator_def, hω]

/-- With a finite target and a probability proposal, the ratio converges to the normalized
mean of the absolutely continuous part of the target. For a completely singular target it
converges to zero, with the same division-by-zero convention as the estimator. -/
theorem ae_tendsto_snisEstimator_withDensity_rnDeriv [IsFiniteMeasure p] [IsProbabilityMeasure q]
    {f : α → ℝ} (hf : Integrable f (q.withDensity (p.rnDeriv q)))
    (hX : ∀ i, HasLaw (X i) q P) (hind : Pairwise ((· ⟂ᵢ[P] ·) on X)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ snisEstimator p q f X n ω) atTop
      (𝓝 ((∫ x, f x ∂q.withDensity (p.rnDeriv q)) /
        (q.withDensity (p.rnDeriv q)).real Set.univ)) := by
  let r := q.withDensity (p.rnDeriv q)
  have : IsFiniteMeasure r := isFiniteMeasure_of_le p (withDensity_rnDeriv_le p q)
  have hlim := ae_tendsto_snisEstimator (p := r) (withDensity_absolutelyContinuous _ _) hf hX hind
  filter_upwards [hlim, ae_snisEstimator_withDensity_rnDeriv (p := p) hX f] with ω hω heq
  exact hω.congr (heq ·)

/-- For a probability target with positive accessible mass, the limiting ratio equals the
target mean exactly when the centered observable integrates to zero on the singular part. -/
theorem integral_div_withDensity_rnDeriv_eq_iff [IsProbabilityMeasure p] [IsProbabilityMeasure q]
    {f : α → ℝ} (hf : Integrable f p) (hm : (q.withDensity (p.rnDeriv q)).real Set.univ ≠ 0) :
    (∫ x, f x ∂q.withDensity (p.rnDeriv q)) / (q.withDensity (p.rnDeriv q)).real Set.univ =
        (∫ x, f x ∂p) ↔
      (∫ x, f x - (∫ y, f y ∂p) ∂p.singularPart q) = 0 := by
  let r := q.withDensity (p.rnDeriv q)
  let s := p.singularPart q
  have hr : r ≤ p := withDensity_rnDeriv_le p q
  have hs : s ≤ p := singularPart_le p q
  have : IsFiniteMeasure r := isFiniteMeasure_of_le p hr
  have : IsFiniteMeasure s := isFiniteMeasure_of_le p hs
  have he : r + s = p := rnDeriv_add_singularPart p q
  have hi : (∫ x, f x ∂r) + (∫ x, f x ∂s) = ∫ x, f x ∂p := by
    rw [← integral_add_measure (hf.mono_measure hr) (hf.mono_measure hs), he]
  have hmass : r.real Set.univ + s.real Set.univ = 1 := by
    rw [← measureReal_add_apply, he, measureReal_def, measure_univ, ENNReal.toReal_one]
  change (∫ x, f x ∂r) / r.real Set.univ = _ ↔ (∫ x, _ ∂s) = 0
  rw [div_eq_iff hm, integral_sub (hf.mono_measure hs) (integrable_const _),
    integral_const, smul_eq_mul]
  constructor <;> intro h <;> nlinarith only [h, hi, congrArg (fun x ↦ (∫ y, f y ∂p) * x) hmass]

end ProbabilityTheory
