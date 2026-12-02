/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.StrongLaw
public import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Self-normalized importance sampling

A ratio of weighted sums estimates the mean under an unnormalized finite target. Scaling all
target weights by a positive finite constant preserves the ratio at all sample sizes almost surely.
The numerator and denominator sample averages obey the strong law under absolute continuity.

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
  (∑ i ∈ Finset.range n, (p.rnDeriv q (X i ω)).toReal * f (X i ω)) /
    ∑ i ∈ Finset.range n, (p.rnDeriv q (X i ω)).toReal

omit [MeasurableSpace Ω] in
/-- The estimator is the ratio of the weighted sum to the total weight. -/
theorem snisEstimator_def (p q : Measure α) (f : α → ℝ) (X : ℕ → Ω → α)
    (n : ℕ) (ω : Ω) : snisEstimator p q f X n ω =
  (∑ i ∈ Finset.range n, (p.rnDeriv q (X i ω)).toReal * f (X i ω)) /
    ∑ i ∈ Finset.range n, (p.rnDeriv q (X i ω)).toReal := by
  rw [snisEstimator]

private theorem ae_comp_of_hasLaw {Y : Ω → α} (hY : HasLaw Y q P) {r : α → Prop}
    (hr : ∀ᵐ x ∂q, r x) : ∀ᵐ ω ∂P, r (Y ω) := by
  apply ae_of_ae_map (p := r) hY.aemeasurable
  rwa [hY.map_eq]

/-- Positive finite rescaling of the target preserves every sample-size estimate almost surely. -/
theorem ae_snisEstimator_smul [IsFiniteMeasure p] [p.HaveLebesgueDecomposition q]
    (hX : ∀ i, HasLaw (X i) q P) (f : α → ℝ) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) :
    ∀ᵐ ω ∂P, ∀ n, snisEstimator (c • p) q f X n ω = snisEstimator p q f X n ω := by
  have hw (i : ℕ) : ∀ᵐ ω ∂P, (c • p).rnDeriv q (X i ω) = c * p.rnDeriv q (X i ω) := by
    exact ae_comp_of_hasLaw (hX i) (rnDeriv_smul_left_of_ne_top p q hc')
  filter_upwards [ae_all_iff.2 hw] with ω hω
  intro n
  simp only [snisEstimator, hω, ENNReal.toReal_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (ENNReal.toReal_ne_zero.mpr ⟨hc, hc'⟩)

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
      exact ae_comp_of_hasLaw (hX i) (rnDeriv_zero _)
    filter_upwards [ae_all_iff.2 hw] with ω hω
    simp [snisEstimator, hω]
  have hnum := TauCeti.Probability.strong_law_ae_real_comp_of_hasLaw hX hind
    ((integrable_toReal_rnDeriv_mul_iff hpq).2 hf)
  rw [integral_toReal_rnDeriv_mul hpq] at hnum
  have hden := TauCeti.Probability.strong_law_ae_real_comp_of_hasLaw hX hind
    (integrable_toReal_rnDeriv (μ := p) (ν := q))
  rw [integral_toReal_rnDeriv hpq] at hden
  filter_upwards [hnum, hden] with ω hn hd
  apply (hn.div hd (ENNReal.toReal_ne_zero.mpr ⟨by simpa using hp, measure_ne_top _ _⟩)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [snisEstimator, div_div_div_cancel_right₀, Nat.cast_ne_zero.mpr hn.ne']

end ProbabilityTheory
