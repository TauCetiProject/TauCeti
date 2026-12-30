/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
public import TauCeti.Probability.ConditionalProbability

/-!
# Localizing Lᵖ comparisons to conditional probabilities

A homogeneous comparison of two Lᵖ seminorms can be tested after conditioning on
events of positive finite mass in a smaller σ-algebra, provided the trimmed measure
is σ-finite. For martingale estimates the smaller σ-algebra can be the initial level,
so conditioning preserves all later martingale identities.
-/

public section

open ProbabilityTheory
open scoped ENNReal

namespace MeasureTheory

/-- An Lᵖ comparison under every conditional probability on a finite positive event of
a σ-finite sub-σ-algebra holds with the same constant under the original measure. -/
theorem eLpNorm_le_mul_of_forall_cond {Ω E G : Type*} {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [TopologicalSpace E] [ENorm E] [TopologicalSpace.PseudoMetrizableSpace E]
    [TopologicalSpace G] [ENorm G] {f : Ω → E} {g : Ω → G} {p C : ℝ≥0∞}
    (hm : m ≤ m₀) [SigmaFinite (μ.trim hm)]
    (h : ∀ s : Set Ω, MeasurableSet[m] s → μ s ≠ 0 → μ s ≠ ∞ →
      eLpNorm f p μ[|s] ≤ C * eLpNorm g p μ[|s]) :
    eLpNorm f p μ ≤ C * eLpNorm g p μ := by
  have he := eLpNorm_restrict_iUnion_of_directed (μ := μ) (p := p) f
    (monotone_spanningSets (μ.trim hm)).directed_le
  rw [iUnion_spanningSets, Measure.restrict_univ] at he
  rw [he]
  refine iSup_le fun k ↦ ?_
  let s := spanningSets (μ.trim hm) k
  have hs : μ s ≠ ∞ := (measure_spanningSets_trim_lt_top hm μ k).ne
  rcases eq_or_ne (μ s) 0 with hz | hz
  · rw [Measure.restrict_eq_zero.mpr hz]
    simp
  refine le_trans ?_ (mul_le_mul_right
    (eLpNorm_mono_measure g (Measure.restrict_le_self (s := s))) C)
  rw [← measure_smul_cond hs, eLpNorm_smul_measure_of_ne_zero hz,
    eLpNorm_smul_measure_of_ne_zero hz, smul_eq_mul, smul_eq_mul, mul_left_comm C]
  exact mul_le_mul_right (h s (measurableSet_spanningSets _ k) hz hs) _

end MeasureTheory
