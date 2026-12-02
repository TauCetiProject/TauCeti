/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.MarkovChain.Filtered.Basic
import TauCeti.Probability.Kernel.Condexp

/-!
# Conditional event criteria for Markov chains

For an adapted process, the one-step conditional probabilities of measurable events
determine the Markov property relative to the given filtration. On a countable state space
with measurable singletons and a finite sample measure, it suffices to
test singletons. Integrating the conditional probabilities on each event of the history
identifies the restricted law of the next state with one kernel step from the restricted law
of the current state.

See Vincent Tassion, *Applied Stochastic Processes*, ETH Zürich, Spring 2025,
Proposition 1.4 and Remark 1.5 for the countable-state history-filtration formulation.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace TauCeti.Probability

variable {Ω S : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace S]
  {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S} {κ : Kernel S S} {μ : Measure Ω}
  [IsMarkovKernel κ]

/-- An adapted process on a finite measure space is Markov if, on every event known at time `n`,
the restricted law of the next state is one kernel step from the restricted law of the current
state. -/
theorem isMarkovChain_of_map_restrict_add_one [IsFiniteMeasure μ]
    (hX : Adapted ℱ X)
    (h : ∀ (n : ℕ) {A : Set Ω}, MeasurableSet[ℱ n] A →
      (μ.restrict A).map (X (n + 1)) = κ ∘ₘ (μ.restrict A).map (X n)) :
    IsMarkovChain ℱ X κ μ := by
  refine ⟨hX, fun n f hf ⟨C, hC⟩ => ?_⟩
  have hi : Integrable f (μ.map (X (n + 1))) :=
    ⟨hf.aestronglyMeasurable, .of_bounded (.of_forall hC)⟩
  exact μ.condExp_ae_eq_integral_of_map_restrict_eq_comp (ℱ.le n) ⟨X n, hX n, ae_eq_refl _⟩
    hX.measurable.aemeasurable (h n) hi

private theorem map_restrict_add_one_apply_eq_comp [IsFiniteMeasure μ] (hX : Adapted ℱ X)
    {n : ℕ} {A : Set Ω} (hA : MeasurableSet[ℱ n] A) {B : Set S} (hB : MeasurableSet B)
    (h : μ[(X (n + 1) ⁻¹' B).indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
      fun ω => (κ (X n ω)).real B) :
    (μ.restrict A).map (X (n + 1)) B = (κ ∘ₘ (μ.restrict A).map (X n)) B :=
  μ.map_restrict_apply_eq_comp_of_condExp_indicator (ℱ.le n) hA hB
    hX.measurable.aemeasurable hX.measurable.aemeasurable
    (hX.measurable hB).nullMeasurableSet (measure_ne_top _ _)
    (.of_forall fun _ => measure_ne_top _ _) (ae_restrict_of_ae h)

/-- An adapted process is Markov exactly when the conditional probability of entering each
measurable set at the next step agrees with the transition kernel. Taking the whole state space
among the test events forces the sample measure to be finite. -/
theorem isMarkovChain_iff_condExp_indicator (hX : Adapted ℱ X) :
    IsMarkovChain ℱ X κ μ ↔ ∀ (n : ℕ) {B : Set S}, MeasurableSet B →
      μ[(X (n + 1) ⁻¹' B).indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
        fun ω => (κ (X n ω)).real B := by
  refine ⟨fun h n B hB => ?_, fun h => ?_⟩
  · simpa only [pow_one] using h.condExp_indicator_add n 1 hB
  · have hc := h 0 MeasurableSet.univ
    simp only [preimage_univ, indicator_univ, probReal_univ] at hc
    have : IsFiniteMeasure μ := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp
      (integrable_condExp.congr hc)
    exact isMarkovChain_of_map_restrict_add_one hX fun n A hA =>
      Measure.ext fun B hB => map_restrict_add_one_apply_eq_comp hX hA hB (h n hB)

/-- For an adapted process with countably many measurable states and a finite sample measure,
the one-step conditional probabilities of singletons characterize the Markov property. -/
theorem isMarkovChain_iff_condExp_indicator_singleton [Countable S]
    [MeasurableSingletonClass S] [IsFiniteMeasure μ] (hX : Adapted ℱ X) :
    IsMarkovChain ℱ X κ μ ↔ ∀ (n : ℕ) (y : S),
      μ[(X (n + 1) ⁻¹' {y}).indicator (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
        fun ω => (κ (X n ω)).real {y} := by
  refine ⟨fun h n y => (isMarkovChain_iff_condExp_indicator hX).mp h n (measurableSet_singleton y),
    fun h => isMarkovChain_of_map_restrict_add_one hX fun n A hA => ?_⟩
  exact Measure.ext_of_singleton fun y =>
    map_restrict_add_one_apply_eq_comp hX hA (measurableSet_singleton y) (h n y)

end TauCeti.Probability
