/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Completion
import Mathlib.MeasureTheory.Function.AlmostCompactRange

/-!
# Compact approximation in the metric completion

A finite measure `μ` on a nonempty pseudometric space `E` with measurable open sets that is
concentrated on a separable set `S` (meaning `μ S = μ univ`, with no measurability assumption on
`S`) makes the canonical inclusion `E → UniformSpace.Completion E` almost everywhere strongly
measurable, and therefore admits nonempty compact subsets of `UniformSpace.Completion E` whose
preimage complements have arbitrarily small `μ`-measure
(`TopologicalSpace.IsSeparable.exists_isCompact_nonempty_completion_preimage_compl_lt`).

## Main results

* `TopologicalSpace.IsSeparable.exists_isCompact_nonempty_completion_preimage_compl_lt`: a finite
  measure on a nonempty pseudometric space concentrated on a separable set has nonempty compact
  subsets of the metric completion whose preimage complements have arbitrarily small measure.
-/

public section

open MeasureTheory Set
open scoped ENNReal

/-- For a finite measure `μ` on a nonempty pseudometric space `E` concentrated on a separable set
`S` (meaning `μ S = μ univ`, with no measurability assumption on `S`), every `ε > 0` admits a
nonempty compact subset `K ⊆ UniformSpace.Completion E` whose preimage complement has
`μ`-measure `< ε`. -/
theorem TopologicalSpace.IsSeparable.exists_isCompact_nonempty_completion_preimage_compl_lt
    {E : Type*} [PseudoMetricSpace E] [Nonempty E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {S : Set E}
    (hS : TopologicalSpace.IsSeparable S) (hμS : μ S = μ univ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set (UniformSpace.Completion E), IsCompact K ∧ K.Nonempty ∧
      μ (((↑) : E → UniformSpace.Completion E) ⁻¹' Kᶜ) < ε := by
  have hμcl_eq : μ (closure S) = μ univ :=
    le_antisymm (measure_mono (subset_univ _)) (hμS ▸ measure_mono subset_closure)
  have hμcl : μ (closure S)ᶜ = 0 := by
    rw [measure_compl isClosed_closure.measurableSet (measure_ne_top μ _), hμcl_eq, tsub_self]
  have hι : AEStronglyMeasurable ((↑) : E → UniformSpace.Completion E) μ :=
    (UniformSpace.Completion.continuous_coe E).comp_aestronglyMeasurable
      (aestronglyMeasurable_id_of_isSeparable hS.closure hμcl)
  obtain ⟨K, hK, hKμ⟩ := hι.exists_isCompact_measure_preimage_compl_le μ hε
  let x₀ : UniformSpace.Completion E := (Classical.arbitrary E : UniformSpace.Completion E)
  exact ⟨insert x₀ K, hK.insert x₀, insert_nonempty x₀ K,
    (measure_mono (preimage_mono (compl_subset_compl.2 (subset_insert x₀ K)))).trans_lt
      (by simpa only [preimage_compl] using hKμ)⟩
