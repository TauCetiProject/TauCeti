/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.MetricSpace.Completion
import TauCeti.MeasureTheory.Measure.Tight.Basic

/-!
# Tightness of measures pushed into the metric completion

A finite Borel measure `μ` on a pseudometric space `E` concentrated on a separable set `S`
(meaning `μ S = μ univ`, with no measurability assumption on `S`) pushes forward to a tight
measure on the metric completion `UniformSpace.Completion E`
(`TopologicalSpace.IsSeparable.isTightMeasureSet_singleton_map_completion`).

## Main results

* `TopologicalSpace.IsSeparable.isTightMeasureSet_singleton_map_completion`: pushing a finite
  Borel measure concentrated on a separable set into `UniformSpace.Completion E` gives a tight
  measure.
-/

public section

open MeasureTheory Set

/-- Pushing a finite Borel measure on a pseudometric space concentrated on a separable set `S`
into the metric completion `UniformSpace.Completion E` yields a tight measure. -/
theorem TopologicalSpace.IsSeparable.isTightMeasureSet_singleton_map_completion {E : Type*}
    [PseudoMetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSpace (UniformSpace.Completion E)] [BorelSpace (UniformSpace.Completion E)]
    {μ : Measure E} [IsFiniteMeasure μ] {S : Set E}
    (hS : TopologicalSpace.IsSeparable S) (hμS : μ S = μ univ) :
    IsTightMeasureSet {μ.map ((↑) : E → UniformSpace.Completion E)} := by
  let ι : E → UniformSpace.Completion E := (↑)
  have hι : Continuous ι := UniformSpace.Completion.continuous_coe E
  refine (hS.image hι).closure.isTightMeasureSet_singleton ?_
  rw [Measure.map_apply hι.measurable isClosed_closure.measurableSet,
    Measure.map_apply hι.measurable .univ, preimage_univ]
  exact le_antisymm (measure_mono (subset_univ _)) <|
    hμS ▸ measure_mono fun x hx ↦ subset_closure (mem_image_of_mem ι hx)
