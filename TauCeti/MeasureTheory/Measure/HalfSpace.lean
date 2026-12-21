/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# Continuity of the measure of a moving half-space

For a finite measure on a real inner product space, the mass of an open half-space varies
continuously with its normal and offset at any parameter where the equality set is null.
This lets one apply topological existence theorems to families of cuts, even when the normal
vanishes and the offset is nonzero.
-/

public section

namespace MeasureTheory.Measure

open Filter Topology

/-- The measure of `{x | b < ⟪a, x⟫}` is jointly continuous in `(a, b)` wherever the level set
`{x | ⟪a, x⟫ = b}` has measure zero. -/
theorem continuousAt_measure_setOf_lt_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {p : E × ℝ}
    (hp : μ {x | inner ℝ p.1 x = p.2} = 0) :
    ContinuousAt (fun q : E × ℝ ↦ μ {x | q.2 < inner ℝ q.1 x}) p := by
  have hm (q : E × ℝ) : MeasurableSet {x | q.2 < inner ℝ q.1 x} :=
    (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 p) (hm p) hm ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hp] with x hx
  have hc : ContinuousAt (fun q : E × ℝ ↦ inner ℝ q.1 x) p := by fun_prop
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [hc.eventually_lt continuousAt_snd h] with q hq
    exact iff_of_false hq.not_gt h.not_gt
  · filter_upwards [continuousAt_snd.eventually_lt hc h] with q hq
    exact iff_of_true hq h

end MeasureTheory.Measure
