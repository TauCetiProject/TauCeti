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

We give a continuity criterion for the measure of sets defined by a varying strict inequality.
For a finite measure on a real inner product space with measurable open sets, it shows that the
mass of an open half-space varies continuously with its normal and offset wherever the equality
set is null.
This lets one apply topological existence theorems to families of cuts, even when the normal
vanishes and the offset is nonzero.
-/

public section

namespace MeasureTheory.Measure

open Filter Topology

/-- Let `μ` be a finite measure and `p` a parameter with a countable neighbourhood basis.
Suppose `f` and `g` take values in a linear order with closed order relation and the sets
`{x | f q x < g q x}` are measurable. Their measures vary continuously at `p` if, for almost
every `x`, both sides are continuous in `q` at `p` and unequal there. -/
theorem continuousAt_measure_setOf_lt {α β γ : Type*} [MeasurableSpace α] [TopologicalSpace β]
    [LinearOrder γ] [TopologicalSpace γ] [OrderClosedTopology γ] (μ : Measure α) [IsFiniteMeasure μ]
    {p : β} [(𝓝 p).IsCountablyGenerated] {f g : β → α → γ}
    (hm : ∀ q, MeasurableSet {x | f q x < g q x})
    (hf : ∀ᵐ x ∂μ, ContinuousAt (fun q ↦ f q x) p)
    (hg : ∀ᵐ x ∂μ, ContinuousAt (fun q ↦ g q x) p)
    (hp : μ {x | f p x = g p x} = 0) :
    ContinuousAt (fun q ↦ μ {x | f q x < g q x}) p := by
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 p) (hm p) hm ?_
  filter_upwards [hf, hg, measure_eq_zero_iff_ae_notMem.1 hp] with x hfx hgx hx
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [hfx.eventually_lt hgx h] with q hq
    exact iff_of_true hq h
  · filter_upwards [hgx.eventually_lt hfx h] with q hq
    exact iff_of_false hq.not_gt h.not_gt

/-- For a finite measure `μ` on a real inner product space with measurable open sets, the measure
of `{x | b < ⟪a, x⟫}` is jointly continuous in `(a, b)` wherever the level set `{x | ⟪a, x⟫ = b}`
has measure zero. -/
theorem continuousAt_measure_setOf_lt_inner {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (μ : Measure E) [IsFiniteMeasure μ] {p : E × ℝ}
    (hp : μ {x | inner ℝ p.1 x = p.2} = 0) :
    ContinuousAt (fun q : E × ℝ ↦ μ {x | q.2 < inner ℝ q.1 x}) p := by
  refine μ.continuousAt_measure_setOf_lt (p := p) (f := fun q _ ↦ q.2)
    (g := fun q x ↦ inner ℝ q.1 x)
    (fun q ↦ ?_) (ae_of_all μ fun _ ↦ continuousAt_snd) (ae_of_all μ fun x ↦ ?_) ?_
  · exact (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  · fun_prop
  · simpa only [eq_comm] using hp

end MeasureTheory.Measure
