/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Topology.MetricSpace.Completion
import TauCeti.MeasureTheory.Constructions.Polish.SecondCountable

/-!
# A measurable limit in a standard Borel space

Let `f i` be a family of measurable functions with values in a metrizable space `X`. Mathlib's
`MeasureTheory.StronglyMeasurable.limUnder` says that the pointwise limit along a countably
generated filter, with a fixed value where the limit does not exist, is measurable if the index type
is countable and the topology of `X` is given by a complete metric.

Here completeness is weakened: it is enough that `X` is a standard Borel space, so `X` can be a
Borel subset of a Polish space, such as `ℚ`. The set of points where `f i` converges in `X` is not
used. Instead, the limit is taken in the completion of `X`, and pulled back to `X` along the
canonical map, which is a measurable embedding. The index type may be uncountable, because the limit
along the filter is also the limit along a sequence of indices.

The space of probability measures on a metrizable standard Borel space, with the topology of weak
convergence, is an example in which no complete metric is at hand.

## Main results

* `MeasureTheory.exists_measurable_forall_tendsto_eq`: a measurable function which equals the
  pointwise limit wherever it exists.
-/

public section

open Filter TopologicalSpace
open scoped Topology

/-- **A measurable limit.** Let `f i` be measurable functions with values in a standard Borel space
with a metrizable topology whose open sets are measurable, and `l` a countably generated filter on
the index type, which may be uncountable. There is a measurable function which equals the limit of
`f i a` along `l` at every point `a` where this limit exists. -/
theorem MeasureTheory.exists_measurable_forall_tendsto_eq {ι α X : Type*} [MeasurableSpace α]
    [TopologicalSpace X] [MetrizableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [StandardBorelSpace X] {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → α → X} (hf : ∀ i, Measurable (f i)) :
    ∃ g : α → X, Measurable g ∧ ∀ a x, Tendsto (fun i ↦ f i a) l (𝓝 x) → g a = x := by
  have ⟨i₀⟩ := l.nonempty_of_neBot
  cases isEmpty_or_nonempty X
  · exact ⟨f i₀, hf i₀, fun _ x ↦ isEmptyElim x⟩
  have := TauCeti.secondCountableTopology_of_standardBorelSpace X
  -- A limit along `l` is also a limit along a sequence of indices.
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  let := metrizableSpaceMetric X
  let C := UniformSpace.Completion X
  have : Nonempty C := ⟨(Classical.arbitrary X : X)⟩
  borelize C
  have hc : Continuous ((↑) : X → C) := UniformSpace.Completion.continuous_coe X
  have he : MeasurableEmbedding ((↑) : X → C) :=
    hc.measurable.measurableEmbedding (UniformSpace.Completion.coe_injective X)
  have hlim : StronglyMeasurable fun a ↦ limUnder atTop fun n ↦ (f (u n) a : C) :=
    .limUnder fun n ↦ hc.comp_stronglyMeasurable (hf (u n)).stronglyMeasurable
  refine ⟨he.invFun ∘ fun a ↦ limUnder atTop fun n ↦ (f (u n) a : C),
    he.measurable_invFun.comp hlim.measurable, fun a x hx ↦ ?_⟩
  have hx' : Tendsto (fun n ↦ (f (u n) a : C)) atTop (𝓝 x) :=
    (hc.tendsto x).comp (hx.comp hu)
  rw [Function.comp_apply, hx'.limUnder_eq, he.leftInverse_invFun x]
