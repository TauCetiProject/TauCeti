/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic

/-!
# Support of a graph plan

At points of continuity the graph over the support of the source measure lies in the support
of the graph plan. This transfers properties of the support of a coupling to pointwise
statements about a transport map.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren 338, Springer 2009, Lemma 12.2.
-/

public section

open MeasureTheory

namespace TauCeti

/-- If an a.e. measurable map `T` is continuous at a point `x` of the support of `μ`, then
`(x, T x)` belongs to the support of its graph plan. -/
theorem mk_mem_support_graphPlan {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] {T : X → Y} {μ : Measure X} {x : X}
    (hT : AEMeasurable T μ) (hx : x ∈ μ.support) (hTx : ContinuousAt T x) :
    (x, T x) ∈ (graphPlan T μ).support := by
  rw [graphPlan_def]
  exact Measure.mem_support_map_of_continuousAt (aemeasurable_prodMk_self hT)
    (continuousAt_id.prodMk hTx) hx

end TauCeti
