/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt

/-!
# Compositions read in extended charts

If `π : M → M'` is continuous at `x`, then near the chart image of `x` the coordinate expression
of `g ∘ π` in the preferred extended chart at `x` factors through the coordinate expression
`writtenInExtChartAt I I' x π` of `π`, followed by the coordinate expression of `g` in the
preferred extended chart at `π x` (`ContinuousAt.comp_comp_extChartAt_symm_eventuallyEq`). The
function `g` takes values in an arbitrary type, and no differentiability or manifold structure is
needed.

Likewise, changing the source chart from the one at `x` to the one at `b`, and the target chart
from the one at `π x` to the one at `π b`, changes the coordinate expression of `π` near the chart
image of `x` by the two transitions of extended charts
(`ContinuousAt.writtenInExtChartAt_eventuallyEq_coordChange`). The neighbourhood on which this
holds is supplied by `ContinuousAt.eventually_extChartAt_symm_mem_source`.
-/

public section

open Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H' M']

/-- If `π : M → M'` is continuous at `x`, then near the chart image of `x` the coordinate expression
of `g ∘ π` in the preferred extended chart at `x` is the coordinate expression of `g` in the
preferred extended chart at `π x`, composed with the coordinate expression of `π`. -/
theorem ContinuousAt.comp_comp_extChartAt_symm_eventuallyEq {α : Type*} {π : M → M'} {x : M}
    (hπ : ContinuousAt π x) (g : M' → α) :
    (g ∘ π) ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x x)]
      (g ∘ (extChartAt I' (π x)).symm) ∘ writtenInExtChartAt I I' x π := by
  have ht := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rw [extChartAt_to_inv] at ht
  filter_upwards [ht.eventually
    (hπ.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I') (π x)))] with z hz
  exact congrArg g (extChartAt_symm_writtenInExtChartAt hz).symm

/-- If `π : M → M'` is continuous at `x`, and `x` and `π x` lie in the sources of the extended
charts at `b` and `b'`, then near the chart image of `x` the inverse extended chart at `x` lands
in the source of the chart at `b`, and `π` maps it into the source of the chart at `b'`. -/
theorem ContinuousAt.eventually_extChartAt_symm_mem_source {π : M → M'} {x b : M} {b' : M'}
    (hπ : ContinuousAt π x) (hb : x ∈ (extChartAt I b).source)
    (hb' : π x ∈ (extChartAt I' b').source) :
    ∀ᶠ z in 𝓝 (extChartAt I x x), (extChartAt I x).symm z ∈ (extChartAt I b).source ∧
      π ((extChartAt I x).symm z) ∈ (extChartAt I' b').source := by
  have ht := (continuousAt_extChartAt_symm (I := I) x).tendsto
  rw [extChartAt_to_inv] at ht
  exact ht.eventually (Filter.Eventually.and (extChartAt_source_mem_nhds' hb)
    (hπ.preimage_mem_nhds (extChartAt_source_mem_nhds' hb')))

/-- If `π : M → M'` is continuous at `x`, and `x` and `π x` lie in the sources of the extended
charts at `b` and `π b`, then near the chart image of `x` the coordinate expression of `π` in the
preferred charts at `x` and `π x` is its coordinate expression in the charts at `b` and `π b`,
precomposed with the transition from the chart at `x` to the chart at `b` and followed by the
transition from the chart at `π b` to the chart at `π x`. -/
theorem ContinuousAt.writtenInExtChartAt_eventuallyEq_coordChange {π : M → M'} {x b : M}
    (hπ : ContinuousAt π x) (hb : x ∈ (extChartAt I b).source)
    (hπb : π x ∈ (extChartAt I' (π b)).source) :
    writtenInExtChartAt I I' x π =ᶠ[𝓝 (extChartAt I x x)]
      (extChartAt I' (π x) ∘ (extChartAt I' (π b)).symm) ∘ writtenInExtChartAt I I' b π ∘
        (extChartAt I b ∘ (extChartAt I x).symm) := by
  filter_upwards [hπ.eventually_extChartAt_symm_mem_source hb hπb] with z hz
  simp only [writtenInExtChartAt, Function.comp_apply, (extChartAt I b).left_inv hz.1,
    (extChartAt I' (π b)).left_inv hz.2]
