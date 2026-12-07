/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# A Lebesgue number for the extended charts along a map

The sources of the extended charts of a manifold `M` form an open cover of `M`. Pulling it back
along a map `γ` from a pseudo-metric space, continuous at the points of a compact set `K`, gives a
Lebesgue number: a `δ > 0` such that `γ` sends the `δ`-ball around each point of `K` into the
source of a single extended chart
(`IsCompact.exists_forall_dist_lt_mem_extChartAt_source`). For a curve on `[a, b]`, this splits
the interval into short pieces, each mapped into one chart.
-/

public section

open Metric Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **A Lebesgue number for the charts along a map.** A map `γ` from a pseudo-metric space,
continuous at every point of a compact set `K`, has a `δ > 0` such that, around every point of
`K`, it sends all points at distance less than `δ` into one extended chart source. -/
theorem IsCompact.exists_forall_dist_lt_mem_extChartAt_source {X : Type*} [PseudoMetricSpace X]
    {K : Set X} (hK : IsCompact K) {γ : X → M} (hγ : ∀ t ∈ K, ContinuousAt γ t) :
    ∃ δ > 0, ∀ t ∈ K, ∃ x₀ : M, ∀ t', dist t' t < δ → γ t' ∈ (extChartAt I x₀).source := by
  obtain ⟨δ, hδ, h⟩ := TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds hK
    (c := fun t ↦ γ ⁻¹' (extChartAt I (γ t)).source) fun t ht ↦
      ⟨t, (hγ t ht).preimage_mem_nhds (extChartAt_source_mem_nhds (γ t))⟩
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  obtain ⟨i, hi⟩ := h t ht
  exact ⟨γ i, fun t' ht' ↦ hi (mem_ball.2 ht')⟩
