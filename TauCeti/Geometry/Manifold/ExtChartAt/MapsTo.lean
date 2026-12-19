/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Balls mapped into an extended chart source

Two maps from a pseudometric space into a manifold which are continuous at a point `x₀` and agree
there both send a small ball around `x₀`, inside any given neighbourhood of `x₀`, into the source
of the extended chart at their common value
(`TauCeti.exists_ball_subset_mapsTo_extChartAt_source`). On such a ball the two maps can be
compared through their coordinate expressions in that one chart.

A map continuous within a subset also maps a sufficiently small closed ball intersected with
that subset into the chart source and a closed coordinate ball.
-/

public section

open Set Topology

namespace TauCeti

variable {𝕜 E H M X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] [PseudoMetricSpace X]

/-- Let `u` and `v` be continuous at `x₀` with `u x₀ = v x₀`, and let `s` be a neighbourhood of
`x₀`. Some ball around `x₀` lies in `s` and is mapped by both `u` and `v` into the source of the
extended chart at `u x₀`. -/
theorem exists_ball_subset_mapsTo_extChartAt_source {s : Set X} {u v : X → M} {x₀ : X}
    (hs : s ∈ 𝓝 x₀) (hu : ContinuousAt u x₀) (hv : ContinuousAt v x₀) (h : u x₀ = v x₀) :
    ∃ r > 0, Metric.ball x₀ r ⊆ s ∧ MapsTo u (Metric.ball x₀ r) (extChartAt I (u x₀)).source ∧
      MapsTo v (Metric.ball x₀ r) (extChartAt I (u x₀)).source := by
  have hu' := hu.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (u x₀))
  have hv' : v ⁻¹' (extChartAt I (u x₀)).source ∈ 𝓝 x₀ :=
    hv.preimage_mem_nhds (by rw [h]; exact extChartAt_source_mem_nhds (v x₀))
  obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hs (Filter.inter_mem hu' hv'))
  exact ⟨r, hr, fun x hx ↦ (hrs hx).1, fun x hx ↦ (hrs hx).2.1, fun x hx ↦ (hrs hx).2.2⟩

end TauCeti

section ContinuousWithinAt

open Filter Set
open scoped Manifold Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A continuous map on a subset of a pseudometric space takes a closed ball intersected with
that subset into the source and a closed coordinate ball of the extended chart. -/
theorem ContinuousWithinAt.exists_closedBall_mapsTo_extChartAt
    {X : Type*} [PseudoMetricSpace X] {α : X → M} {s U : Set X} {c : X}
    (hα : ContinuousWithinAt α s c) (hU : U ∈ 𝓝 c) :
    ∃ r > 0, Metric.closedBall c r ⊆ U ∧ ∃ R > 0,
      Metric.closedBall (extChartAt I (α c) (α c)) R ⊆ (extChartAt I (α c)).target ∧
      MapsTo α (Metric.closedBall c r ∩ s) (extChartAt I (α c)).source ∧
      MapsTo (extChartAt I (α c) ∘ α) (Metric.closedBall c r ∩ s)
        (Metric.closedBall (extChartAt I (α c) (α c)) R) := by
  let p := α c
  let e := extChartAt I p
  obtain ⟨R, hR, hRball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_extChartAt_target (I := I) p).mem_nhds (mem_extChartAt_target (I := I) p))
  let V := e.source ∩ e ⁻¹' Metric.ball (e p) R
  have hVp : V ∈ 𝓝 p := ((continuousOn_extChartAt p).isOpen_inter_preimage
    (isOpen_extChartAt_source p) Metric.isOpen_ball).mem_nhds
      ⟨mem_extChartAt_source p, Metric.mem_ball_self hR⟩
  obtain ⟨W, hW, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hα hVp)
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hW hU)
  refine ⟨r, hr, fun x hx ↦ (hrW hx).2, R, hR, hRball, ?_, ?_⟩
  · exact fun x hx ↦ (hsub ⟨(hrW hx.1).1, hx.2⟩).1
  · exact fun x hx ↦ Metric.ball_subset_closedBall (hsub ⟨(hrW hx.1).1, hx.2⟩).2

end ContinuousWithinAt
