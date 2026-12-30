/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Normed.Module.Connected.Convex
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Topology.ConnectedComponents
import Mathlib.Geometry.Manifold.HasGroupoid

/-!
# Removing a discrete set from a connected manifold

A connected topological manifold modelled on a real seminormed space `E` of dimension greater than
one stays connected when a closed discrete set is removed. When the model space is normed, this
applies in particular to finite sets. For a compact Riemann surface this is the statement that the
complement of finitely many points, such as the preimage of the branch values of a holomorphic map,
is connected.

The local input is that every point has arbitrarily small neighbourhoods whose punctured versions
are connected: in a chart these are punctured balls of `E`
(`TauCeti.isConnected_ball_sdiff_singleton`). The global argument is
`TauCeti.isPreconnected_compl_of_isDiscrete`. For these results only the charted-space structure is
used, with the model space `E` itself.

The file also proves the local statement for manifolds with corners, charted on `H` through a model
with corners `I` on a real normed space of dimension greater than one. There the neighbourhoods are
the images, under the inverse of the extended chart, of a ball intersected with `range I`. This set
is convex with nonempty interior, so it stays connected when a point is removed, also when the point
lies on the boundary. No smoothness of the transition maps is needed in this file.

## Main declarations

* `TauCeti.exists_mem_nhds_subset_isConnected_sdiff_singleton`: every point of the manifold has
  arbitrarily small neighbourhoods whose punctured versions are connected.
* `TauCeti.isPreconnected_compl_of_isDiscrete_of_one_lt_rank`: removing a closed discrete set from
  a preconnected manifold leaves it preconnected.
* `TauCeti.isConnected_compl_of_isDiscrete_of_one_lt_rank`: removing a closed discrete set from a
  connected manifold leaves it connected.
* `TauCeti.isConnected_compl_of_finite_of_one_lt_rank`: the special case of a finite set.
* `TauCeti.isPathConnected_compl_of_isDiscrete_of_one_lt_rank`: since a manifold is locally path
  connected, the complement of a closed discrete set in a connected manifold is even path
  connected.
* `TauCeti.isPathConnected_compl_of_finite_of_one_lt_rank`: the special case of a finite set.
* `TauCeti.isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank`: closed discrete
  deletion inside a preconnected open subset.
* `ModelWithCorners.exists_mem_nhds_subset_isPreconnected_sdiff_singleton`: in a manifold with
  corners, every point, including boundary points, has arbitrarily small neighbourhoods whose
  punctured versions are preconnected.
-/

public section

open Metric Set Topology

namespace TauCeti

variable {E X : Type*} [TopologicalSpace X]

section Seminormed

variable [SeminormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]

/-- In a manifold modelled on a real seminormed space of dimension greater than one, every point `x`
has arbitrarily small neighbourhoods `V` with `V \ {x}` connected. -/
theorem exists_mem_nhds_subset_isConnected_sdiff_singleton (h : 1 < Module.rank ℝ E) (x : X)
    {U : Set X} (hU : U ∈ 𝓝 x) : ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsConnected (V \ {x}) :=
  exists_mem_nhds_subset_isConnected_sdiff_singleton_of_mem_source h (chartAt E x)
    (mem_chart_source E x) hU

/-- **Removing a closed discrete set from a preconnected manifold leaves it preconnected**, when
the model is a real seminormed space of dimension greater than one. -/
theorem isPreconnected_compl_of_isDiscrete_of_one_lt_rank [PreconnectedSpace X]
    (h : 1 < Module.rank ℝ E) {s : Set X} (hs : IsClosed s) (hd : IsDiscrete s) :
    IsPreconnected sᶜ :=
  isPreconnected_compl_of_isDiscrete hs hd fun x _ _ hU ↦
    exists_mem_nhds_subset_isConnected_sdiff_singleton h x hU

/-- **Removing a closed discrete set from a connected manifold leaves it connected**, when the
model is a real seminormed space of dimension greater than one. -/
theorem isConnected_compl_of_isDiscrete_of_one_lt_rank [ConnectedSpace X]
    (h : 1 < Module.rank ℝ E) {s : Set X} (hs : IsClosed s) (hd : IsDiscrete s) :
    IsConnected sᶜ := by
  refine ⟨?_, isPreconnected_compl_of_isDiscrete_of_one_lt_rank h hs hd⟩
  obtain ⟨x⟩ := ConnectedSpace.toNonempty (X := X)
  by_cases hx : x ∈ s
  · -- A punctured neighbourhood of `x` avoiding the rest of `s` supplies a point off `s`.
    obtain ⟨u, hu, hus⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 hd x hx
    have hxu : x ∈ u := (hus.symm ▸ mem_singleton x : x ∈ u ∩ s).1
    obtain ⟨V, -, hVu, hc⟩ := exists_mem_nhds_subset_isConnected_sdiff_singleton h x
      (hu.mem_nhds hxu)
    obtain ⟨z, hz⟩ := hc.nonempty
    refine ⟨z, fun hzs ↦ hz.2 ?_⟩
    simpa [← hus] using And.intro (hVu hz.1) hzs
  · exact ⟨x, hx⟩

/-- Removing a closed discrete set from a preconnected open subset of a manifold of real
dimension greater than one leaves it preconnected. -/
theorem isPreconnected_sdiff_of_isOpen_of_isDiscrete_of_one_lt_rank
    (h : 1 < Module.rank ℝ E) {U s : Set X} (hU : IsOpen U) (hUc : IsPreconnected U)
    (hs : IsClosed s) (hd : IsDiscrete s) : IsPreconnected (U \ s) :=
  hUc.sdiff_of_isDiscrete (hs.preimage continuous_subtypeVal)
    (hd.preimage continuous_subtypeVal.continuousOn Subtype.val_injective)
    fun x _ _ hW ↦ exists_mem_nhds_subset_isConnected_sdiff_singleton
      (X := (⟨U, hU⟩ : TopologicalSpace.Opens X)) h x hW

end Seminormed

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]

/-- **Removing a finite set from a connected manifold leaves it connected**, when the model is a
real normed space of dimension greater than one. -/
theorem isConnected_compl_of_finite_of_one_lt_rank [ConnectedSpace X] (h : 1 < Module.rank ℝ E)
    {s : Set X} (hs : s.Finite) : IsConnected sᶜ :=
  have := ChartedSpace.t1Space E X
  isConnected_compl_of_isDiscrete_of_one_lt_rank h hs.isClosed hs.isDiscrete

/-- **Removing a closed discrete set from a connected manifold leaves it path connected**, when
the model is a real normed space of dimension greater than one. -/
theorem isPathConnected_compl_of_isDiscrete_of_one_lt_rank [ConnectedSpace X]
    (h : 1 < Module.rank ℝ E) {s : Set X} (hs : IsClosed s) (hd : IsDiscrete s) :
    IsPathConnected sᶜ :=
  have := ChartedSpace.locallyPathConnectedSpace E X
  hs.isOpen_compl.isConnected_iff_isPathConnected.1
    (isConnected_compl_of_isDiscrete_of_one_lt_rank h hs hd)

/-- **Removing a finite set from a connected manifold leaves it path connected**, when the model
is a real normed space of dimension greater than one. -/
theorem isPathConnected_compl_of_finite_of_one_lt_rank [ConnectedSpace X]
    (h : 1 < Module.rank ℝ E) {s : Set X} (hs : s.Finite) : IsPathConnected sᶜ :=
  have := ChartedSpace.t1Space E X
  isPathConnected_compl_of_isDiscrete_of_one_lt_rank h hs.isClosed hs.isDiscrete

end TauCeti

namespace ModelWithCorners

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

include I in
/-- Every point `x` of a manifold with corners of dimension greater than one has arbitrarily small
neighbourhoods `V` for which `V \ {x}` is preconnected. The point may lie on the boundary. -/
theorem exists_mem_nhds_subset_isPreconnected_sdiff_singleton (h : 1 < Module.rank ℝ E) {x : M}
    {U : Set M} (hU : U ∈ 𝓝 x) : ∃ V ∈ 𝓝 x, V ⊆ U ∧ IsPreconnected (V \ {x}) := by
  set φ := extChartAt I x
  obtain ⟨r, hr, hrs⟩ := TauCeti.exists_ball_inter_range_subset_extChartAt (I := I) hU
  set s := Metric.ball (φ x) r ∩ range I
  have hxs : φ x ∈ s := ⟨Metric.mem_ball_self hr, mem_range_self _⟩
  have hst : s ⊆ φ.target := fun y hy ↦ (hrs hy).1
  have hsV : φ.symm '' s ∈ 𝓝 x := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := I) x]
    exact Filter.image_mem_map (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds _ hr)) self_mem_nhdsWithin)
  refine ⟨φ.symm '' s, hsV, image_subset_iff.2 fun y hy ↦ (hrs hy).2, ?_⟩
  -- In the chart the neighbourhood is convex with an interior point.
  have hsint : (interior s).Nonempty := by
    obtain ⟨y, hy, hyI⟩ := mem_closure_iff.1 (I.range_subset_closure_interior hxs.2)
      _ Metric.isOpen_ball hxs.1
    exact ⟨y, by rw [interior_inter, Metric.isOpen_ball.interior_eq]; exact ⟨hy, hyI⟩⟩
  have hsdiff : φ.symm '' s \ {x} = φ.symm '' (s \ {φ x}) := by
    rw [(φ.symm.injOn.mono hst).image_sdiff_subset (singleton_subset_iff.2 hxs), image_singleton,
      extChartAt_to_inv]
  rw [hsdiff]
  exact (((convex_ball _ r).inter I.convex_range).isPreconnected_sdiff_singleton h hsint _).image _
    ((continuousOn_extChartAt_symm x).mono (sdiff_subset.trans hst))

end ModelWithCorners
