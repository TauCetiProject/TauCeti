/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Uniqueness
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# Interior of a locally analytic zero set

A set cut out near each point by an analytic equation in local coordinates has clopen
interior. This allows different defining functions and different coordinates in each
chart. For example, a homogeneous equation on a projective variety changes by a unit
when one changes the local frame.

The local identity principle is
`AnalyticAt.eventuallyEq_zero_of_frequently_eventuallyEq`.
-/

public section

open Filter Topology

variable {𝕜 E F X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace X]

/-- If a set is locally the zero set of an analytic germ in a chart, its interior is
clopen. Neither the charts nor the zero set need be connected. -/
theorem Set.isClopen_interior_of_locally_analytic_zero_set (s : Set X)
    (h : ∀ x, ∃ (e : OpenPartialHomeomorph X E) (f : E → F), x ∈ e.source ∧
      AnalyticAt 𝕜 f (e x) ∧ ∀ᶠ z in 𝓝 (e x), e.symm z ∈ s ↔ f z = 0) :
    IsClopen (interior s) := by
  refine ⟨isClosed_of_closure_subset ?_, isOpen_interior⟩
  intro x hx
  obtain ⟨e, f, he, hf, heq⟩ := h x
  have hacc : ∃ᶠ z in 𝓝 (e x), e.symm z ∈ interior s := by
    rw [← frequently_map, e.symm_map_nhds_eq he]
    exact mem_closure_iff_frequently.mp hx
  have hz : f =ᶠ[𝓝 (e x)] 0 := by
    apply hf.eventuallyEq_zero_of_frequently_eventuallyEq
    have ht := e.open_target.mem_nhds (e.map_source he)
    refine ((hacc.and_eventually ht).and_eventually (eventually_eventually_nhds.mpr heq)).mono ?_
    rintro z ⟨⟨hs, hz⟩, hloc⟩
    filter_upwards [hloc, (e.symm.continuousAt hz).eventually (mem_interior_iff_mem_nhds.mp hs)]
      with y hy hy'
    exact hy.mp hy'
  apply mem_interior_iff_mem_nhds.mpr
  apply (e.eventually_nhds' (· ∈ s) he).mp
  filter_upwards [heq, hz] with y hy hy'
  exact hy.mpr hy'
