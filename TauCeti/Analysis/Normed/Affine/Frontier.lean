/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Normed.Affine.Generic
import TauCeti.Topology.Frontier

/-!
# Avoiding low-dimensional affine subspaces on frontiers

The frontier of a closed set equal to the closure of its interior in a finite-dimensional
real normed space is the closure of the part of the frontier outside any countable family
of affine subspaces of codimension at least two. Such subspaces cannot separate the two
sides of the frontier locally.

The affine avoidance step uses `AffineSubspace.exists_mem_open_lineMaps_avoid_set`
from the generic affine-arrangement API, adapted there from the Mei project.
-/

public section

open Set Module

namespace TauCeti

/-- If a closed set is the closure of its interior, every point of its frontier is approximated
by frontier points avoiding a countable family of affine subspaces of codimension at least two. -/
theorem frontier_subset_closure_sdiff_iUnion_of_finrank
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Countable ι] {C : Set E} (hC : closure (interior C) = C)
    (A : ι → AffineSubspace ℝ E)
    (hA : ∀ i, finrank ℝ (A i).direction + 1 < finrank ℝ E) :
    frontier C ⊆ closure (frontier C \ ⋃ i, (A i : Set E)) := by
  have hcl : IsClosed C := hC ▸ isClosed_closure
  intro x hx
  have hxC := hcl.frontier_subset hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hd : (Metric.ball x ε ∩ interior C).Nonempty := by
    obtain ⟨y, hy, hyε⟩ := Metric.mem_closure_iff.mp (hC.symm ▸ hxC) ε hε
    exact ⟨y, Metric.mem_ball.mpr (by rwa [dist_comm]), hy⟩
  obtain ⟨y, hy, hyA⟩ := AffineSubspace.exists_mem_open_genericLocus A
    (fun i h ↦ by
      have hlt := hA i
      rw [h, AffineSubspace.direction_top, finrank_top] at hlt
      omega)
    (Metric.isOpen_ball.inter isOpen_interior) hd
  have hout : (Metric.ball x ε ∩ Cᶜ).Nonempty := by
    have hxout : x ∈ closure Cᶜ := by
      rw [frontier_eq_closure_inter_closure] at hx
      exact hx.2
    obtain ⟨z, hz, hzε⟩ := Metric.mem_closure_iff.mp hxout ε hε
    exact ⟨z, Metric.mem_ball.mpr (by rwa [dist_comm]), hz⟩
  obtain ⟨z, hz, -, haz⟩ := AffineSubspace.exists_mem_open_lineMaps_avoid_set A hA
    (fun e : Empty ↦ e.elim) (fun e ↦ e.elim)
    (E := ⋃ i, (A i : Set E)) subset_rfl (fun _ : Unit ↦ y)
    (fun _ h ↦ by obtain ⟨i, hi⟩ := mem_iUnion.mp h; exact hyA i hi)
    (Metric.isOpen_ball.inter hcl.isOpen_compl) hout
  -- The generic segment crosses the frontier inside the ball.
  obtain ⟨w, hw, hwf⟩ := (convex_segment (𝕜 := ℝ) y z).isPreconnected.inter_frontier_nonempty
    ⟨y, left_mem_segment ℝ y z, interior_subset hy.2⟩
    ⟨z, right_mem_segment ℝ y z, hz.2⟩
  refine ⟨w, ⟨hwf, ?_⟩, ?_⟩
  · rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, -, rfl⟩ := hw
    exact haz () t
  · simpa only [Metric.mem_ball, dist_comm] using
      (convex_ball x ε).segment_subset hy.1 hz.1 hw

end TauCeti
