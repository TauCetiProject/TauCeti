/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.OrderClosed

/-!
# Spacetime boundaries of set flows

Following Hershkovits–White (arXiv:1704.00431, §2, display (2)), the outer and inner
flows of a region are obtained by applying `boundaryFlow` to the evolutions of the
region and of its closed complement, respectively. Taking nonnegative time gives
the relative spacetime frontier, including at time zero.

For decreasing closed tracks, at a time that is a limit of later times, the extra
points beyond the spatial frontier are precisely the spatial interior points that
are not interior at any later time.
-/

public section

open Set Filter Topology

namespace TauCeti.MeanCurvatureFlow

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]

/-- The time slices of the spacetime frontier of a family of sets. -/
def boundaryFlow (F : T → Set X) (t : T) : Set X :=
  {x | (x, t) ∈ frontier {p : X × T | p.1 ∈ F p.2}}

/-- Membership in a boundary slice is membership in the spacetime frontier. -/
@[simp] theorem mem_boundaryFlow_iff {F : T → Set X} {t : T} {x : X} :
    x ∈ boundaryFlow F t ↔ (x, t) ∈ frontier {p : X × T | p.1 ∈ F p.2} :=
  Iff.rfl

/-- For a closed track, the boundary points are the points of the slice without
a spacetime neighbourhood in the track. -/
theorem mem_boundaryFlow_iff_of_isClosed {F : T → Set X} {t : T} {x : X}
    (hc : IsClosed {p : X × T | p.1 ∈ F p.2}) :
    x ∈ boundaryFlow F t ↔ x ∈ F t ∧ (x, t) ∉ interior {p : X × T | p.1 ∈ F p.2} := by
  rw [mem_boundaryFlow_iff, hc.frontier_eq, Set.mem_sdiff, mem_ofPred_eq]

/-- The spatial frontier of each slice is always contained in the boundary flow. -/
theorem frontier_subset_boundaryFlow (F : T → Set X) (t : T) :
    frontier (F t) ⊆ boundaryFlow F t := by
  have hι : Continuous (fun x : X => (x, t)) := continuous_id.prodMk continuous_const
  intro x hx
  exact mem_boundaryFlow_iff.mpr (hι.frontier_preimage_subset {p : X × T | p.1 ∈ F p.2} hx)

/-- For a closed track, the boundary flow consists of the spatial frontier and the
spatial interior points without a spacetime neighbourhood in the track. -/
theorem boundaryFlow_eq_frontier_union {F : T → Set X}
    (hc : IsClosed {p : X × T | p.1 ∈ F p.2}) (t : T) :
    boundaryFlow F t = frontier (F t) ∪
      (interior (F t) \ {x | (x, t) ∈ interior {p : X × T | p.1 ∈ F p.2}}) := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset (frontier_subset_boundaryFlow F t) ?_)
  · obtain ⟨hF, hnot⟩ := (mem_boundaryFlow_iff_of_isClosed hc).mp hx
    by_cases hi : x ∈ interior (F t)
    · exact Or.inr ⟨hi, hnot⟩
    · exact Or.inl ⟨subset_closure hF, hi⟩
  · exact fun x hx => (mem_boundaryFlow_iff_of_isClosed hc).mpr ⟨interior_subset hx.1, hx.2⟩

/-- For a decreasing family with closed track, the boundary consists of the points
still present that are never again interior. Only right accumulation at the given
time is required, so this also applies at the initial time. -/
theorem boundaryFlow_eq_sdiff_biUnion_interior_of_antitone [LinearOrder T] [ClosedIciTopology T]
    {F : T → Set X} (hF : Antitone F) (hc : IsClosed {p : X × T | p.1 ∈ F p.2})
    (t : T) [NeBot (𝓝[>] t)] :
    boundaryFlow F t = F t \ ⋃ s > t, interior (F s) := by
  ext x
  rw [mem_boundaryFlow_iff_of_isClosed hc, Set.mem_sdiff]
  apply and_congr_right
  intro _
  apply not_congr
  rw [mem_interior_iff_mem_nhds, mem_nhds_prod_iff, mem_iUnion]
  constructor
  · rintro ⟨U, hU, V, hV, hUV⟩
    obtain ⟨s, hts, hs⟩ := Filter.nonempty_of_mem
      (inter_mem_nhdsWithin (Ioi t) hV)
    exact ⟨s, mem_iUnion.mpr ⟨hts, mem_interior_iff_mem_nhds.mpr
      (mem_of_superset hU fun y hy => hUV (show (y, s) ∈ U ×ˢ V from ⟨hy, hs⟩))⟩⟩
  · rintro ⟨s, hs⟩
    obtain ⟨hts, hx⟩ := mem_iUnion.mp hs
    exact ⟨F s, mem_interior_iff_mem_nhds.mp hx, Iio s, Iio_mem_nhds hts,
      fun p hp => hF (le_of_lt hp.2) hp.1⟩

end TauCeti.MeanCurvatureFlow
