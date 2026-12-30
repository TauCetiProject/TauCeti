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

For decreasing closed tracks, the extra points beyond the spatial frontier are
precisely the interior points that cease to be interior at every later time.
-/

public section

open Set Filter Topology

namespace TauCeti.MeanCurvatureFlow

variable {X T : Type*} [TopologicalSpace X] [TopologicalSpace T]

/-- The time slices of the spacetime frontier of a family of sets. -/
def boundaryFlow (F : T → Set X) (t : T) : Set X :=
  {x | (x, t) ∈ frontier {p : X × T | p.1 ∈ F p.2}}

/-- The spatial frontier is always contained in the boundary flow. For a closed
track, the excess consists exactly of spatial interior points without a spacetime
neighbourhood in the track. -/
theorem boundaryFlow_eq_frontier_union {F : T → Set X}
    (hc : IsClosed {p : X × T | p.1 ∈ F p.2}) (t : T) :
    boundaryFlow F t = frontier (F t) ∪
      (interior (F t) \ {x | (x, t) ∈ interior {p : X × T | p.1 ∈ F p.2}}) := by
  let ι : X → X × T := fun x => (x, t)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  have hsub : frontier (F t) ⊆ boundaryFlow F t :=
    hι.frontier_preimage_subset {p : X × T | p.1 ∈ F p.2}
  refine Subset.antisymm (fun x hx => ?_) (union_subset hsub ?_)
  · rcases em (x ∈ interior (F t)) with hi | hi
    · exact Or.inr ⟨hi, hx.2⟩
    · exact Or.inl ⟨subset_closure (show x ∈ F t from hc.frontier_subset hx), hi⟩
  · exact fun x hx => ⟨subset_closure (show x ∈ F t from
      interior_subset hx.1), hx.2⟩

/-- For a decreasing family with closed track, the boundary consists of the points
still present that are never again interior. Only right accumulation at the given
time is required, so this also applies at the initial time. -/
theorem boundaryFlow_eq_sdiff_iUnion_of_antitone [LinearOrder T] [ClosedIciTopology T]
    {F : T → Set X} (hF : Antitone F) (hc : IsClosed {p : X × T | p.1 ∈ F p.2})
    (t : T) [NeBot (𝓝[>] t)] :
    boundaryFlow F t = F t \ ⋃ s > t, interior (F s) := by
  ext x
  change (x, t) ∈ closure {p : X × T | p.1 ∈ F p.2} \
    interior {p : X × T | p.1 ∈ F p.2} ↔ _
  rw [hc.closure_eq, Set.mem_sdiff, Set.mem_sdiff]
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
