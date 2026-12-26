/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Deformation
import TauCeti.Topology.Homeomorph.Extend

/-!
# Connected complements of collar bands

A collar can have a disconnected compact base, for instance the boundary circles of a surface.
Trimming it to any depth strictly below one still leaves a connected region in a
connected space. To see this, push the depth up to a prescribed minimum and extend by
the identity using `Topology.IsOpenEmbedding.exists_continuousMap_extend_id`.
This retracts the space onto the complement of an open band. Any two points outside
a closed band belong to such a retract missing that band. Compactness of the base
and the Hausdorff condition ensure the bands through each depth below one are closed.
-/

public section

open Set Topology

namespace TauCeti.IsCollar

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {f : N → M}
  {c : N × Ico (0 : ℝ) 1 → M} (hc : IsCollar f c)

include hc

/-- Push collar depths up to at least `t`, fixing the complement of the open band.
Closedness of the band through depth `t` suffices for continuity at the edge of the chart. -/
theorem exists_retraction_compl_collarPart {t : ℝ} (ht : t < 1)
    (hclosed : IsClosed (c '' {p | (p.2 : ℝ) ≤ t})) :
    ∃ r : C(M, M), range r = (collarPart c t)ᶜ ∧ EqOn r id (collarPart c t)ᶜ := by
  let push : C(Unit × (N × Ico (0 : ℝ) 1), N × Ico (0 : ℝ) 1) :=
    ⟨fun q ↦ (q.2.1, ⟨max (q.2.2 : ℝ) t, le_max_of_le_left q.2.2.property.1,
      max_lt q.2.2.property.2 ht⟩), by fun_prop⟩
  have hfix (p : N × Ico (0 : ℝ) 1) (hp : t ≤ (p.2 : ℝ)) : push ((), p) = p :=
    Prod.ext rfl (Subtype.ext (max_eq_left hp))
  obtain ⟨Φ, hΦ, hΦfix⟩ := hc.isOpenEmbedding.exists_continuousMap_extend_id
    hclosed.isOpen_compl (compl_subset_compl.mpr (image_subset_range _ _)) push
    (fun _ p hp ↦ hfix p (le_of_not_ge fun h ↦ hp ⟨p, h, rfl⟩))
  let r : C(M, M) := ⟨fun x ↦ Φ ((), x), by fun_prop⟩
  have hout (x : M) (hx : x ∉ range c) : r x = x :=
    hΦfix () x fun h ↦ hx (image_subset_range _ _ h)
  have hr : EqOn r id (collarPart c t)ᶜ := by
    intro x hx
    by_cases hxc : x ∈ range c
    · obtain ⟨p, rfl⟩ := hxc
      rw [mem_compl_iff, apply_mem_collarPart_iff hc.isOpenEmbedding.injective] at hx
      exact (hΦ () p).trans (congrArg c (hfix p (le_of_not_gt hx)))
    · exact hout x hxc
  refine ⟨r, Subset.antisymm ?_ (fun x hx ↦ ⟨x, hr hx⟩), hr⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x ∈ range c
  · obtain ⟨p, rfl⟩ := hx
    have he : r (c p) = c (push ((), p)) := hΦ () p
    rw [he, mem_compl_iff, apply_mem_collarPart_iff hc.isOpenEmbedding.injective]
    exact not_lt.mpr (le_max_right _ _)
  · rw [hout x hx, mem_compl_iff, mem_collarPart_iff]
    exact fun ⟨p, _, hp⟩ ↦ hx ⟨p, hp⟩

/-- A point outside a closed collar band stays outside a slightly deeper open band. -/
private theorem exists_lt_notMem_collarPart {t : ℝ} (ht : t < 1) {x : M}
    (hx : x ∉ c '' {p | (p.2 : ℝ) ≤ t}) :
    ∃ s, t < s ∧ s < 1 ∧ x ∉ collarPart c s := by
  by_cases hxc : x ∈ range c
  · obtain ⟨p, rfl⟩ := hxc
    exact ⟨p.2, lt_of_not_ge fun h ↦ hx ⟨p, h, rfl⟩, p.2.property.2, by
      rw [apply_mem_collarPart_iff hc.isOpenEmbedding.injective]
      exact lt_irrefl _⟩
  · obtain ⟨s, hs, hs'⟩ := exists_between ht
    refine ⟨s, hs, hs', ?_⟩
    rw [mem_collarPart_iff]
    exact fun ⟨p, _, hp⟩ ↦ hxc ⟨p, hp⟩

variable [CompactSpace N] [T2Space M]

/-- Removing a closed collar band of depth less than one preserves preconnectedness.
The compact base of the collar may have several components. -/
theorem isPreconnected_compl_image_le [PreconnectedSpace M] {t : ℝ} (ht : t < 1) :
    IsPreconnected (c '' {p | (p.2 : ℝ) ≤ t})ᶜ := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨a, ha, ha', hxa⟩ := hc.exists_lt_notMem_collarPart ht hx
  obtain ⟨b, hb, _, hyb⟩ := hc.exists_lt_notMem_collarPart ht hy
  have hs := (min_le_left a b).trans_lt ha'
  obtain ⟨r, hr, -⟩ := hc.exists_retraction_compl_collarPart hs (hc.isCompact_image_le hs).isClosed
  refine ⟨(collarPart c (min a b))ᶜ, compl_subset_compl.mpr ?_,
    fun h ↦ hxa (collarPart_mono (min_le_left _ _) h),
    fun h ↦ hyb (collarPart_mono (min_le_right _ _) h), hr ▸ isPreconnected_range r.continuous⟩
  rintro _ ⟨p, hp, rfl⟩
  exact mem_collarPart_iff.mpr ⟨p, lt_of_le_of_lt hp (lt_min ha hb), rfl⟩

/-- Removing a collar band with compact base from a connected space leaves a nonempty
connected complement, even when the zero slice is disconnected. -/
theorem isConnected_compl_image_le [ConnectedSpace M] {t : ℝ} (ht : t < 1) :
    IsConnected (c '' {p | (p.2 : ℝ) ≤ t})ᶜ := by
  obtain ⟨s, hts, hs⟩ := exists_between ht
  obtain ⟨r, hr, -⟩ := hc.exists_retraction_compl_collarPart hs (hc.isCompact_image_le hs).isClosed
  refine ⟨(range_nonempty r).mono ?_, hc.isPreconnected_compl_image_le ht⟩
  rw [hr]
  apply compl_subset_compl.mpr
  rintro _ ⟨p, hp, rfl⟩
  exact mem_collarPart_iff.mpr ⟨p, lt_of_le_of_lt hp hts, rfl⟩

end TauCeti.IsCollar
