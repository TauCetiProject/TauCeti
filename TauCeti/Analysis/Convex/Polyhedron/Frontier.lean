/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.Basic

/-!
# Ambient frontiers of convex polyhedra

The ambient frontier of a closed affine half-space is a convex polyhedron. The frontier of a
convex polyhedron is a finite union of convex polyhedra. Each piece is the intersection of the
original set with the frontier of a defining half-space.

## Main results

* `TauCeti.isConvexPolyhedron_frontier_setOf_le` gives the half-space result.
* `TauCeti.IsConvexPolyhedron.exists_polyhedral_frontier` gives the exact finite cover.
-/

public section

open Set

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [ContinuousConstVAdd E E] {s : Set E}

/-- The frontier of a closed half-space defined by a continuous affine real functional is a
convex polyhedron. -/
theorem isConvexPolyhedron_frontier_setOf_le (g : E →ᴬ[ℝ] ℝ) :
    IsConvexPolyhedron (frontier {x | g x ≤ 0}) := by
  let H := {x | g x ≤ 0}
  change IsConvexPolyhedron (frontier H)
  rcases (frontier H).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · rw [he]
    simpa only [ContinuousAffineMap.coe_const, Function.const_apply, not_le_of_gt one_pos,
      ofPred_false] using isConvexPolyhedron_setOf_le (ContinuousAffineMap.const ℝ E (1 : ℝ))
  have hsub : frontier H ⊆ {y | g y = 0} :=
    frontier_le_subset_eq g.continuous continuous_const
  have he : frontier H = {y | g y = 0} := by
    refine hsub.antisymm fun y hy => ?_
    -- Translations along the kernel preserve the half-space and its frontier.
    let v := y -ᵥ x
    have hx0 : g x = 0 := hsub hx
    have hy0 : g y = 0 := hy
    have hv : g.toAffineMap.linear v = 0 := by
      dsimp only [v]
      rw [g.toAffineMap.linear_apply_vsub, ContinuousAffineMap.coe_toAffineMap, hx0, hy0,
        vsub_self]
    have hg (z : E) : g (v +ᵥ z) = g z := by
      rw [← ContinuousAffineMap.coe_toAffineMap g, g.toAffineMap.map_vadd, hv, zero_vadd]
    have hpreimage : (fun z : E => v +ᵥ z) ⁻¹' H = H := by
      ext z
      simp only [H, mem_preimage, mem_ofPred_eq, hg]
    have hx' : x ∈ (fun z : E => v +ᵥ z) ⁻¹' frontier H := by
      rwa [(isOpenMap_vadd v).preimage_frontier_eq_frontier_preimage
        (continuous_const_vadd v), hpreimage]
    simpa only [mem_preimage, v, vsub_vadd] using hx'
  rw [he]
  simpa only [← ofPred_and, ContinuousAffineMap.neg_apply, neg_nonpos, ← le_antisymm_iff] using
    (isConvexPolyhedron_setOf_le g).inter (isConvexPolyhedron_setOf_le (-g))

/-- The ambient frontier of a convex polyhedron in a real module with continuous translations
is exactly a finite union of convex polyhedra. -/
theorem IsConvexPolyhedron.exists_polyhedral_frontier (hs : IsConvexPolyhedron s) :
    ∃ C : Finset (Set E), (∀ P ∈ C, IsConvexPolyhedron P) ∧ (⋃ P ∈ C, P) = frontier s := by
  classical
  obtain ⟨n, g, hsg⟩ := isConvexPolyhedron_iff.mp hs
  let H (i : Fin n) := {x | g i x ≤ 0}
  have hH : s = ⋂ i, H i := hsg.trans (ofPred_forall fun i x => g i x ≤ 0)
  let P (i : Fin n) := s ∩ frontier (H i)
  refine ⟨Finset.univ.image P, ?_, ?_⟩
  · intro Q hQ
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hQ
    exact hs.inter (isConvexPolyhedron_frontier_setOf_le (g i))
  · rw [Finset.set_biUnion_finset_image]
    simp only [Finset.mem_univ, iUnion_true]
    have hclosed (i : Fin n) : IsClosed (H i) := isClosed_le (g i).continuous continuous_const
    calc
      (⋃ i, P i) = ⋃ i, s \ interior (H i) := by
        refine iUnion_congr fun i => ?_
        have hsub : s ⊆ H i := hH.symm ▸ iInter_subset H i
        dsimp only [P]
        rw [(hclosed i).frontier_eq, ← inter_sdiff_assoc, inter_eq_left.mpr hsub]
      _ = frontier s := by
        rw [← sdiff_iInter, ← interior_iInter_of_finite, ← hH, hs.isClosed.frontier_eq]

end TauCeti
