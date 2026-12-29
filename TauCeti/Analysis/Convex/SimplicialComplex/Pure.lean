/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
import Mathlib.Algebra.Order.Field.Pi
import TauCeti.Analysis.Convex.FeasibleDirection
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.LinearAlgebra.AffineSpace.Independent

/-!
# Triangulations of convex sets are pure

Let `K` be a geometric simplicial complex with finitely many faces whose underlying space is
convex, over any linearly ordered field. Then every face of `K` lies in a face of the dimension of
the underlying space: a facet of `K` spans the same affine subspace as the whole space. So a
property of faces that passes to subsets, such as a bound for the index of a lattice simplex, need
only be checked for the full-dimensional simplices of a triangulation of a polytope.

Both hypotheses are needed. The complex in the line with the facets `{0, 1}` and `{2}` has finitely
many faces, but it is not pure. The points of a segment, as the vertices of a complex without other
faces, have a convex union, but no face has the dimension of the segment.

## Main statements

* `Geometry.SimplicialComplex.affineSpan_eq_affineSpan_space_of_mem_facets`: a facet spans the
  affine span of the underlying space.
* `Geometry.SimplicialComplex.isPure_of_convex_space`: the complex is pure of the dimension of its
  underlying space.
* `Geometry.SimplicialComplex.mem_facets_iff_card_eq`: the facets are the faces of that dimension.
-/

public section

open Module

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {K : SimplicialComplex 𝕜 E} {s t : Finset E}

/-- The points of a segment that starts at `x` in a finite complex with convex underlying space
stay for some time in a single simplex that contains `x`. -/
private theorem exists_mem_faces_add_smul_mem (hK : K.faces.Finite) (hconv : Convex 𝕜 K.space)
    {x y : E} (hx : x ∈ K.space) (hy : y ∈ K.space) :
    ∃ u ∈ K.faces, x ∈ convexHull 𝕜 (u : Set E) ∧
      ∃ ε : 𝕜, 0 < ε ∧ x + ε • (y - x) ∈ convexHull 𝕜 (u : Set E) := by
  by_contra! h
  -- Otherwise a short enough step along the segment leaves every simplex.
  have hstep (u : K.faces) : ∃ δ : 𝕜, 0 < δ ∧
      ∀ ε, 0 < ε → ε < δ → x + ε • (y - x) ∉ convexHull 𝕜 (u : Set E) := by
    by_cases hxu : x ∈ convexHull 𝕜 (u : Set E)
    · exact ⟨1, one_pos, fun ε hε _ ↦ h u u.property hxu ε hε⟩
    · exact u.val.finite_toSet.exists_pos_forall_add_smul_notMem_convexHull hxu _
  choose δ hδ hδu using hstep
  have := hK.to_subtype
  obtain ⟨η, hη, hηδ⟩ := Pi.exists_forall_pos_add_lt (x := fun _ ↦ 0) hδ
  obtain ⟨ε, hε, hεη⟩ := exists_between (lt_min hη one_pos)
  obtain ⟨u, hu, hxu⟩ := mem_space_iff.1
    (hconv.add_smul_sub_mem hx hy ⟨hε.le, (hεη.trans_le (min_le_right _ _)).le⟩)
  refine hδu ⟨u, hu⟩ ε hε ?_ hxu
  simpa using (hεη.trans_le (min_le_left _ _)).trans (by simpa using hηδ ⟨u, hu⟩)

/-- A face that contains the centroid of another face contains that face. -/
private theorem subset_of_centroid_mem (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (h : s.centroid 𝕜 id ∈ convexHull 𝕜 (t : Set E)) : s ⊆ t := by
  classical
  intro v hv
  by_contra hvt
  have hne := K.nonempty_of_mem_faces hs
  -- The affine function that is `1` at `v` and `0` at the other points of `s` vanishes on `s ∩ t`.
  obtain ⟨A, hA⟩ :=
    (K.indep hs).exists_affineMap_apply_eq fun x ↦ if (x : E) = v then (1 : 𝕜) else 0
  have hzero : A (s.centroid 𝕜 id) = 0 := by
    have hmem := K.inter_subset_convexHull hs ht ⟨s.centroid_mem_convexHull hne, h⟩
    refine convexHull_min (fun x hx ↦ ?_) ((convex_singleton (0 : 𝕜)).affine_preimage A) hmem
    simpa [ne_of_mem_of_not_mem hx.2 hvt] using hA ⟨x, hx.1⟩
  have hpos : A (s.centroid 𝕜 id) = (s.card : 𝕜)⁻¹ := by
    rw [Finset.centroid_def, Finset.map_affineCombination _ _ _
      (s.sum_centroidWeights_eq_one_of_nonempty 𝕜 hne),
      Finset.affineCombination_eq_linear_combination _ _ _
      (s.sum_centroidWeights_eq_one_of_nonempty 𝕜 hne)]
    simp_rw [Finset.centroidWeights_apply, smul_eq_mul, ← Finset.mul_sum, Function.comp_apply,
      id_eq]
    rw [Finset.sum_congr (g := fun x ↦ if x = v then 1 else 0) rfl fun x hx ↦ hA ⟨x, hx⟩]
    simp [hv]
  simp [hzero, eq_comm, hne.ne_empty] at hpos

/-- **A facet of a triangulation of a convex set spans the set.** In a complex with finitely many
faces and convex underlying space, the affine span of a facet is that of the underlying space. -/
theorem affineSpan_eq_affineSpan_space_of_mem_facets (hK : K.faces.Finite)
    (hconv : Convex 𝕜 K.space) (hs : s ∈ K.facets) :
    affineSpan 𝕜 (s : Set E) = affineSpan 𝕜 K.space := by
  refine (affineSpan_mono 𝕜 (K.subset_space hs.1)).antisymm (affineSpan_le.2 fun y hy ↦ ?_)
  -- Near its centroid `x`, the facet `s` contains the segment from `x` to `y`.
  have hx := s.centroid_mem_convexHull (R := 𝕜) (K.nonempty_of_mem_faces hs.1)
  obtain ⟨u, hu, hxu, ε, hε, hεu⟩ :=
    exists_mem_faces_add_smul_mem hK hconv (K.convexHull_subset_space hs.1 hx) hy
  obtain rfl := hs.2 hu (subset_of_centroid_mem hs.1 hu hxu)
  convert AffineMap.lineMap_mem ε⁻¹ (convexHull_subset_affineSpan _ hx)
    (convexHull_subset_affineSpan _ hεu) using 1
  simp [AffineMap.lineMap_apply, smul_smul, hε.ne']

/-- **Triangulations of convex sets are pure.** In a complex with finitely many faces and convex
underlying space, every face lies in a face of the dimension of the underlying space. -/
theorem isPure_of_convex_space (hK : K.faces.Finite) (hconv : Convex 𝕜 K.space) :
    K.toPreAbstractSimplicialComplex.IsPure (finrank 𝕜 (vectorSpan 𝕜 K.space)) := by
  refine PreAbstractSimplicialComplex.isPure_iff.2 fun s hs ↦ ?_
  obtain ⟨t, hst, ht⟩ := hK.exists_le_maximal hs
  refine ⟨t, ht.prop, hst, ?_⟩
  have hfacet : t ∈ K.facets := ⟨ht.prop, fun u hu htu ↦ ht.eq_of_le hu htu⟩
  rw [← finrank_direction_affineSpan_add_one ht.prop,
    affineSpan_eq_affineSpan_space_of_mem_facets hK hconv hfacet, direction_affineSpan]

/-- If the underlying space of a complex with finitely many faces is convex and spans `E`, then
every face lies in a face with `finrank 𝕜 E + 1` vertices. -/
theorem isPure_of_affineSpan_space_eq_top (hK : K.faces.Finite) (hconv : Convex 𝕜 K.space)
    (hspan : affineSpan 𝕜 K.space = ⊤) :
    K.toPreAbstractSimplicialComplex.IsPure (finrank 𝕜 E) := by
  have h := isPure_of_convex_space hK hconv
  rwa [← direction_affineSpan, hspan, AffineSubspace.direction_top, finrank_top] at h

/-- In a complex with finitely many faces and convex underlying space, the facets are the faces of
the dimension of the underlying space. -/
theorem mem_facets_iff_card_eq (hK : K.faces.Finite) (hconv : Convex 𝕜 K.space) :
    s ∈ K.facets ↔ s ∈ K.faces ∧ s.card = finrank 𝕜 (vectorSpan 𝕜 K.space) + 1 := by
  have hpure := isPure_of_convex_space hK hconv
  refine ⟨fun hs ↦ ⟨hs.1, hpure.card_eq_of_maximal ⟨hs.1, fun t ht hst ↦ (hs.2 ht hst).ge⟩⟩,
    fun hs ↦ ⟨hs.1, fun t ht hst ↦ Finset.eq_of_subset_of_card_le hst ?_⟩⟩
  exact (hpure.card_le ht).trans_eq hs.2.symm

end Geometry.SimplicialComplex
