/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
import TauCeti.Analysis.Convex.SimplicialComplex.Basic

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
  [Module 𝕜 E] {K : SimplicialComplex 𝕜 E} {s : Finset E}

/-- **A facet of a triangulation of a convex set spans the set.** In a complex with finitely many
faces and convex underlying space, the affine span of a facet is that of the underlying space. -/
theorem affineSpan_eq_affineSpan_space_of_mem_facets (hK : K.faces.Finite)
    (hconv : Convex 𝕜 K.space) (hs : s ∈ K.facets) :
    affineSpan 𝕜 (s : Set E) = affineSpan 𝕜 K.space := by
  refine (affineSpan_mono 𝕜 (K.subset_space hs.1)).antisymm (affineSpan_le.2 fun y hy ↦ ?_)
  -- Near its centroid `x`, the facet `s` contains the segment from `x` to `y`.
  have hne := K.nonempty_of_mem_faces hs.1
  have hx := s.centroid_mem_convexHull (R := 𝕜) hne
  obtain ⟨u, hu, ε, hε, hεu⟩ := exists_mem_faces_forall_add_smul_sub_mem_convexHull hK
    (hconv.segment_subset (K.convexHull_subset_space hs.1 hx) hy)
  have hxu := hεu 0 le_rfl hε.le
  rw [zero_smul, add_zero] at hxu
  have hsu : s ⊆ u := fun v hv ↦ by
    have hw := s.sum_centroidWeights_eq_one_of_nonempty 𝕜 hne
    rw [Finset.centroid_def, s.affineCombination_eq_linear_combination _ _ hw] at hxu
    exact mem_of_sum_smul_mem_convexHull hs.1 hu (by simp) hw hxu hv (by simp [hne.ne_empty])
  obtain rfl := hs.2 hu hsu
  convert AffineMap.lineMap_mem ε⁻¹ (convexHull_subset_affineSpan _ hx)
    (convexHull_subset_affineSpan _ (hεu ε hε.le le_rfl)) using 1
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
  rwa [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top 𝕜 E E hspan, finrank_top] at h

/-- In a complex with finitely many faces and convex underlying space, the facets are the faces of
the dimension of the underlying space. -/
theorem mem_facets_iff_card_eq (hK : K.faces.Finite) (hconv : Convex 𝕜 K.space) :
    s ∈ K.facets ↔ s ∈ K.faces ∧ s.card = finrank 𝕜 (vectorSpan 𝕜 K.space) + 1 :=
  (mem_facets.trans maximal_iff.symm).trans
    (isPure_of_convex_space hK hconv).maximal_iff_card_eq

end Geometry.SimplicialComplex
