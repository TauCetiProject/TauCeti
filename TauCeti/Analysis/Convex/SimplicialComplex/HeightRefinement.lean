/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Regular
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Glue
import TauCeti.Analysis.Convex.SimplicialComplex.Restrict

/-!
# Refining a simplicial complex by heights

Let `K` be a geometric simplicial complex, `A` a set of points containing the vertices of `K`, with
finitely many points in each simplex of `K`, and `ω` a height function. For example, `A` can be a
finite set, or a lattice containing the vertices. On every simplex `convexHull 𝕜 s` of `K`, the
lower faces of the points of `A` in the simplex subdivide it. These subdivisions agree on common
faces, because the subdivision of a face depends only on the heights of the points of `A` in it
(`Set.isLowerFace_inter_convexHull_iff`). So they glue to a subdivision of `K`, whether or not `K`
is regular. It is a simplicial complex when the lower faces are affinely independent, for instance
when the heights are generic on `A`.

This reduces the construction of a subdivision of `K` with prescribed properties to a choice of
heights: the simplices of the subdivision can be studied inside one simplex of `K` at a time. The
heights need not be generic to begin with. When `A` is finite, generic heights that refine them give
a triangulation whose simplices lie in the cells of the given heights, and every nonempty affinely
independent lower face for the given heights is a face of it.

## Main definitions

* `Geometry.SimplicialComplex.refineOfHeights`: the subdivision of `K` by the lower faces of the
  points of `A` in each simplex of `K`.

## Main statements

* `Geometry.SimplicialComplex.mem_faces_refineOfHeights_iff_of_subset`: the faces lying in a given
  simplex of `K` are the lower faces of the points of `A` in that simplex.
* `Geometry.SimplicialComplex.mem_vertices_refineOfHeights`: the vertices are the points that are
  lower faces of the points of `A` in some simplex of `K`.
* `Geometry.SimplicialComplex.isSubdivision_refineOfHeights`: the refinement subdivides `K`.
* `Geometry.SimplicialComplex.exists_isSubdivision_forall_isLowerFace`: any heights on a finite
  set `A` have a generic refinement, whose lower faces form a finite subdivision of `K`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §1.1 for
  regular subdivisions and Corollary 4.18 for a refinement of a triangulation constructed in each
  of its simplices.
* J. A. De Loera, J. Rambau, F. Santos, *Triangulations*, Springer (2010), Chapter 2.
-/

public section

open Set

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E]
  [Module 𝕜 E] {K : SimplicialComplex 𝕜 E} {A : Set E} {ω ω' : E → 𝕜} {s t : Finset E}

/-- The complexes of lower faces of the points of `A` in two simplices of `K` agree on the common
face of the simplices. -/
private theorem pairwise_exists_isExtreme_ofHeights
    (hA : ∀ s ∈ K.faces, (A ∩ convexHull 𝕜 (s : Set E)).Finite) (hKA : K.vertices ⊆ A)
    (hω : ∀ s ∈ K.faces, ∀ t, (A ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω t →
      AffineIndependent 𝕜 ((↑) : t → E)) :
    letI P (s : K.faces) := ofHeights (hA s.val s.property) ω (hω s.val s.property)
    Pairwise fun s s' => ∀ x ∈ (P s).space ∩ (P s').space, ∃ F, x ∈ F ∧
      IsExtreme 𝕜 (P s).space F ∧ IsExtreme 𝕜 (P s').space F ∧
        (P s).restrict F ≤ (P s').restrict F := by
  classical
  intro s s' _ x hx
  simp only [space_ofHeights, convexHull_inter_convexHull_eq hKA (Subtype.property _)] at hx ⊢
  refine ⟨convexHull 𝕜 (s.val ∩ s'.val : Set E), K.inter_subset_convexHull s.property
    s'.property hx, (K.indep s.property).isExtreme_convexHull_inter _, ?_, fun t ht => ?_⟩
  · rw [inter_comm]
    exact (K.indep s'.property).isExtreme_convexHull_inter _
  · rw [← Finset.coe_inter] at ht ⊢
    obtain ⟨ht, htF⟩ := mem_restrict_faces.1 ht
    obtain ⟨hne, ht⟩ := mem_faces_ofHeights.1 ht
    have ht' := (isLowerFace_inter_convexHull_iff (hA _ s'.property) (K.indep s'.property)
      Finset.inter_subset_right htF).1 ((isLowerFace_inter_convexHull_iff (hA _ s.property)
        (K.indep s.property) Finset.inter_subset_left htF).2 ht)
    exact mem_restrict_faces.2 ⟨mem_faces_ofHeights.2 ⟨hne, ht'⟩, htF⟩

/-- The refinement of `K` by the heights `ω` on a set `A` that contains the vertices of `K` and has
finitely many points in each simplex of `K`. Its faces are the nonempty lower faces of the points of
`A` in the simplices of `K`, which are required to be affinely independent. -/
def refineOfHeights (K : SimplicialComplex 𝕜 E)
    (hA : ∀ s ∈ K.faces, (A ∩ convexHull 𝕜 (s : Set E)).Finite) (hKA : K.vertices ⊆ A) (ω : E → 𝕜)
    (hω : ∀ s ∈ K.faces, ∀ t, (A ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω t →
      AffineIndependent 𝕜 ((↑) : t → E)) : SimplicialComplex 𝕜 E :=
  glue (fun s : K.faces => ofHeights (hA s.val s.property) ω (hω s.val s.property)) <|
    inter_subset_convexHull_of_isExtreme (pairwise_exists_isExtreme_ofHeights hA hKA hω)

variable {hA : ∀ s ∈ K.faces, (A ∩ convexHull 𝕜 (s : Set E)).Finite} {hKA : K.vertices ⊆ A}
  {hω : ∀ s ∈ K.faces, ∀ t, (A ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω t →
    AffineIndependent 𝕜 ((↑) : t → E)}

/-- The faces of the refinement are the nonempty lower faces of the points of `A` in the simplices
of `K`. -/
@[simp]
theorem mem_faces_refineOfHeights : t ∈ (K.refineOfHeights hA hKA ω hω).faces ↔
    t.Nonempty ∧ ∃ s ∈ K.faces, (A ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω t := by
  simp [refineOfHeights]

/-- The faces of the refinement lying in a given simplex of `K` are the nonempty lower faces of the
points of `A` in that simplex. -/
theorem mem_faces_refineOfHeights_iff_of_subset (hs : s ∈ K.faces)
    (hts : ↑t ⊆ convexHull 𝕜 (s : Set E)) : t ∈ (K.refineOfHeights hA hKA ω hω).faces ↔
      t.Nonempty ∧ (A ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω t := by
  -- Gluing does not change the piece in `s`.
  have h := restrict_glue (pairwise_exists_isExtreme_ofHeights hA hKA hω) (i := ⟨s, hs⟩)
    (convex_convexHull 𝕜 (s : Set E))
    (by rw [space_ofHeights, convexHull_inter_convexHull_eq hKA hs])
  simpa [refineOfHeights, hts] using Set.ext_iff.1 (congrArg (fun L => L.faces) h) t

/-- The refinement depends only on the heights of the points of `A`. -/
theorem refineOfHeights_congr (h : EqOn ω ω' A)
    {hω' : ∀ s ∈ K.faces, ∀ t, (A ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω' t →
      AffineIndependent 𝕜 ((↑) : t → E)} :
    K.refineOfHeights hA hKA ω hω = K.refineOfHeights hA hKA ω' hω' := by
  ext t
  simp only [mem_faces_refineOfHeights, (h.mono inter_subset_left).isLowerFace_iff]

/-- The vertices of the refinement are the points `x` for which `{x}` is a lower face of the points
of `A` in some simplex of `K`. -/
@[simp]
theorem mem_vertices_refineOfHeights {x : E} : x ∈ (K.refineOfHeights hA hKA ω hω).vertices ↔
    ∃ s ∈ K.faces, (A ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω {x} := by
  simp [mem_vertices]

/-- The vertices of the refinement are points of `A`. -/
theorem vertices_refineOfHeights_subset : (K.refineOfHeights hA hKA ω hω).vertices ⊆ A :=
  fun x hx => by
    obtain ⟨s, -, h⟩ := mem_vertices_refineOfHeights.1 hx
    exact (h.subset (by simp)).1

/-- The refinement has finitely many faces when `A` is finite. -/
theorem finite_faces_refineOfHeights (hfin : A.Finite) :
    (K.refineOfHeights hA hKA ω hω).faces.Finite :=
  finite_faces_of_finite_vertices (hfin.subset vertices_refineOfHeights_subset)

/-- The refinement has the same underlying space as `K`. -/
@[simp]
theorem space_refineOfHeights : (K.refineOfHeights hA hKA ω hω).space = K.space := by
  simp only [refineOfHeights, space_glue, space_ofHeights,
    convexHull_inter_convexHull_eq hKA (Subtype.property _)]
  rw [space, biUnion_eq_iUnion]

/-- The refinement of `K` by heights is a subdivision of `K`. -/
theorem isSubdivision_refineOfHeights : (K.refineOfHeights hA hKA ω hω).IsSubdivision K where
  space_eq := space_refineOfHeights
  exists_convexHull_subset t ht := by
    obtain ⟨-, s, hs, h⟩ := mem_faces_refineOfHeights.1 ht
    exact ⟨s, hs, convexHull_min (h.subset.trans inter_subset_right) (convex_convexHull 𝕜 _)⟩

/-- **Refinement by heights.** Let `A` be a finite set containing the vertices of `K`, and `ω₀` any
heights. For some heights `ω`, generic on `A`, there is a finite subdivision `K'` of `K` with
vertices in `A` such that, for every simplex `s` of `K`:

* a face of `K'` lying in `s` is a lower face for `ω` of the points of `A` in `s`, and lies in a
  lower face for `ω₀` of these points;
* every nonempty affinely independent lower face for `ω₀` of the points of `A` in `s` is a face of
  `K'`. -/
theorem exists_isSubdivision_forall_isLowerFace (hA : A.Finite) (hKA : K.vertices ⊆ A)
    (ω₀ : E → 𝕜) : ∃ (K' : SimplicialComplex 𝕜 E) (ω : E → 𝕜), A.IsGenericHeight ω ∧
      K'.IsSubdivision K ∧ K'.faces.Finite ∧ K'.vertices ⊆ A ∧ ∀ s ∈ K.faces,
        (∀ t ∈ K'.faces, ↑t ⊆ convexHull 𝕜 (s : Set E) →
          (A ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω t ∧
            ∃ r, t ⊆ r ∧ (A ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω₀ r) ∧
        ∀ t : Finset E, t.Nonempty → AffineIndependent 𝕜 ((↑) : t → E) →
          (A ∩ convexHull 𝕜 (s : Set E)).IsLowerFace ω₀ t → t ∈ K'.faces := by
  obtain ⟨ω, hω, h⟩ := hA.exists_isGenericHeight_forall_isLowerFace ω₀
  refine ⟨K.refineOfHeights (fun s _ => hA.inter_of_left _) hKA ω
    fun s _ t => (hω.mono inter_subset_left).affineIndependent,
    ω, hω, isSubdivision_refineOfHeights, finite_faces_refineOfHeights hA,
    vertices_refineOfHeights_subset, fun s hs => ⟨fun t ht hts => ?_, fun t hne hind ht => ?_⟩⟩
  · have ht := ((mem_faces_refineOfHeights_iff_of_subset hs hts).1 ht).2
    exact ⟨ht, (h _ inter_subset_left t).1 ht⟩
  · exact mem_faces_refineOfHeights.2 ⟨hne, s, hs, (h _ inter_subset_left t).2 hind ht⟩

end Geometry.SimplicialComplex
