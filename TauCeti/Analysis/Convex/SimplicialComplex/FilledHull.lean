/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import TauCeti.Analysis.Convex.Polyhedron.Basic
public import TauCeti.Analysis.Convex.SimplicialComplex.Restrict
public import TauCeti.Topology.FilledHull
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Tactic.TypeStar
import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
import TauCeti.Analysis.Convex.SimplicialComplex.Regular
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Triangulating the filled hull of a finite polyhedral set

A bounded finite union of convex polyhedra has a finite geometric triangulation of its filled
hull. The union and each input polyhedron are carriers of subcomplexes of that triangulation
(`TauCeti.exists_simplicialComplex_space_eq_filledHull_iUnion`). The triangulation may add vertices.

The proof starts with a finite triangulation of a convex polytope containing the filled hull.
The subdivision theorem
`Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty`
makes each closed simplex lie in every input polyhedron that its relative interior meets.
A relative interior disjoint from the union is convex and lies in one complementary component.
If that relative interior meets the filled hull, it lies inside the filled hull. Since the filled
hull is closed, it contains the entire simplex. The simplices contained in the filled hull give
the required triangulation.

Taking the edges of a simple planar polygon as the input polyhedra gives a triangulation of the
filled polygon in which each original edge is the carrier of a subcomplex.

## References

* E. E. Moise, *Geometric Topology in Dimensions 2 and 3*, Springer (1977),
  Chapter 2, triangulation of polygonal disks by cutting along the lines through their edges.
-/

public section

open Set Geometry Geometry.SimplicialComplex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Finite ι]

/-- The filled hull of a bounded finite union of convex polyhedra has a finite geometric
triangulation. Its restrictions to each input polyhedron and to their union have exactly those
underlying spaces. The triangulation may introduce additional vertices. -/
theorem exists_simplicialComplex_space_eq_filledHull_iUnion {C : ι → Set E}
    (hC : ∀ i, IsConvexPolyhedron (C i)) (hCb : Bornology.IsBounded (⋃ i, C i)) :
    ∃ K : SimplicialComplex ℝ E, K.faces.Finite ∧ K.space = filledHull (⋃ i, C i) ∧
      (K.restrictConvexHull (⋃ i, C i)).space = ⋃ i, C i ∧
      ∀ i, (K.restrictConvexHull (C i)).space = C i := by
  let S := ⋃ i, C i
  let H := filledHull S
  have hSH : S ⊆ H := subset_filledHull
  have hHclosed : IsClosed H :=
    (isClosed_iUnion_of_finite fun i => (hC i).isClosed).isClosed_filledHull
  obtain ⟨r, hr⟩ := (isBounded_filledHull.mpr hCb).subset_closedBall (0 : E)
  obtain ⟨A, hA, -⟩ := Convex.exists_subset_interior_convexHull_finset_of_isCompact
    (convex_closedBall (0 : E) r) (isCompact_closedBall 0 r) (t := univ) Filter.univ_mem
  obtain ⟨K₀, hK₀fin, -, hK₀space, -⟩ := A.finite_toSet.exists_isRegular_vertices_eq ℝ
  obtain ⟨K, hsub, hKfin, hKC⟩ := exists_isSubdivision_convexHull_subset_of_inter_nonempty hK₀fin hC
  have hHK : H ⊆ K.space := by
    rw [hsub.space_eq, hK₀space]
    exact hr.trans (hA.trans interior_subset)
  have hKS (s : Finset E) (hs : s ∈ K.faces)
      (hne : (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ S).Nonempty) :
      convexHull ℝ (s : Set E) ⊆ S := by
    obtain ⟨x, hx, hxS⟩ := hne
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxS
    exact (hKC s hs i ⟨x, hx, hxi⟩).trans (subset_iUnion C i)
  have hKH (s : Finset E) (hs : s ∈ K.faces)
      (hne : (intrinsicInterior ℝ (convexHull ℝ (s : Set E)) ∩ H).Nonempty) :
      convexHull ℝ (s : Set E) ⊆ H := by
    rcases disjoint_or_nonempty_inter (intrinsicInterior ℝ (convexHull ℝ (s : Set E))) S with
      hdisj | hmeet
    · have hconv := convex_convexHull ℝ (s : Set E)
      have hinside := hconv.intrinsicInterior.isPreconnected.subset_filledHull hdisj hne
      obtain ⟨x, hx, -⟩ := hne
      intro y hy
      have hseg := hconv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hx (subset_intrinsicClosure hy)
      exact hHclosed.closure_subset_iff.mpr (hseg.trans hinside)
        (segment_subset_closure_openSegment (right_mem_segment ℝ x y))
    · exact (hKS s hs hmeet).trans hSH
  refine ⟨K.restrictConvexHull H, hKfin.subset restrictConvexHull_le,
    (space_restrictConvexHull hKH).trans (inter_eq_right.mpr hHK), ?_, ?_⟩
  · change ((K.restrictConvexHull H).restrictConvexHull S).space = S
    rw [restrictConvexHull_restrictConvexHull, inter_eq_right.mpr hSH,
      space_restrictConvexHull hKS, inter_eq_right.mpr (hSH.trans hHK)]
  · intro i
    have hi := (subset_iUnion C i).trans hSH
    rw [restrictConvexHull_restrictConvexHull, inter_eq_right.mpr hi,
      space_restrictConvexHull (fun s hs => hKC s hs i), inter_eq_right.mpr (hi.trans hHK)]

end TauCeti
