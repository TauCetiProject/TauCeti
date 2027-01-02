/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.Analysis.Convex.Exposed.Face
public import TauCeti.Geometry.Convex.Polytope.Basic
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Polyhedron.Face
import TauCeti.Analysis.Convex.Polyhedron.Face.Ridge

/-!
# Simplicial polytopes

A convex polytope is *simplicial* when each of its facets is a simplex, that is, when the vertices
of every facet are affinely independent (`Set.IsSimplicialPolytope`). Simplices are simplicial,
and so is every polytope of dimension at most two: its facets are points or segments.

In a simplicial polytope in a finite-dimensional space every proper face, not only every facet, is
a simplex, and the faces of that simplex are faces of the polytope. Precisely, the vertices of a
proper face `F` are affinely independent, and every set `S` of them spans a face `convexHull ℝ S`
of the polytope whose rank is the number `S.ncard` of its vertices. As every face is the hull of
the vertices it contains, the faces inside a proper face of rank `k` thus correspond to the subsets
of its `k` vertices; this local structure is what the counting of faces of simplicial polytopes
rests on.

A nonempty proper face lies in a facet (`IsExposed.exists_isFacet_superset`), whose vertices are
affinely independent by assumption, so the vertices of the face are affinely independent too. The
hull of a subset of the vertices of a simplex is an extreme subset of the simplex
(`AffineIndependent.isExtreme_convexHull_inter`); it is then an extreme, hence exposed, subset of
the polytope, which is a polyhedron (`IsExtreme.isExposed_of_isConvexPolyhedron`).

## Main definitions

* `Set.IsSimplicialPolytope P`: `P` is a convex polytope whose facets have affinely independent
  vertices.

## Main results

* `Set.IsConvexPolytope.isSimplicialPolytope_of_affineIndependent`: a polytope with affinely
  independent vertices is simplicial.
* `AffineIndependent.isSimplicialPolytope_convexHull`: a simplex is a simplicial polytope.
* `Set.IsConvexPolytope.isSimplicialPolytope_of_finrank_le_two`: a polytope of dimension at most
  two is simplicial.
* `Set.IsSimplicialPolytope.affineIndependent_extremePoints_of_isExposed`: the vertices of a proper
  face of a simplicial polytope are affinely independent.
* `Set.IsSimplicialPolytope.isExposed_convexHull_of_subset_extremePoints`: every set of vertices of
  a proper face spans a face.
* `Set.IsSimplicialPolytope.faceRank_convexHull_of_subset_extremePoints`: the face spanned by `S`
  has rank `S.ncard`.
* `Set.IsSimplicialPolytope.faceRank_eq_ncard_extremePoints`: the rank of a proper face is its
  number of vertices.

## References

* G. M. Ziegler, *Discrete Geometry I*, preliminary lecture notes, FU Berlin, winter term 2013/14,
  Lemma 2.41 and Corollary 2.45,
  `https://wikis.fu-berlin.de/download/attachments/528515139/Ziegler%20DiscGeo%20Lec%20Notes%20Parts%201-9.pdf`.
-/

public section

open Module

namespace Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {P F S : Set E}

/-- A **simplicial polytope**: a convex polytope each of whose facets is a simplex, that is, has
affinely independent vertices. The empty set, a point, a segment and every polygon are
simplicial. -/
structure IsSimplicialPolytope (P : Set E) : Prop where
  /-- A simplicial polytope is a convex polytope. -/
  isConvexPolytope : IsConvexPolytope P
  /-- The vertices of each facet of a simplicial polytope are affinely independent. -/
  affineIndependent_extremePoints_of_isFacet ⦃F : Set E⦄ :
    IsFacet P F → AffineIndependent ℝ ((↑) : F.extremePoints ℝ → E)

/-- A simplicial polytope is a convex polytope whose facets have affinely independent vertices. -/
theorem isSimplicialPolytope_iff : IsSimplicialPolytope P ↔ IsConvexPolytope P ∧
    ∀ F, IsFacet P F → AffineIndependent ℝ ((↑) : F.extremePoints ℝ → E) :=
  ⟨fun h => ⟨h.isConvexPolytope, fun _ => (h.affineIndependent_extremePoints_of_isFacet ·)⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁, h₂⟩⟩

namespace IsConvexPolytope

/-- A convex polytope with affinely independent vertices is simplicial. -/
theorem isSimplicialPolytope_of_affineIndependent (hP : IsConvexPolytope P)
    (h : AffineIndependent ℝ ((↑) : P.extremePoints ℝ → E)) : IsSimplicialPolytope P :=
  ⟨hP, fun _ hF => h.mono hF.isExposed.isExtreme.extremePoints_subset_extremePoints⟩

/-- A convex polytope of dimension at most two is simplicial: its facets are points or
segments. -/
theorem isSimplicialPolytope_of_finrank_le_two (hP : IsConvexPolytope P)
    (hd : finrank ℝ (vectorSpan ℝ P) ≤ 2) : IsSimplicialPolytope P :=
  ⟨hP, fun F hF =>
    have := (hP.of_isExposed hF.isExposed).finiteDimensional_vectorSpan
    (collinear_iff_finrank_le_one.mpr (by have := hF.finrank_vectorSpan_add_one; omega) :
      Collinear ℝ F).affineIndependent_extremePoints⟩

end IsConvexPolytope

/-- A **simplex**, the convex hull of a finite affinely independent set, is a simplicial
polytope. -/
theorem _root_.AffineIndependent.isSimplicialPolytope_convexHull {s : Set E}
    (hs : AffineIndependent ℝ ((↑) : s → E)) (hfin : s.Finite) :
    IsSimplicialPolytope (convexHull ℝ s) :=
  hfin.isConvexPolytope_convexHull.isSimplicialPolytope_of_affineIndependent
    (hs.mono extremePoints_convexHull_subset)

namespace IsSimplicialPolytope

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]

/-- **Proper faces of a simplicial polytope are simplices.** The vertices of a proper face of a
simplicial polytope in a finite-dimensional space are affinely independent. -/
theorem affineIndependent_extremePoints_of_isExposed (hP : IsSimplicialPolytope P)
    (hF : IsExposed ℝ P F) (hFP : F ≠ P) :
    AffineIndependent ℝ ((↑) : F.extremePoints ℝ → E) := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · rw [extremePoints_empty]
    exact affineIndependent_of_subsingleton ℝ _
  obtain ⟨G, hG, hFG⟩ :=
    hF.exists_isFacet_superset hP.isConvexPolytope.isConvexPolyhedron hne hFP
  exact (hP.affineIndependent_extremePoints_of_isFacet hG).mono
    (hF.mono hG.isExposed.subset hFG).isExtreme.extremePoints_subset_extremePoints

/-- In a simplicial polytope in a finite-dimensional space, every set of vertices of a proper face
spans a face of the polytope. -/
theorem isExposed_convexHull_of_subset_extremePoints (hP : IsSimplicialPolytope P)
    (hF : IsExposed ℝ P F) (hFP : F ≠ P) (hS : S ⊆ F.extremePoints ℝ) :
    IsExposed ℝ P (convexHull ℝ S) := by
  have hext := (hP.affineIndependent_extremePoints_of_isExposed hF hFP).isExtreme_convexHull_inter S
  rw [(hP.isConvexPolytope.of_isExposed hF).convexHull_extremePoints, inter_eq_right.mpr hS]
    at hext
  exact (hF.isExtreme.trans hext).isExposed_of_isConvexPolyhedron
    hP.isConvexPolytope.isConvexPolyhedron (convex_convexHull ℝ S)

/-- In a simplicial polytope in a finite-dimensional space, the face spanned by a set `S` of
vertices of a proper face has rank `S.ncard`. -/
theorem faceRank_convexHull_of_subset_extremePoints (hP : IsSimplicialPolytope P)
    (hF : IsExposed ℝ P F) (hFP : F ≠ P) (hS : S ⊆ F.extremePoints ℝ) :
    faceRank (convexHull ℝ S) = S.ncard :=
  ((hP.affineIndependent_extremePoints_of_isExposed hF hFP).mono hS).faceRank_convexHull
    ((hP.isConvexPolytope.of_isExposed hF).finite_extremePoints.subset hS)

/-- In a simplicial polytope in a finite-dimensional space, the rank of a proper face is its number
of vertices. -/
theorem faceRank_eq_ncard_extremePoints (hP : IsSimplicialPolytope P) (hF : IsExposed ℝ P F)
    (hFP : F ≠ P) : faceRank F = (F.extremePoints ℝ).ncard := by
  conv_lhs => rw [← (hP.isConvexPolytope.of_isExposed hF).convexHull_extremePoints]
  exact hP.faceRank_convexHull_of_subset_extremePoints hF hFP Subset.rfl

end IsSimplicialPolytope

end Set
