/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Regular
public import TauCeti.Geometry.Convex.Polytope.Lattice

/-!
# Full regular triangulations of lattice polytopes

Let `L : Submodule ℤ E` be a lattice in a vector space `E` over an Archimedean linearly ordered
field `𝕜`, such as `ℚ` or `ℝ`. A lattice triangulation of a set `P` is a finite geometric
simplicial complex with vertices in `L` and underlying space `P`.

A lattice polytope has a regular lattice triangulation that is full: its vertices are all the
lattice points of the polytope. Full triangulations are the starting point for triangulations into
simplices of small index, since a face of a full triangulation contains no lattice points but its
vertices (`Geometry.SimplicialComplex.convexHull_inter_eq_of_vertices_eq` with `A = L`).

## Main definitions

* `Submodule.IsLatticeTriangulation L K P`: the complex `K` is a lattice triangulation of `P`.

## Main statements

* `Submodule.IsLatticePolytope.exists_isRegular_vertices_eq`: for `[L.IsLattice 𝕜]`, every
  lattice polytope has a regular lattice triangulation whose vertices are exactly its lattice
  points.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Lemma 2.1.
-/

public section

open Geometry

namespace Submodule

variable {𝕜 E : Type*} [AddCommGroup E] {L : Submodule ℤ E} {P : Set E}

/-- A lattice triangulation of `P` is a geometric simplicial complex with finitely many faces,
vertices in `L` and underlying space `P`. -/
structure IsLatticeTriangulation [Ring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E] (L : Submodule ℤ E)
    (K : SimplicialComplex 𝕜 E) (P : Set E) : Prop where
  /-- The complex has finitely many faces. -/
  finite_faces : K.faces.Finite
  /-- Every vertex is a lattice point. -/
  vertices_subset : K.vertices ⊆ L
  /-- The underlying space is `P`. -/
  space_eq : K.space = P

/-- **Full regular triangulations.** For a lattice `L` over an Archimedean field, every lattice
polytope has a regular lattice triangulation whose vertices are exactly its lattice points. -/
theorem IsLatticePolytope.exists_isRegular_vertices_eq [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Archimedean 𝕜] [Module 𝕜 E] [L.IsLattice 𝕜]
    (hP : L.IsLatticePolytope 𝕜 P) : ∃ K : SimplicialComplex 𝕜 E,
      L.IsLatticeTriangulation K P ∧ K.IsRegular ∧ K.vertices = P ∩ L := by
  obtain ⟨K, hfin, hvert, hspace, hreg⟩ := hP.finite_inter.exists_isRegular_vertices_eq 𝕜
  exact ⟨K, ⟨hfin, hvert.trans_subset Set.inter_subset_right,
    hspace.trans hP.convexHull_inter_eq⟩, hreg, hvert⟩

end Submodule
