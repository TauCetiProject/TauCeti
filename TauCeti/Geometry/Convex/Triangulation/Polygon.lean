/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Geometry.Convex.EmptyLatticeSimplex

/-!
# Unimodular triangulations of lattice polygons

Let `L : Submodule ℤ E` be a lattice in a real vector space `E`, and let `P` be a lattice polytope
of dimension at most two: a point, a segment or a polygon, in a space `E` of any dimension. A
lattice triangulation of `P` whose vertices are all the lattice points of `P` is unimodular, that
is, each of its faces has index `1`. In particular `P` has a regular unimodular triangulation.

The hypotheses are needed: `TauCeti.Examples.Geometry.Convex.Triangulation.Polygon` has a segment
with a triangulation that misses a lattice point and is not unimodular, and
`TauCeti.Examples.Geometry.Convex.Triangulation.Reeve` has Reeve's tetrahedra of index `q ≥ 2`,
which have no unimodular lattice triangulation.

## Main statements

* `Submodule.IsLatticeTriangulation.latticeIndex_eq_one_of_finrank_le_two`: if a lattice
  triangulation of a set of dimension at most two has every lattice point of the set as a vertex,
  then its faces have index `1`.
* `Submodule.IsLatticePolytope.exists_isRegular_latticeIndex_eq_one`: a lattice polytope of
  dimension at most two has a regular lattice triangulation whose vertices are exactly its lattice
  points and whose faces have index `1`.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3,
  Proposition 1.1 and the remark before it.
-/

public section

open Geometry Module

namespace Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E} {P : Set E}

/-- **Full triangulations of lattice polygons are unimodular.** Let `K` be a lattice triangulation
of a set `P` of dimension at most two. If every lattice point of `P` is a vertex of `K`, then every
face of `K` has index `1`. The set `P` need not be convex. -/
theorem IsLatticeTriangulation.latticeIndex_eq_one_of_finrank_le_two
    {K : SimplicialComplex ℝ E} (hK : L.IsLatticeTriangulation K P) (hfull : P ∩ L ⊆ K.vertices)
    (hdim : finrank ℝ (vectorSpan ℝ P) ≤ 2) {s : Finset E} (hs : s ∈ K.faces) :
    L.latticeIndex s = 1 := by
  obtain ⟨hfin, hvert, rfl⟩ := hK
  have := SimplicialComplex.finiteDimensional_vectorSpan_space
    (SimplicialComplex.finite_vertices hfin)
  -- A face has at most three vertices, and it is empty because `K` is full.
  have hcard := SimplicialComplex.finrank_direction_affineSpan_add_one hs
  have hle : finrank ℝ (affineSpan ℝ (s : Set E)).direction ≤ finrank ℝ (vectorSpan ℝ K.space) := by
    rw [direction_affineSpan]
    exact Submodule.finrank_mono (vectorSpan_mono ℝ (K.subset_space hs))
  exact L.latticeIndex_eq_one_of_card_le_three (by omega)
    (K.convexHull_inter_eq_of_inter_subset_vertices hfull hs fun x hx =>
      hvert (SimplicialComplex.mem_vertices_of_mem_faces hs hx))

/-- **Unimodular triangulations of lattice polygons.** A lattice polytope of dimension at most two
has a regular lattice triangulation whose vertices are exactly its lattice points and all of whose
faces have index `1`. -/
theorem IsLatticePolytope.exists_isRegular_latticeIndex_eq_one [L.IsLattice ℝ]
    (hP : L.IsLatticePolytope ℝ P) (hdim : finrank ℝ (vectorSpan ℝ P) ≤ 2) :
    ∃ K : SimplicialComplex ℝ E, L.IsLatticeTriangulation K P ∧ K.IsRegular ∧
      K.vertices = P ∩ L ∧ ∀ s ∈ K.faces, L.latticeIndex s = 1 := by
  obtain ⟨K, hK, hreg, hvert⟩ := hP.exists_isRegular_vertices_eq
  exact ⟨K, hK, hreg, hvert, fun _ hs =>
    hK.latticeIndex_eq_one_of_finrank_le_two hvert.ge hdim hs⟩

end Submodule
