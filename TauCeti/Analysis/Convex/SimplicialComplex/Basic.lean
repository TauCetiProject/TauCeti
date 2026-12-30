/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Hull

/-!
# Vertices and underlying spaces of geometric simplicial complexes

Points of faces are vertices, the vertex set is monotone under inclusion of complexes, and it is
finite exactly when the face set is. A simplex is the convex hull of the points in it of any set
containing the vertices (`Geometry.SimplicialComplex.convexHull_inter_convexHull_eq`). If every
point of a set `A` in the underlying space is a vertex, as for a full lattice triangulation and its
lattice, a face with vertices in `A` contains no other points of `A`
(`Geometry.SimplicialComplex.convexHull_inter_eq_of_inter_subset_vertices`). If a nonnegative
combination of vertices of one face lies in the convex hull of another face, dilated by the sum of
the coefficients, then the vertices with nonzero coefficient belong to that other face
(`Geometry.SimplicialComplex.mem_of_sum_smul_mem_smul_convexHull`). The underlying space lies in the
affine span of the vertices, so its `vectorSpan` is finite-dimensional when there are finitely many
of them. It is compact for a finite face set, and closed when its closed simplices form a locally
finite family.
-/

public section

open scoped Pointwise

namespace Geometry.SimplicialComplex

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : SimplicialComplex 𝕜 E}

/-- Every point of a face of a geometric complex is a vertex. -/
theorem mem_vertices_of_mem_faces {s : Finset E} (hs : s ∈ K.faces) {x : E} (hx : x ∈ s) :
    x ∈ K.vertices :=
  K.down_closed hs (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)

/-- The vertices of a subcomplex are vertices of the larger complex. -/
theorem vertices_mono {L : SimplicialComplex 𝕜 E} (h : K ≤ L) : K.vertices ⊆ L.vertices :=
  fun _ hx => h hx

/-- A geometric complex with finitely many faces has finitely many vertices. -/
theorem finite_vertices (hK : K.faces.Finite) : K.vertices.Finite := by
  rw [vertices_eq]
  exact hK.biUnion fun s _ => s.finite_toSet

/-- A geometric complex with finitely many vertices has finitely many faces. -/
theorem finite_faces_of_finite_vertices (hK : K.vertices.Finite) : K.faces.Finite :=
  hK.toFinset.powerset.finite_toSet.subset fun _ hs => Finset.mem_coe.2 <|
    Finset.mem_powerset.2 <| hK.subset_toFinset.2 fun _ hx => mem_vertices_of_mem_faces hs hx

/-- If `A` contains the vertices of a complex, then the convex hull of the points of `A` in a
simplex of the complex is the simplex. -/
theorem convexHull_inter_convexHull_eq {A : Set E} (hKA : K.vertices ⊆ A) {s : Finset E}
    (hs : s ∈ K.faces) :
    convexHull 𝕜 (A ∩ convexHull 𝕜 (s : Set E)) = convexHull 𝕜 (s : Set E) :=
  TauCeti.convexHull_inter_convexHull_of_subset fun _ hx => hKA (mem_vertices_of_mem_faces hs hx)

/-- If every point of a set `A` in the underlying space of a complex is a vertex, then a face with
vertices in `A` contains no points of `A` but its vertices. For a full lattice triangulation, `A`
is the lattice. Other vertices of the complex need not lie in `A`. -/
theorem convexHull_inter_eq_of_inter_subset_vertices {A : Set E} (hK : K.space ∩ A ⊆ K.vertices)
    {s : Finset E} (hs : s ∈ K.faces) (hsA : (s : Set E) ⊆ A) :
    convexHull 𝕜 (s : Set E) ∩ A = s :=
  Set.Subset.antisymm
    (fun _ hx => (K.vertex_mem_convexHull_iff
      (hK ⟨K.convexHull_subset_space hs hx.1, hx.2⟩) hs).1 hx.1)
    fun _ hx => ⟨subset_convexHull 𝕜 _ hx, hsA hx⟩

/-- If a combination with nonnegative coefficients `x i`, supported on a face `s` of a complex, lies
in the convex hull of a face `t` dilated by the sum of the coefficients, then it is supported on
`t`. -/
theorem mem_of_sum_smul_mem_smul_convexHull {𝕜 E ι : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {K : SimplicialComplex 𝕜 E}
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {I : Finset ι} {x : ι → 𝕜} {v : ι → E}
    (hx : ∀ i ∈ I, 0 ≤ x i) (hxs : ∀ i ∈ I, x i ≠ 0 → v i ∈ s)
    (h : ∑ i ∈ I, x i • v i ∈ (∑ i ∈ I, x i) • convexHull 𝕜 (t : Set E)) {i : ι} (hi : i ∈ I)
    (hxi : x i ≠ 0) : v i ∈ t := by
  classical
  have hpos : 0 < ∑ i ∈ I, x i := Finset.sum_pos' hx ⟨i, hi, (hx i hi).lt_of_ne' hxi⟩
  -- the center of mass of the points of nonzero weight lies in the face `s ∩ t` of the simplex `s`,
  -- which is an extreme subset
  let J := {i ∈ I | x i ≠ 0}
  have hJ0 : ∀ j ∈ J, 0 ≤ x j := fun j hj ↦ hx j (Finset.mem_filter.1 hj).1
  have hJs : ∀ j ∈ J, v j ∈ (s : Set E) := fun j hj ↦
    hxs j (Finset.mem_filter.1 hj).1 (Finset.mem_filter.1 hj).2
  have hJt : J.centerMass x v ∈ convexHull 𝕜 (t : Set E) := by
    rw [Finset.centerMass_filter_ne_zero]
    exact (Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne' _ _).1 h
  have hJst := K.inter_subset_convexHull hs ht
    ⟨J.centerMass_mem_convexHull hJ0 (by rwa [Finset.sum_filter_ne_zero]) hJs, hJt⟩
  have hvi := ((K.indep hs).isExtreme_convexHull_inter (t : Set E)).mem_of_centerMass_mem hJ0
    (convexHull_mono (Set.image_subset_iff.2 hJs)) hJst (Finset.mem_filter.2 ⟨hi, hxi⟩)
    ((hx i hi).lt_of_ne' hxi)
  exact (K.vertex_mem_convexHull_iff (mem_vertices_of_mem_faces hs (hxs i hi hxi)) ht).1
    (convexHull_mono Set.inter_subset_right hvi)

/-- The underlying space of a geometric complex lies in the affine span of its vertices. -/
theorem space_subset_affineSpan_vertices : K.space ⊆ affineSpan 𝕜 K.vertices := fun x hx => by
  obtain ⟨s, hs, hxs⟩ := mem_space_iff.1 hx
  exact affineSpan_mono 𝕜 (fun _ hy => mem_vertices_of_mem_faces hs hy)
    (convexHull_subset_affineSpan _ hxs)

/-- The underlying space of a geometric complex with finitely many vertices spans a
finite-dimensional space of directions. -/
theorem finiteDimensional_vectorSpan_space {𝕜 E : Type*} [DivisionRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {K : SimplicialComplex 𝕜 E} (hK : K.vertices.Finite) :
    FiniteDimensional 𝕜 (vectorSpan 𝕜 K.space) := by
  have := finite_vectorSpan_of_finite 𝕜 hK
  refine Submodule.finiteDimensional_of_le (S₂ := vectorSpan 𝕜 K.vertices) ?_
  simpa only [direction_affineSpan] using
    AffineSubspace.direction_le (affineSpan_le.2 K.space_subset_affineSpan_vertices)

/-- The underlying space of a geometric complex with finitely many faces is compact. -/
theorem isCompact_space_of_finite {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderClosedTopology 𝕜] [CompactIccSpace 𝕜]
    [IsTopologicalRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] {K : SimplicialComplex 𝕜 E}
    (hK : K.faces.Finite) : IsCompact K.space := by
  rw [space]
  exact hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull (𝕜 := 𝕜)

/-- The underlying space of a geometric complex in a Hausdorff space is closed when its closed
simplices form a locally finite family: it is a locally finite union of compact convex hulls. -/
theorem isClosed_space_of_locallyFinite {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderClosedTopology 𝕜] [CompactIccSpace 𝕜]
    [IsTopologicalRing 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E] {K : SimplicialComplex 𝕜 E}
    (hK : LocallyFinite fun s : K.faces => convexHull 𝕜 (s : Set E)) : IsClosed K.space := by
  rw [space, Set.biUnion_eq_iUnion]
  exact hK.isClosed_iUnion fun s => s.val.finite_toSet.isClosed_convexHull 𝕜

/-- The affine dimension of a face plus one is its number of vertices. -/
theorem finrank_direction_affineSpan_add_one {𝕜 E : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {K : SimplicialComplex 𝕜 E} {s : Finset E}
    (hs : s ∈ K.faces) :
    Module.finrank 𝕜 (affineSpan 𝕜 (s : Set E)).direction + 1 = s.card := by
  have := (K.nonempty_of_mem_faces hs).coe_sort
  rw [direction_affineSpan, ← Finset.setOfPred_mem, ← Subtype.range_coe_subtype]
  simpa using (K.indep hs).finrank_vectorSpan_add_one

end Geometry.SimplicialComplex
