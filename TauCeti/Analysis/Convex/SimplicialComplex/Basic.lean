/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Hull

/-!
# Vertices and underlying spaces of geometric simplicial complexes

Points of faces are vertices, the vertex set is monotone under inclusion of complexes, and it is
finite exactly when the face set is. A simplex is the convex hull of the points in it of any set
containing the vertices (`Geometry.SimplicialComplex.convexHull_inter_convexHull_eq`). If every
point of a set `A` in the underlying space is a vertex, as for a full lattice triangulation and its
lattice, a face with vertices in `A` contains no other points of `A`
(`Geometry.SimplicialComplex.convexHull_inter_eq_of_inter_subset_vertices`). A face whose centroid
lies in another simplex is a face of that simplex
(`Geometry.SimplicialComplex.subset_of_centroid_mem_convexHull`). The underlying
space lies in the affine span of the vertices, so its `vectorSpan` is finite-dimensional when there
are finitely many of them. It is compact for a finite face set, and closed when its closed simplices
form a locally finite family.
-/

public section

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

/-- A face that contains the centroid of another face contains that face. -/
theorem subset_of_centroid_mem_convexHull {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {K : SimplicialComplex 𝕜 E}
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (h : s.centroid 𝕜 id ∈ convexHull 𝕜 (t : Set E)) : s ⊆ t := by
  intro v hv
  by_contra hvt
  have hne := K.nonempty_of_mem_faces hs
  have := hne.to_subtype
  -- The centroid lies in the span of `s ∩ t`, so its barycentric coordinate at `v` vanishes.
  have hmem := convexHull_subset_affineSpan _
    (K.inter_subset_convexHull hs ht ⟨s.centroid_mem_convexHull hne, h⟩)
  rw [← Finset.centroid_univ, ← Subtype.image_preimage_coe] at hmem
  have hzero := (K.indep hs).eq_zero_of_affineCombination_mem_affineSpan
    (Finset.sum_centroidWeights_eq_one_of_nonempty 𝕜 _ Finset.univ_nonempty) hmem
    (Finset.mem_univ ⟨v, hv⟩) hvt
  simp [hne.ne_empty] at hzero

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
