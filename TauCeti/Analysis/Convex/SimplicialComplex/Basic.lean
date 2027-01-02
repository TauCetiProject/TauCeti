/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Algebra.Order.Field.Pi
import TauCeti.Analysis.Convex.FeasibleDirection
import TauCeti.Analysis.Convex.Hull
import TauCeti.Analysis.Convex.Star

/-!
# Vertices and underlying spaces of geometric simplicial complexes

Points of faces are vertices, the vertex set is monotone under inclusion of complexes, and it is
finite exactly when the face set is. A simplex is the convex hull of the points in it of any set
containing the vertices (`Geometry.SimplicialComplex.convexHull_inter_convexHull_eq`). If every
point of a set `A` in the underlying space is a vertex, as for a full lattice triangulation and its
lattice, a face with vertices in `A` contains no other points of `A`
(`Geometry.SimplicialComplex.convexHull_inter_eq_of_inter_subset_vertices`). If a convex
combination of the vertices of a face lies in another simplex, then the vertices of nonzero weight
are vertices of that simplex (`Geometry.SimplicialComplex.mem_of_sum_smul_mem_convexHull`). In a
complex with finitely many faces, a segment in the underlying space starts inside a single simplex
(`Geometry.SimplicialComplex.exists_mem_faces_forall_add_smul_sub_mem_convexHull`). The
underlying space lies in the affine span of the vertices, so its `vectorSpan` is finite-dimensional
when there are finitely many of them, and bounds the number of vertices of a face
(`Geometry.SimplicialComplex.card_le_finrank_vectorSpan_space_add_one`). It is
compact for a finite face set, and closed when its closed simplices form a locally finite family.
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

/-- If a convex combination of the vertices of a face lies in another simplex of the complex, then
every vertex of nonzero weight is a vertex of that simplex. -/
theorem mem_of_sum_smul_mem_convexHull {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E] {K : SimplicialComplex 𝕜 E}
    {s t : Finset E} (hs : s ∈ K.faces) (ht : t ∈ K.faces) {w : E → 𝕜} (hw₀ : ∀ v ∈ s, 0 ≤ w v)
    (hw₁ : ∑ v ∈ s, w v = 1) (h : ∑ v ∈ s, w v • v ∈ convexHull 𝕜 (t : Set E)) {v : E}
    (hv : v ∈ s) (hwv : w v ≠ 0) : v ∈ t := by
  by_contra hvt
  -- The point lies in the span of `s ∩ t`, so its barycentric coordinate at `v` vanishes.
  have hmem := convexHull_subset_affineSpan _
    (K.inter_subset_convexHull hs ht ⟨Finset.mem_convexHull'.2 ⟨w, hw₀, hw₁, rfl⟩, h⟩)
  have hw₁' : ∑ y : s, w y = 1 := by rw [Finset.sum_coe_sort s w, hw₁]
  rw [← Finset.sum_coe_sort s fun y => w y • y, ← Subtype.image_preimage_coe,
    ← Finset.univ.affineCombination_eq_linear_combination _ _ hw₁'] at hmem
  exact hwv ((K.indep hs).eq_zero_of_affineCombination_mem_affineSpan hw₁' hmem
    (Finset.mem_univ ⟨v, hv⟩) hvt)

/-- In a complex with finitely many faces, a segment from `x` to `y` in the underlying space starts
inside a single simplex: some simplex contains the points `x + ε • (y - x)` for all small `ε ≥ 0`,
and in particular `x`. -/
theorem exists_mem_faces_forall_add_smul_sub_mem_convexHull {𝕜 E : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {K : SimplicialComplex 𝕜 E} (hK : K.faces.Finite) {x y : E} (hxy : segment 𝕜 x y ⊆ K.space) :
    ∃ u ∈ K.faces, ∃ δ : 𝕜, 0 < δ ∧
      ∀ ε, 0 ≤ ε → ε ≤ δ → x + ε • (y - x) ∈ convexHull 𝕜 (u : Set E) := by
  by_contra! h
  -- Otherwise a short enough step along the segment leaves every simplex.
  have hstep (u : K.faces) : ∃ δ : 𝕜, 0 < δ ∧
      ∀ ε, 0 < ε → ε < δ → x + ε • (y - x) ∉ convexHull 𝕜 (u : Set E) := by
    by_cases hxu : x ∈ convexHull 𝕜 (u : Set E)
    · refine ⟨1, one_pos, fun δ hδ _ hδu ↦ ?_⟩
      obtain ⟨ε, hε, hεδ, hεu⟩ := h u u.property δ hδ
      exact hεu (((convex_convexHull 𝕜 _).starConvex hxu).add_smul_mem_of_le hδu hε hεδ)
    · exact u.val.finite_toSet.exists_pos_forall_add_smul_notMem_convexHull hxu _
  have := hK.to_subtype
  obtain ⟨δ, hδ, hδu⟩ := TauCeti.exists_pos_forall_of_forall_exists_pos hstep
  obtain ⟨ε, hε, hεδ⟩ := exists_between (lt_min hδ one_pos)
  rw [segment_eq_image'] at hxy
  obtain ⟨u, hu, hxu⟩ := mem_space_iff.1
    (hxy ⟨ε, ⟨hε.le, (hεδ.trans_le (min_le_right _ _)).le⟩, rfl⟩)
  exact hδu ε hε (hεδ.trans_le (min_le_left _ _)) ⟨u, hu⟩ hxu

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

/-- If the underlying space of a geometric complex spans a finite-dimensional space of directions,
then a face has at most one vertex more than the dimension of this space. By
`Geometry.SimplicialComplex.finiteDimensional_vectorSpan_space`, this applies to every complex with
finitely many vertices. -/
theorem card_le_finrank_vectorSpan_space_add_one {𝕜 E : Type*} [DivisionRing 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] {K : SimplicialComplex 𝕜 E}
    [FiniteDimensional 𝕜 (vectorSpan 𝕜 K.space)] {s : Finset E} (hs : s ∈ K.faces) :
    s.card ≤ Module.finrank 𝕜 (vectorSpan 𝕜 K.space) + 1 := by
  have h := (K.indep hs).card_le_finrank_succ
  rw [Fintype.card_coe, Subtype.range_coe_subtype, Finset.setOfPred_mem] at h
  exact h.trans
    (Nat.add_le_add_right (Submodule.finrank_mono (vectorSpan_mono 𝕜 (K.subset_space hs))) 1)

end Geometry.SimplicialComplex
