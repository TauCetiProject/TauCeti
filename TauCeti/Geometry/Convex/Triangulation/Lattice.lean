/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.SimplicialComplex.Regular
public import TauCeti.Analysis.Convex.SimplicialComplex.Subdivision
public import TauCeti.Geometry.Convex.Polytope.Lattice
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.HeightRefinement

/-!
# Full regular triangulations of lattice polytopes

Let `L : Submodule ℤ E` be a lattice in a vector space `E` over an Archimedean linearly ordered
field `𝕜`, such as `ℚ` or `ℝ`. A lattice triangulation of a set `P` is a finite geometric
simplicial complex with vertices in `L` and underlying space `P`.

A lattice polytope has a regular lattice triangulation that is full: its vertices are all the
lattice points of the polytope. Full triangulations are the starting point for triangulations into
simplices of small index, since a face of a full triangulation contains no lattice points but its
vertices (`Geometry.SimplicialComplex.convexHull_inter_eq_of_inter_subset_vertices` with `A = L`).

## Main definitions

* `Submodule.IsLatticeTriangulation L K P`: the complex `K` is a lattice triangulation of `P`.

## Main statements

* `Submodule.IsLatticeTriangulation.coe_subset`, `Submodule.IsLatticeTriangulation.vectorSpan_le`:
  the vertices of a simplex, and their differences, lie in the lattice.
* `Submodule.IsLatticeTriangulation.card_le_finrank_vectorSpan_add_one`: a simplex has at most
  `dim P + 1` vertices.
* `Submodule.IsLatticeTriangulation.map`: the image of a lattice triangulation under an injective,
  simplexwise affine map that sends `L` into a lattice `M` is a lattice triangulation for `M`.
* `Submodule.IsLatticeTriangulation.of_isSubdivision`: a finite subdivision of a lattice
  triangulation with vertices in `L` is a lattice triangulation. Any heights on a finite set of
  lattice points containing the original vertices have a generic refinement that gives one
  (`Geometry.SimplicialComplex.exists_isSubdivision_forall_isLowerFace`).
* `Submodule.IsLatticeTriangulation.exists_isLatticeTriangulation_smul_forall_isLowerFace`: this
  construction for the dilate of a lattice triangulation by a natural number.
* `Submodule.IsLatticePolytope.exists_isRegular_vertices_eq`: for `[L.IsLattice 𝕜]`, every
  lattice polytope has a regular lattice triangulation whose vertices are exactly its lattice
  points.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Lemma 2.1.
-/

public section

open Geometry
open scoped Pointwise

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

/-- The vertices of a simplex of a lattice triangulation are lattice points. -/
theorem IsLatticeTriangulation.coe_subset [Ring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E]
    {K : SimplicialComplex 𝕜 E} (hK : L.IsLatticeTriangulation K P) {s : Finset E}
    (hs : s ∈ K.faces) : (s : Set E) ⊆ L := fun _ hx ↦
  hK.vertices_subset (SimplicialComplex.mem_vertices_of_mem_faces hs hx)

/-- The differences of the vertices of a simplex of a lattice triangulation generate a subgroup of
the lattice. -/
theorem IsLatticeTriangulation.vectorSpan_le [Ring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E]
    {K : SimplicialComplex 𝕜 E} (hK : L.IsLatticeTriangulation K P) {s : Finset E}
    (hs : s ∈ K.faces) : vectorSpan ℤ (s : Set E) ≤ L := by
  rw [vectorSpan_def, span_le]
  rintro _ ⟨x, hx, y, hy, rfl⟩
  exact L.sub_mem (hK.coe_subset hs hx) (hK.coe_subset hs hy)

/-- A simplex of a lattice triangulation of `P` has at most one vertex more than the dimension
of `P`. -/
theorem IsLatticeTriangulation.card_le_finrank_vectorSpan_add_one [DivisionRing 𝕜] [PartialOrder 𝕜]
    [Module 𝕜 E] {K : SimplicialComplex 𝕜 E} (hK : L.IsLatticeTriangulation K P) {s : Finset E}
    (hs : s ∈ K.faces) : s.card ≤ Module.finrank 𝕜 (vectorSpan 𝕜 P) + 1 := by
  have := SimplicialComplex.finiteDimensional_vectorSpan_space
    (SimplicialComplex.finite_vertices hK.finite_faces)
  rw [← hK.space_eq]
  exact SimplicialComplex.card_le_finrank_vectorSpan_space_add_one hs

/-- Let `f` send `L` into `M`, and be injective on the underlying space of `K` and affine on each
face, such as an injective affine map. If `K` is a lattice triangulation of `P` for `L`, then its
image under `f` is a lattice triangulation of `f '' P` for `M`. -/
theorem IsLatticeTriangulation.map {F : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] {M : Submodule ℤ F} {K : SimplicialComplex 𝕜 E}
    (hK : L.IsLatticeTriangulation K P) {f : E → F} (hfL : Set.MapsTo f L M)
    {hf : Set.InjOn f K.space}
    {haff : ∀ s ∈ K.faces, ∃ g : E →ᵃ[𝕜] F, Set.EqOn f g (convexHull 𝕜 (s : Set E))} :
    M.IsLatticeTriangulation (K.map f hf haff) (f '' P) where
  finite_faces := SimplicialComplex.finite_faces_map_iff.2 hK.finite_faces
  vertices_subset := by
    rw [SimplicialComplex.vertices_map]
    exact (hfL.mono_left hK.vertices_subset).image_subset
  space_eq := by rw [SimplicialComplex.space_map, hK.space_eq]

/-- A finite subdivision of a lattice triangulation of `P` with vertices in `L` is a lattice
triangulation of `P`. -/
theorem IsLatticeTriangulation.of_isSubdivision [Ring 𝕜] [PartialOrder 𝕜] [Module 𝕜 E]
    {K K' : SimplicialComplex 𝕜 E} (hK : L.IsLatticeTriangulation K P) (h : K'.IsSubdivision K)
    (hfin : K'.faces.Finite) (hvert : K'.vertices ⊆ L) : L.IsLatticeTriangulation K' P :=
  ⟨hfin, hvert, h.space_eq.trans hK.space_eq⟩

/-- **Refining a dilate by heights.** Let `K` be a lattice triangulation of `P` and `c` a natural
number. Let `A` be a finite set of lattice points that contains the dilated vertices of `K`, and let
`ω₀` be any heights. For some heights `ω`, there is a lattice triangulation `K'` of `c • P` with
vertices in `A` whose faces lie in the dilates of faces of `K`, such that, for every face `s` of
`K`:

* a face of `K'` in the dilate of `s` is a lower face for `ω` of the points of `A` in this dilate,
  and lies in a lower face for `ω₀` of these points;
* every nonempty affinely independent lower face for `ω₀` of the points of `A` in the dilate of `s`
  is a face of `K'`. -/
theorem IsLatticeTriangulation.exists_isLatticeTriangulation_smul_forall_isLowerFace [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [Module 𝕜 E] {K : SimplicialComplex 𝕜 E}
    (hK : L.IsLatticeTriangulation K P) {c : ℕ} {A : Set E} (hA : A.Finite)
    (hAL : A ⊆ L) (hKA : (c : 𝕜) • K.vertices ⊆ A) (ω₀ : E → 𝕜) :
    ∃ (K' : SimplicialComplex 𝕜 E) (ω : E → 𝕜), L.IsLatticeTriangulation K' ((c : 𝕜) • P) ∧
      (∀ t ∈ K'.faces, ∃ s ∈ K.faces, (t : Set E) ⊆ (c : 𝕜) • convexHull 𝕜 (s : Set E)) ∧
      K'.vertices ⊆ A ∧ ∀ s ∈ K.faces,
        (∀ t ∈ K'.faces, (t : Set E) ⊆ (c : 𝕜) • convexHull 𝕜 (s : Set E) →
          (A ∩ (c : 𝕜) • convexHull 𝕜 (s : Set E)).IsLowerFace ω t ∧
            ∃ r, t ⊆ r ∧ (A ∩ (c : 𝕜) • convexHull 𝕜 (s : Set E)).IsLowerFace ω₀ r) ∧
        ∀ t : Finset E, t.Nonempty → AffineIndependent 𝕜 ((↑) : t → E) →
          (A ∩ (c : 𝕜) • convexHull 𝕜 (s : Set E)).IsLowerFace ω₀ t → t ∈ K'.faces := by
  classical
  obtain rfl | hc := c.eq_zero_or_pos
  · obtain hK₀ | ⟨s, hs⟩ := K.faces.eq_empty_or_nonempty
    · have hP : P = ∅ := by simp [← hK.space_eq, SimplicialComplex.space, hK₀]
      have hV : K.vertices = ∅ := Set.eq_empty_of_forall_notMem fun v hv ↦ by
        simpa [hK₀] using SimplicialComplex.mem_vertices.1 hv
      exact ⟨K, ω₀, by simpa [hP] using hK, by simp [hK₀], by simp [hV], by simp [hK₀]⟩
    -- The dilates of `P` and of the faces of `K` are the point `0`, a triangulation of itself.
    have hzero {Q : Set E} (hQ : Q.Nonempty) : ((0 : ℕ) : 𝕜) • Q = {0} := by
      rw [Nat.cast_zero, Set.zero_smul_set hQ, Set.singleton_zero]
    have hhull {s : Finset E} (hs : s ∈ K.faces) :=
      hzero ((K.nonempty_of_mem_faces hs).to_set.convexHull (𝕜 := 𝕜))
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
    have hA₀ : (0 : E) ∈ A := by
      simpa using hKA (Set.smul_mem_smul_set (SimplicialComplex.mem_vertices_of_mem_faces hs hv))
    have hP : P.Nonempty := hK.space_eq ▸
      ⟨v, K.convexHull_subset_space hs (subset_convexHull 𝕜 _ hv)⟩
    obtain ⟨K', hfin, hvert, hspace, -⟩ :=
      (Set.finite_singleton (0 : E)).exists_isRegular_vertices_eq 𝕜
    have hface {t : Finset E} (ht : t ∈ K'.faces) : t = {0} :=
      (K'.nonempty_of_mem_faces ht).subset_singleton_iff.1 fun x hx ↦ by
        simpa [hvert] using SimplicialComplex.mem_vertices_of_mem_faces ht hx
    have hlow (ω : E → 𝕜) : ({0} : Set E).IsLowerFace ω {0} := Set.isLowerFace_iff.2
      ⟨by simp, AffineMap.const 𝕜 E (ω 0), by simp, by simp⟩
    refine ⟨K', ω₀, ⟨hfin, by simp [hvert], by rw [hspace, convexHull_singleton, hzero hP]⟩,
      fun t ht ↦ ⟨s, hs, by rw [hface ht, hhull hs, Finset.coe_singleton]⟩,
      by simpa [hvert] using hA₀, fun s hs ↦ ?_⟩
    rw [hhull hs, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hA₀)]
    refine ⟨fun t ht _ ↦ hface ht ▸ ⟨hlow _, _, subset_rfl, hlow _⟩, fun t ht _ h ↦ ?_⟩
    rw [ht.subset_singleton_iff.1 fun x hx ↦ by simpa using h.subset hx]
    exact SimplicialComplex.mem_vertices.1 (hvert.superset rfl)
  have hc' : (c : 𝕜) ≠ 0 := by exact_mod_cast hc.ne'
  -- The dilate of `K`.
  let D := K.map (fun x ↦ (c : 𝕜) • x) (smul_right_injective E hc').injOn
    fun _ _ ↦ ⟨((c : 𝕜) • LinearMap.id).toAffineMap, fun _ _ ↦ rfl⟩
  have hD : L.IsLatticeTriangulation D ((c : 𝕜) • P) := by
    rw [← Set.image_smul]
    exact hK.map fun x hx ↦ (Nat.cast_smul_eq_nsmul 𝕜 c x).symm ▸ L.nsmul_mem hx c
  have hhull (s : Finset E) : convexHull 𝕜 ((s.image fun x ↦ (c : 𝕜) • x : Finset E) : Set E) =
      (c : 𝕜) • convexHull 𝕜 (s : Set E) := by
    rw [Finset.coe_image, Set.image_smul, convexHull_smul]
  obtain ⟨K', ω, -, hsub, hfin, hvert, h⟩ := D.exists_isSubdivision_forall_isLowerFace hA
    (by rwa [SimplicialComplex.vertices_map, Set.image_smul]) ω₀
  refine ⟨K', ω, hD.of_isSubdivision hsub hfin (hvert.trans hAL), fun t ht ↦ ?_, hvert,
    fun s hs ↦ ?_⟩
  · obtain ⟨_, hr, htr⟩ := hsub.exists_convexHull_subset ht
    rw [SimplicialComplex.faces_map] at hr
    obtain ⟨s, hs, rfl⟩ := hr
    exact ⟨s, hs, (subset_convexHull 𝕜 _).trans (by simpa only [hhull] using htr)⟩
  · simpa only [hhull] using h _ (SimplicialComplex.image_mem_map_faces hs)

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
