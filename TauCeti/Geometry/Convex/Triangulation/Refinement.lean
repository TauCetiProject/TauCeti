/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Triangulation
public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import TauCeti.Algebra.BigOperators.GroupWithZero.Action
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.Analysis.Convex.SimplicialComplex.Weights
import TauCeti.Geometry.Convex.AEquivalent
import TauCeti.Logic.Function.Extend

/-!
# The canonical refinement of a dilated triangulation

Let `K` be a geometric simplicial complex and let `w : Fin (n + 1) ↪ E` list points of `E`, among
them the vertices of `K`. For a scale `N > 0`, every simplex of the dilate `N • K` is cut into
simplices by the hyperplanes on which a sum of consecutive barycentric coordinates, in the order of
`w`, is an integer. These pieces fit together to a refinement of `N • K`, the canonical refinement.

It is obtained here in one step from the Kuhn triangulation of the scaled simplex
`{x | 0 ≤ x, ∑ i, x i = N}` in `Fin (n + 1) → 𝕜`. The points of this simplex whose support is
contained in a face of `K`, the barycentric weights `K.barycentricWeights w N`, are mapped
bijectively onto `N • |K|` by `x ↦ ∑ i, x i • w i`, and the canonical refinement is the image of
the Kuhn simplices consisting of such points. For `0 < N` the Kuhn triangulation restricts to the
Kuhn triangulation of every face of the simplex, so the refinement restricts on the dilate of a face
`s` of `K` to the canonical triangulation of `N • conv s` for the order of the points of `s` in `w`:
the restriction is the canonical refinement of the complex of the faces of `s`, whose simplices are
images of Kuhn simplices for the faces of `s`.

If `K` is a lattice triangulation of `P` and `0 < N`, then the canonical refinement is a lattice
triangulation of `N • P`, and the index of each of its simplices divides the index of any face of
`K` whose dilate contains it. In particular dilation preserves unimodular triangulations.

## Main definitions

* `Geometry.SimplicialComplex.canonicalRefinement K w N`: the canonical refinement of `K` at the
  scale `N` for the order `w`. It refines the dilate `N • K` if `0 < N` and `w` lists all the
  vertices of `K`.

## Main statements

* `Geometry.SimplicialComplex.mem_faces_canonicalRefinement_iff_exists_orderEmbedding`: for `0 < N`,
  the faces of the canonical refinement are the images of the Kuhn simplices for the ordered faces
  of `K`.
* `Geometry.SimplicialComplex.restrict_canonicalRefinement`: the faces of the canonical refinement
  in the dilate of a face `s` of `K` form the canonical refinement of the complex of the faces of
  `s`.
* `Geometry.SimplicialComplex.vertices_canonicalRefinement`: for `0 < N`, the vertices of the
  canonical refinement are the images of the grid points with support in a face of `K`.
* `Geometry.SimplicialComplex.space_canonicalRefinement`: for `0 < N`, the canonical refinement
  covers `N • |K|`, if `w` lists all the vertices of `K`.
* `Geometry.SimplicialComplex.exists_subset_smul_convexHull_of_mem_faces_canonicalRefinement`: each
  of its faces lies in the dilate of a face of `K`.
* `Submodule.IsLatticeTriangulation.canonicalRefinement`: for `0 < N`, the canonical refinement of a
  lattice triangulation of `P` is a lattice triangulation of `N • P`.
* `Submodule.latticeIndex_dvd_of_mem_faces_canonicalRefinement`: the index of a simplex of the
  refinement divides the index of each face of `K` with vertices in `L` whose dilate contains it.
* `Submodule.latticeIndex_eq_one_of_mem_faces_canonicalRefinement`: if the vertices of `K` lie in
  `L` and all faces of `K` have index `1`, then so do all faces of the canonical refinement.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Definition 4.9,
  Lemma 4.10, Theorem 4.8 and Theorem 4.11.
-/

public section

open Finset Geometry TauCeti TauCeti.TopologicalCombinatorics
open scoped Pointwise

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] {n : ℕ}

namespace Geometry.SimplicialComplex

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {K : SimplicialComplex 𝕜 E}
  {w : Fin (n + 1) ↪ E} {N : ℕ} {s t : Finset E} {x : Fin (n + 1) → 𝕜}

/-- **The canonical refinement** of a geometric simplicial complex `K` at the scale `N`, for the
order of points given by `w`: the image under `x ↦ ∑ i, x i • w i` of the simplices of the Kuhn
triangulation of `{x | 0 ≤ x, ∑ i, x i = N}` whose points have support in a face of `K`. If `0 < N`
and `w` lists all the vertices of `K`, it is a refinement of the whole dilate `N • K`. -/
noncomputable def canonicalRefinement (K : SimplicialComplex 𝕜 E) (w : Fin (n + 1) ↪ E) (N : ℕ) :
    SimplicialComplex 𝕜 E :=
  ((kuhnComplex 𝕜 n N).restrictConvexHull (K.barycentricWeights w N)).map (∑ i, · i • w i)
    ((K.injOn_sum_smul_barycentricWeights w.injective.injOn N).mono fun _ hx ↦
      (space_restrictConvexHull_subset hx).2)
    fun _ _ ↦ ⟨(Fintype.linearCombination 𝕜 w).toAffineMap, fun x _ ↦
      (Fintype.linearCombination_apply 𝕜 w x).symm⟩

/-- A point of the Kuhn triangulation with support in a face of `K` is a vector of barycentric
weights. -/
private lemma mem_barycentricWeights_of_mem_space (hs : s ∈ K.faces)
    (hx : x ∈ (kuhnComplex 𝕜 n N).space) (hxs : ∀ i, x i ≠ 0 → w i ∈ s) :
    x ∈ K.barycentricWeights w N :=
  mem_barycentricWeights.2
    ⟨(space_kuhnComplex_subset hx).1, (space_kuhnComplex_subset hx).2, s, hs, hxs⟩

/-- The points of a Kuhn simplex are all barycentric weights, that is, each has support in a face of
`K`, exactly when one face of `K` contains the supports of all vertices of the simplex. -/
private lemma convexHull_subset_iff {u : Finset (Fin (n + 1) → 𝕜)}
    (hu : u ∈ (kuhnComplex 𝕜 n N).faces) :
    convexHull 𝕜 (u : Set (Fin (n + 1) → 𝕜)) ⊆ K.barycentricWeights w N ↔
      ∃ s ∈ K.faces, ∀ x ∈ u, ∀ i, x i ≠ 0 → w i ∈ s := by
  constructor
  · intro h
    -- a face of `K` containing the support of the barycenter contains those of the vertices
    have hc : u.centerMass (fun _ ↦ (1 : 𝕜)) id ∈ convexHull 𝕜 (u : Set (Fin (n + 1) → 𝕜)) :=
      u.centerMass_id_mem_convexHull (fun _ _ ↦ zero_le_one)
        (sum_pos (fun _ _ ↦ one_pos) ((kuhnComplex 𝕜 n N).nonempty_of_mem_faces hu))
    obtain ⟨-, -, s, hs, hsup⟩ := mem_barycentricWeights.1 (h hc)
    have hus := convexHull_subset_space hu
    have hB := isExtreme_space_kuhnComplex_setOf_support_subset
      (𝕜 := 𝕜) (N := N) {i | w i ∈ s}
    exact ⟨s, hs, fun x hx ↦
      (hB.subset_of_centerMass_mem (fun _ _ ↦ one_pos) hus ⟨hus hc, hsup⟩ hx).2⟩
  · rintro ⟨s, hs, h⟩ x hx
    refine mem_barycentricWeights_of_mem_space hs (convexHull_subset_space hu hx) fun i hi ↦ ?_
    obtain ⟨a, -, -, rfl⟩ := Finset.mem_convexHull'.1 hx
    rw [Finset.sum_apply] at hi
    obtain ⟨y, hy, hyi⟩ := exists_ne_zero_of_sum_ne_zero hi
    exact h y hy i (right_ne_zero_of_mul hyi)

/-- The faces of the canonical refinement are the images of the Kuhn simplices for which some face
of `K` contains the supports of all vertices. -/
@[simp] theorem mem_faces_canonicalRefinement [DecidableEq E] :
    t ∈ (K.canonicalRefinement w N).faces ↔ ∃ u ∈ (kuhnComplex 𝕜 n N).faces,
      (∃ s ∈ K.faces, ∀ x ∈ u, ∀ i, x i ≠ 0 → w i ∈ s) ∧
        u.image (fun x ↦ ∑ i, x i • w i) = t := by
  rw [canonicalRefinement, mem_map_faces]
  simp only [mem_restrictConvexHull_faces, and_assoc]
  refine exists_congr fun u ↦ and_congr_right fun hu ↦ and_congr (convexHull_subset_iff hu) ?_
  rw [← coe_inj, coe_image]

/-- The canonical refinement of a complex at every scale has finitely many faces. -/
theorem finite_faces_canonicalRefinement (K : SimplicialComplex 𝕜 E) (w : Fin (n + 1) ↪ E)
    (N : ℕ) : (K.canonicalRefinement w N).faces.Finite :=
  finite_faces_map_iff.2 (finite_faces_kuhnComplex.subset restrictConvexHull_le)

/-- Every face of the canonical refinement lies in the dilate of a face of `K`. -/
theorem exists_subset_smul_convexHull_of_mem_faces_canonicalRefinement
    (ht : t ∈ (K.canonicalRefinement w N).faces) :
    ∃ s ∈ K.faces, (t : Set E) ⊆ (N : 𝕜) • convexHull 𝕜 (s : Set E) := by
  classical
  obtain ⟨u, hu, ⟨s, hs, hus⟩, rfl⟩ := mem_faces_canonicalRefinement.1 ht
  refine ⟨s, hs, ?_⟩
  rw [coe_image]
  rintro _ ⟨x, hx, rfl⟩
  exact (sum_smul_mem_smul_convexHull_iff (mem_barycentricWeights_of_mem_space hs
    ((kuhnComplex 𝕜 n N).subset_space hu hx) (hus x hx)) hs).2 (hus x hx)

/-- **The canonical refinement restricts to the canonical refinements of the faces**: its faces with
vertices in the dilate of a face `s` of `K` form the canonical refinement of the complex of the
faces of `s`. If `0 < N` and `w` lists all the points of `s`, it is a triangulation of the whole
dilate `N • conv s`, by `space_canonicalRefinement`. -/
theorem restrict_canonicalRefinement (hs : s ∈ K.faces) :
    (K.canonicalRefinement w N).restrict ((N : 𝕜) • convexHull 𝕜 (s : Set E)) =
      (K.restrict (s : Set E)).canonicalRefinement w N := by
  classical
  ext t
  rw [mem_restrict_faces]
  constructor
  · rintro ⟨ht, hts⟩
    obtain ⟨u, hu, ⟨r, hr, hur⟩, rfl⟩ := mem_faces_canonicalRefinement.1 ht
    refine mem_faces_canonicalRefinement.2
      ⟨u, hu, ⟨s, mem_restrict_faces.2 ⟨hs, subset_rfl⟩, fun x hx ↦ ?_⟩, rfl⟩
    exact (sum_smul_mem_smul_convexHull_iff (mem_barycentricWeights_of_mem_space hr
      ((kuhnComplex 𝕜 n N).subset_space hu hx) (hur x hx)) hs).1
      (hts (mem_coe.2 (mem_image_of_mem _ hx)))
  · intro ht
    obtain ⟨r, hr, htr⟩ := exists_subset_smul_convexHull_of_mem_faces_canonicalRefinement ht
    obtain ⟨u, hu, ⟨r', hr', hur'⟩, rfl⟩ := mem_faces_canonicalRefinement.1 ht
    exact ⟨mem_faces_canonicalRefinement.2 ⟨u, hu, ⟨r', restrict_le hr', hur'⟩, rfl⟩,
      htr.trans (Set.smul_set_mono (convexHull_mono (mem_restrict_faces.1 hr).2))⟩

/-- **The vertices of the canonical refinement**: at a positive scale they are the combinations of
the points `w i` whose coefficients are a grid point with support in a face of `K`. -/
@[simp] theorem vertices_canonicalRefinement (hN : 0 < N) :
    (K.canonicalRefinement w N).vertices = (fun y : Fin (n + 1) → ℤ ↦ ∑ i, (y i : 𝕜) • w i) ''
      {y | y ∈ simplexGrid n N ∧ ∃ s ∈ K.faces, ∀ i, y i ≠ 0 → w i ∈ s} := by
  rw [canonicalRefinement, vertices_map, vertices_restrictConvexHull]
  ext p
  constructor
  · rintro ⟨x, ⟨hy, hx⟩, rfl⟩
    obtain ⟨-, -, s, hs, hys⟩ := mem_barycentricWeights.1 hx
    rw [vertices_kuhnComplex hN] at hy
    obtain ⟨y, hy, rfl⟩ := hy
    exact ⟨y, ⟨hy, s, hs, fun i hi ↦ hys i (Int.cast_ne_zero.2 hi)⟩, rfl⟩
  · rintro ⟨y, ⟨hy, s, hs, hys⟩, rfl⟩
    have hy' : (Int.cast ∘ y : Fin (n + 1) → 𝕜) ∈ (kuhnComplex 𝕜 n N).vertices := by
      rw [vertices_kuhnComplex hN]
      exact ⟨y, hy, rfl⟩
    exact ⟨_, ⟨hy', mem_barycentricWeights_of_mem_space hs (vertices_subset_space hy') fun i hi ↦
      hys i (Int.cast_ne_zero.1 hi)⟩, rfl⟩

/-- A vertex of a Kuhn simplex with support in a set `s` of points of `L` gives a point of `L`. -/
private lemma sum_smul_mem_of_mem_kuhnComplex_faces {L : Submodule ℤ E}
    {u : Finset (Fin (n + 1) → 𝕜)} (hu : u ∈ (kuhnComplex 𝕜 n N).faces) (hx : x ∈ u)
    (hsL : (s : Set E) ⊆ L) (hxs : ∀ i, x i ≠ 0 → w i ∈ s) : ∑ i, x i • w i ∈ L := by
  obtain ⟨-, c, -, huc⟩ := mem_kuhnComplex_faces.1 hu
  obtain ⟨y, -, rfl⟩ := mem_kuhnSimplex.1 (huc hx)
  refine L.sum_mem fun i _ ↦ ?_
  by_cases hi : y i = 0
  · simp [hi]
  · rw [Function.comp_apply, Int.cast_smul_eq_zsmul]
    exact L.smul_mem _ (hsL (hxs i (by simpa using hi)))

/-- The vertices of the canonical refinement of a complex with vertices in `L` lie in `L`. -/
theorem vertices_canonicalRefinement_subset {L : Submodule ℤ E} (hL : K.vertices ⊆ L) :
    (K.canonicalRefinement w N).vertices ⊆ L := by
  classical
  intro p hp
  obtain ⟨u, hu, ⟨s, hs, hus⟩, hup⟩ := mem_faces_canonicalRefinement.1 (mem_vertices.1 hp)
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (hup ▸ mem_singleton_self p)
  exact sum_smul_mem_of_mem_kuhnComplex_faces hu hx
    (fun v hv ↦ hL (mem_vertices_of_mem_faces hs hv)) (hus x hx)

/-- At a positive scale, the Kuhn simplices consisting of barycentric weights cover all barycentric
weights, since the weights supported on one face of `K` form an extreme subset of the scaled
simplex. -/
private lemma space_restrictConvexHull_barycentricWeights (hN : 0 < N) :
    ((kuhnComplex 𝕜 n N).restrictConvexHull (K.barycentricWeights w N)).space =
      K.barycentricWeights w N := by
  refine Set.Subset.antisymm (fun x hx ↦ (space_restrictConvexHull_subset hx).2) ?_
  intro x hx
  obtain ⟨hx0, hxN, s, hs, hxs⟩ := mem_barycentricWeights.1 hx
  have hx : x ∈ (kuhnComplex 𝕜 n N).space := by
    rw [space_kuhnComplex hN]
    exact ⟨hx0, hxN⟩
  obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 hx
  obtain ⟨t, -, ht, hxt⟩ := exists_subset_mem_restrict_faces
    (isExtreme_space_kuhnComplex_setOf_support_subset {i | w i ∈ s}) hu hxu ⟨hx, hxs⟩
  obtain ⟨ht, htB⟩ := mem_restrict_faces.1 ht
  exact mem_space_iff.2 ⟨t, mem_restrictConvexHull_faces.2
    ⟨ht, (convexHull_subset_iff ht).2 ⟨s, hs, fun y hy ↦ (htB hy).2⟩⟩, hxt⟩

/-- For `0 < N`, the canonical refinement covers the dilate `N • |K|`, when `w` lists all the
vertices of `K`. -/
@[simp] theorem space_canonicalRefinement (hN : 0 < N) (hw : K.vertices ⊆ Set.range w) :
    (K.canonicalRefinement w N).space = (N : 𝕜) • K.space := by
  rw [canonicalRefinement, space_map, space_restrictConvexHull_barycentricWeights hN,
    K.image_sum_smul_barycentricWeights hw N.cast_nonneg]

/-- **The canonical refinement is the union of the canonical triangulations of the dilated faces**:
at a positive scale, its faces are the images of the Kuhn simplices in the coordinates of a single
face `s` of `K`, whose points are listed in the order of `w`. -/
theorem mem_faces_canonicalRefinement_iff_exists_orderEmbedding [DecidableEq E] (hN : 0 < N) :
    t ∈ (K.canonicalRefinement w N).faces ↔ ∃ s ∈ K.faces, ∃ (k : ℕ)
      (e : Fin (k + 1) ↪o Fin (n + 1)), Set.range (w ∘ e) = s ∧
        ∃ u ∈ (kuhnComplex 𝕜 k N).faces, u.image (fun x ↦ ∑ i, x i • w (e i)) = t := by
  rw [mem_faces_canonicalRefinement]
  constructor
  · rintro ⟨u, hu, ⟨s, hs, hus⟩, rfl⟩
    -- shrink `s` to the points listed by `w`, and list their indices in increasing order
    let I : Finset (Fin (n + 1)) := {i | w i ∈ s}
    have hI : I.Nonempty := by
      obtain ⟨x, hx⟩ := (kuhnComplex 𝕜 n N).nonempty_of_mem_faces hu
      have hxN := (space_kuhnComplex_subset ((kuhnComplex 𝕜 n N).subset_space hu hx)).2
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (hxN ▸ Nat.cast_ne_zero.2 hN.ne')
      exact ⟨i, by simpa [I] using hus x hx i hi⟩
    have hIs : I.image w ∈ K.faces := K.down_closed hs (by simp [I, image_subset_iff]) (hI.image w)
    obtain ⟨k, hk⟩ : ∃ k, #I = k + 1 := Nat.exists_eq_succ_of_ne_zero hI.card_ne_zero
    let e := I.orderEmbOfFin hk
    -- the points of `u` are extended by zero from the coordinates in `I`
    have hue {x} (hx : x ∈ u) : Function.extend e (x ∘ e) 0 = x :=
      Function.extend_comp_eq_of_forall_notMem_range fun i hi ↦
        not_imp_comm.1 (hus x hx i) fun h ↦ hi (by simpa [e, I] using h)
    have huu : (u.image (· ∘ e)).image (Function.extend e · 0) = u := by
      rw [image_image]
      exact (image_congr fun x hx ↦ hue hx).trans image_id
    refine ⟨_, hIs, k, e, by rw [Set.range_comp, range_orderEmbOfFin, coe_image], u.image (· ∘ e),
      (image_extend_mem_kuhnComplex_faces_iff hN e).1 (huu.symm ▸ hu), ?_⟩
    rw [image_image]
    exact image_congr fun x hx ↦
      (e.injective.sum_extend_zero_smul (x ∘ e) w).symm.trans (by rw [hue hx])
  · rintro ⟨s, hs, k, e, hes, u, hu, rfl⟩
    refine ⟨_, (image_extend_mem_kuhnComplex_faces_iff hN e).2 hu, ⟨s, hs, ?_⟩, ?_⟩
    · simp only [forall_mem_image]
      exact fun x _ ↦ Function.extend_mem e (S := fun i ↦ {a | a ≠ 0 → w i ∈ s})
        (fun a _ ↦ mem_coe.1 (hes ▸ Set.mem_range_self a)) fun _ h ↦ absurd rfl h
    · rw [image_image]
      exact image_congr fun x _ ↦ e.injective.sum_extend_zero_smul x w

end Geometry.SimplicialComplex

namespace Submodule

variable {L : Submodule ℤ E}

/-- **The canonical refinement of a lattice triangulation.** If `K` is a lattice triangulation of
`P` with vertices listed by `w`, then its canonical refinement at the scale `N > 0` is a lattice
triangulation of the dilate `N • P`. -/
theorem IsLatticeTriangulation.canonicalRefinement [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {K : SimplicialComplex 𝕜 E} {P : Set E} (hK : L.IsLatticeTriangulation K P)
    {w : Fin (n + 1) ↪ E} (hw : K.vertices ⊆ Set.range w) {N : ℕ} (hN : 0 < N) :
    L.IsLatticeTriangulation (K.canonicalRefinement w N) ((N : 𝕜) • P) where
  finite_faces := K.finite_faces_canonicalRefinement w N
  vertices_subset := SimplicialComplex.vertices_canonicalRefinement_subset hK.vertices_subset
  space_eq := by rw [SimplicialComplex.space_canonicalRefinement hN hw, hK.space_eq]

section Index

open SimplicialComplex

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {L : Submodule ℤ E} {n : ℕ}
  {K : SimplicialComplex ℝ E} {w : Fin (n + 1) ↪ E} {N : ℕ} {s t : Finset E}

/-- **Index divisibility under canonical refinement**: the index of a simplex of the canonical
refinement divides the index of every face `s` of the complex with vertices in `L` whose dilate
contains the simplex. -/
theorem latticeIndex_dvd_of_mem_faces_canonicalRefinement (hs : s ∈ K.faces)
    (hsL : (s : Set E) ⊆ L) (ht : t ∈ (K.canonicalRefinement w N).faces)
    (hts : (t : Set E) ⊆ (N : ℝ) • convexHull ℝ (s : Set E)) :
    L.latticeIndex t ∣ L.latticeIndex s := by
  classical
  obtain rfl | hN := N.eq_zero_or_pos
  · rw [Nat.cast_zero] at hts
    rw [L.latticeIndex_eq_one_of_subsingleton t
      (Set.subsingleton_singleton.anti (hts.trans (Set.zero_smul_set_subset _)))]
    exact one_dvd _
  -- the simplex is a face of the canonical refinement of the complex of the faces of `s`
  have ht' : t ∈ ((K.restrict (s : Set E)).canonicalRefinement w N).faces :=
    restrict_canonicalRefinement (w := w) (N := N) hs ▸ mem_restrict_faces.2 ⟨ht, hts⟩
  -- so it is a face of a canonical cell of the dilate of a face `r ⊆ s`
  obtain ⟨r, hr, k, e, her, u, hu, rfl⟩ :=
    (mem_faces_canonicalRefinement_iff_exists_orderEmbedding hN).1 ht'
  obtain ⟨hrK, hrs⟩ := mem_restrict_faces.1 hr
  obtain ⟨-, c, -, huc⟩ := mem_kuhnComplex_faces.1 hu
  have hrw : univ.image (w ∘ e) = r := by rw [← coe_inj, coe_image, coe_univ, Set.image_univ, her]
  -- the cell is A-equivalent to `r`, so it is a simplex of the same index
  have h := aEquivalent_kuhnVertex (w ∘ e) c.1 c.2
  have hrL : Set.range (w ∘ e) ⊆ L := her ▸ hrs.trans hsL
  have hind : AffineIndependent ℝ (w ∘ e) :=
    .of_set_of_injective (her ▸ K.indep hrK) (w.injective.comp e.injective)
  have hspan : vectorSpan ℤ (Set.range (w ∘ e)) ≤ L := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact L.sub_mem (hrL hp) (hrL hq)
  refine .trans ?_ (L.latticeIndex_dvd_of_subset s hsL (K.indep hs) (coe_subset.1 hrs))
  rw [← hrw, h.latticeIndex_eq hspan]
  refine L.latticeIndex_dvd_of_subset _ ?_ ?_ ?_
  · rw [coe_image, coe_univ, Set.image_univ, Set.range_subset_iff]
    exact fun τ ↦ L.sum_mem fun i _ ↦ L.smul_mem _ (hrL (Set.mem_range_self i))
  · have := (h.affineIndependent_iff.1 hind).range
    rwa [← Set.image_univ, ← coe_univ, ← coe_image] at this
  · rw [image_subset_iff]
    intro x hx
    obtain ⟨τ, rfl⟩ := (coe_kuhnSimplex c).subset (huc hx)
    exact mem_image.2 ⟨τ.rev, mem_univ _, by simp [Int.cast_smul_eq_zsmul]⟩

/-- **Dilation preserves unimodular triangulations**: if every face of a complex with vertices in
`L` has index `1`, then so does every simplex of its canonical refinement. -/
theorem latticeIndex_eq_one_of_mem_faces_canonicalRefinement (hL : K.vertices ⊆ L)
    (hK : ∀ s ∈ K.faces, L.latticeIndex s = 1) (ht : t ∈ (K.canonicalRefinement w N).faces) :
    L.latticeIndex t = 1 := by
  obtain ⟨s, hs, hts⟩ := exists_subset_smul_convexHull_of_mem_faces_canonicalRefinement ht
  exact Nat.dvd_one.1 (hK s hs ▸ latticeIndex_dvd_of_mem_faces_canonicalRefinement hs
    (fun _ hv ↦ hL (mem_vertices_of_mem_faces hs hv)) ht hts)

end Index

end Submodule
