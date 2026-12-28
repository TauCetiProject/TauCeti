/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.TopologicalCombinatorics.Triangulation
public import TauCeti.Geometry.Convex.LatticeIndex
public import TauCeti.Geometry.Convex.Triangulation.Lattice
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Preimage
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.GroupTheory.Index.Basic
import TauCeti.LinearAlgebra.AffineSpace.Combination

/-!
# The canonical refinement of a dilated triangulation

Let `K` be a geometric simplicial complex and let `w : Fin (n + 1) ↪ E` list points of `E`, among
them the vertices of `K`. For a scale `N`, every simplex of the dilate `N • K` is cut into simplices
by the hyperplanes on which a sum of consecutive barycentric coordinates, in the order of `w`, is an
integer. These pieces fit together to a refinement of `N • K`, the canonical refinement.

It is obtained here in one step from the Kuhn triangulation of the scaled simplex
`{x | 0 ≤ x, ∑ i, x i = N}` in `Fin (n + 1) → 𝕜`. The points of this simplex whose support is
contained in a face of `K` are mapped bijectively onto `N • |K|` by `x ↦ ∑ i, x i • w i`, and the
canonical refinement is the image of the Kuhn simplices consisting of such points. Since the Kuhn
triangulation restricts to the Kuhn triangulation of every face of the simplex, the refinement
restricts on the dilate of a face `s` of `K` to the canonical triangulation of `N • conv s` for the
order of the points of `s` in `w`.

If `K` is a lattice triangulation of `P`, then the canonical refinement is a lattice triangulation
of `N • P`, and the index of each of its simplices divides the index of any face of `K` whose dilate
contains it. In particular dilation preserves unimodular triangulations.

## Main definitions

* `Geometry.SimplicialComplex.canonicalRefinement K w N`: the canonical refinement of the dilate
  `N • K` for the order `w`.

## Main statements

* `Geometry.SimplicialComplex.mem_faces_canonicalRefinement_iff_exists_orderEmbedding`: the faces of
  the canonical refinement are the images of the Kuhn simplices for the ordered faces of `K`.
* `Geometry.SimplicialComplex.space_canonicalRefinement`: for `0 < N`, the canonical refinement
  covers `N • |K|`.
* `Geometry.SimplicialComplex.exists_subset_smul_convexHull_of_mem_faces_canonicalRefinement`: each
  of its faces lies in the dilate of a face of `K`.
* `Submodule.IsLatticeTriangulation.canonicalRefinement`: the canonical refinement of a lattice
  triangulation of `P` is a lattice triangulation of `N • P`.
* `Submodule.latticeIndex_dvd_of_mem_faces_canonicalRefinement`: the index of a simplex of the
  refinement divides the index of each face of `K` whose dilate contains it.
* `Submodule.latticeIndex_eq_one_of_mem_faces_canonicalRefinement`: if all faces of `K` have index
  `1`, then so do all faces of the canonical refinement.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, Definition 4.9,
  Lemma 4.10, Theorem 4.8 and Theorem 4.11.
-/

public section

open Finset Geometry TauCeti TauCeti.TopologicalCombinatorics
open scoped Pointwise

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [Module 𝕜 E] {n : ℕ}

omit [AddCommGroup E] [Module 𝕜 E] in
/-- For coefficients supported on `s`, a sum over the indices is a sum over the points of `s`. -/
private lemma sum_extend_eq {ι M : Type*} [Fintype ι] [AddCommMonoid M] {s : Finset E} (w : ι ↪ E)
    {x : ι → 𝕜} (hx : ∀ i, x i ≠ 0 → w i ∈ s) (F : 𝕜 → E → M) (hF : ∀ v, F 0 v = 0) :
    ∑ v ∈ s, F (Function.extend w x 0 v) v = ∑ i, F (x i) (w i) := by
  rw [← sum_preimage w s w.injective.injOn _ fun v _ hv ↦ by
    rw [Function.extend_apply' _ _ _ hv, Pi.zero_apply, hF]]
  simp only [w.injective.extend_apply]
  refine sum_subset (subset_univ _) fun i _ hi ↦ ?_
  rw [by_contra fun h ↦ hi (mem_preimage.2 (hx i h)), hF]

/-- Barycentric coordinates with respect to an affinely independent finite set `s` are unique: if a
combination of the points `w i` with coefficients supported on `s` agrees with a combination of the
points of `s` with the same sum of coefficients, then the coefficients agree. -/
private lemma eq_of_sum_smul_eq {ι : Type*} [Fintype ι] {s : Finset E}
    (hs : AffineIndependent 𝕜 ((↑) : s → E)) (w : ι ↪ E) {x : ι → 𝕜} {a : E → 𝕜}
    (hx : ∀ i, x i ≠ 0 → w i ∈ s) (hsum : ∑ i, x i = ∑ v ∈ s, a v)
    (h : ∑ i, x i • w i = ∑ v ∈ s, a v • v) {i : ι} (hi : w i ∈ s) : x i = a (w i) := by
  rw [← hs.eq_of_sum_eq_sum_subtype (w₁ := Function.extend w x 0) (w₂ := a) ?_ ?_ _ hi,
    w.injective.extend_apply]
  · rw [← hsum, sum_extend_eq w hx (fun a _ ↦ a) fun _ ↦ rfl]
  · rw [← h, sum_extend_eq w hx (fun a v ↦ a • v) fun _ ↦ zero_smul 𝕜 _]

/-- A combination of points `w i` with weights on a finite set `s` has a coordinate vector supported
on `s`. -/
private lemma exists_sum_smul_eq {ι : Type*} [Fintype ι] {s : Finset E} (w : ι ↪ E)
    (hw : (s : Set E) ⊆ Set.range w) (a : E → 𝕜) :
    ∃ x : ι → 𝕜, (∀ i, x i ≠ 0 → w i ∈ s) ∧ (∀ i, w i ∈ s → x i = a (w i)) ∧
      ∑ i, x i = ∑ v ∈ s, a v ∧ ∑ i, x i • w i = ∑ v ∈ s, a v • v := by
  classical
  have hs {i : ι} : i ∈ s.preimage w w.injective.injOn ↔ w i ∈ s := mem_preimage
  refine ⟨fun i ↦ if i ∈ s.preimage w w.injective.injOn then a (w i) else 0,
    fun i hi ↦ by_contra fun h ↦ hi (ite_eq_right (mt hs.1 h)),
    fun i hi ↦ ite_eq_left (hs.2 hi), ?_, ?_⟩
  · rw [sum_ite_mem, univ_inter, sum_preimage w s _ a fun v hv h ↦ absurd (hw hv) h]
  · simp only [ite_smul, zero_smul]
    rw [sum_ite_mem, univ_inter,
      sum_preimage w s _ (fun v ↦ a v • v) fun v hv h ↦ absurd (hw hv) h]

namespace Geometry.SimplicialComplex

variable [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {K : SimplicialComplex 𝕜 E}
  {w : Fin (n + 1) ↪ E} {N : ℕ} {s t : Finset E} {x : Fin (n + 1) → 𝕜}

/-- A combination with nonnegative coefficients of sum `N` supported on a nonempty set `s` lies in
the dilate `N • conv s`. -/
private lemma sum_smul_mem_smul_convexHull (hs : s.Nonempty) (hx0 : ∀ i, 0 ≤ x i)
    (hxN : ∑ i, x i = N) (hxs : ∀ i, x i ≠ 0 → w i ∈ s) :
    ∑ i, x i • w i ∈ (N : 𝕜) • convexHull 𝕜 (s : Set E) := by
  obtain rfl | hN := N.eq_zero_or_pos
  · have h0 : ∀ i, x i = 0 := by simpa [sum_eq_zero_iff_of_nonneg fun i _ ↦ hx0 i] using hxN
    simp [h0, Set.zero_smul_set (convexHull_nonempty_iff.2 (coe_nonempty.2 hs))]
  · have hN' : (0 : 𝕜) < N := Nat.cast_pos.2 hN
    refine ⟨∑ i, (x i / N) • w i, ?_, by simp [smul_sum, smul_smul, mul_div_cancel₀ _ hN'.ne']⟩
    rw [← finsum_eq_sum_of_fintype]
    refine (convex_convexHull 𝕜 _).finsum_mem (fun i ↦ div_nonneg (hx0 i) hN'.le) ?_ fun i hi ↦
      subset_convexHull 𝕜 _ (hxs i fun h ↦ hi (by simp [h]))
    rw [finsum_eq_sum_of_fintype, ← sum_div, hxN, div_self hN'.ne']

/-- A combination supported on a face `s` of `K` that lies in the dilate of a face `t` is supported
on `t`. -/
private lemma mem_of_sum_smul_mem_smul_convexHull (hs : s ∈ K.faces) (ht : t ∈ K.faces)
    (hx0 : ∀ i, 0 ≤ x i) (hxN : ∑ i, x i = N) (hxs : ∀ i, x i ≠ 0 → w i ∈ s)
    (h : ∑ i, x i • w i ∈ (N : 𝕜) • convexHull 𝕜 (t : Set E)) {i : Fin (n + 1)} (hi : x i ≠ 0) :
    w i ∈ t := by
  classical
  obtain rfl | hN := N.eq_zero_or_pos
  · have h0 : ∀ i, x i = 0 := by simpa [sum_eq_zero_iff_of_nonneg fun i _ ↦ hx0 i] using hxN
    exact absurd (h0 i) hi
  have hN' : (N : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  -- the point lies in the dilate of `s ∩ t`, and its coordinates with respect to `s` are unique
  have hst := K.inter_subset_convexHull hs ht ⟨(Set.mem_smul_set_iff_inv_smul_mem₀ hN' _ _).1
    (sum_smul_mem_smul_convexHull (K.nonempty_of_mem_faces hs) hx0 hxN hxs),
    (Set.mem_smul_set_iff_inv_smul_mem₀ hN' _ _).1 h⟩
  rw [← coe_inter, Finset.mem_convexHull'] at hst
  obtain ⟨μ, -, hμ1, hμ⟩ := hst
  have := eq_of_sum_smul_eq (K.indep hs) w (a := fun v ↦ if v ∈ t then N * μ v else 0) hxs
    (by rw [← sum_filter, filter_mem_eq_inter, ← mul_sum, hμ1, mul_one, hxN])
    (by
      simp only [ite_smul, zero_smul]
      rw [← sum_filter, filter_mem_eq_inter]
      simp only [mul_smul]
      rw [← smul_sum, hμ, smul_inv_smul₀ hN']) (hxs i hi)
  by_contra hit
  exact hi (by simpa [hit] using this)

/-- The points of the scaled simplex with support in a face of `K` are determined by the
combinations of the points `w i` that they give. -/
private lemma injOn_linearCombination (K : SimplicialComplex 𝕜 E) (w : Fin (n + 1) ↪ E) (N : ℕ) :
    Set.InjOn (Fintype.linearCombination 𝕜 w)
      ((kuhnComplex 𝕜 n N).restrictConvexHull
        {x | ∃ s ∈ K.faces, ∀ i, x i ≠ 0 → w i ∈ s}).space := by
  intro x hx y hy hxy
  obtain ⟨hx, s, hs, hxs⟩ := space_restrictConvexHull_subset hx
  obtain ⟨hy, t, ht, hyt⟩ := space_restrictConvexHull_subset hy
  obtain ⟨hx0, hxN⟩ := space_kuhnComplex_subset hx
  obtain ⟨hy0, hyN⟩ := space_kuhnComplex_subset hy
  simp only [Fintype.linearCombination_apply] at hxy
  have hys (i) (hi : y i ≠ 0) : w i ∈ s := mem_of_sum_smul_mem_smul_convexHull ht hs hy0 hyN hyt
    (hxy ▸ sum_smul_mem_smul_convexHull (K.nonempty_of_mem_faces hs) hx0 hxN hxs) hi
  funext i
  by_cases hi : w i ∈ s
  · rw [← w.injective.extend_apply y 0 i]
    refine eq_of_sum_smul_eq (K.indep hs) w hxs ?_ ?_ hi
    · rw [sum_extend_eq w hys (fun a _ ↦ a) fun _ ↦ rfl, hxN, hyN]
    · rw [sum_extend_eq w hys (fun a v ↦ a • v) fun _ ↦ zero_smul 𝕜 _, hxy]
  · rw [not_imp_comm.1 (hxs i) hi, not_imp_comm.1 (hys i) hi]

/-- **The canonical refinement** of the dilate `N • K` of a geometric simplicial complex `K`, for
the order of its vertices given by `w`: the image under `x ↦ ∑ i, x i • w i` of the simplices of the
Kuhn triangulation of `{x | 0 ≤ x, ∑ i, x i = N}` whose points have support in a face of `K`. -/
noncomputable def canonicalRefinement (K : SimplicialComplex 𝕜 E) (w : Fin (n + 1) ↪ E) (N : ℕ) :
    SimplicialComplex 𝕜 E :=
  ((kuhnComplex 𝕜 n N).restrictConvexHull {x | ∃ s ∈ K.faces, ∀ i, x i ≠ 0 → w i ∈ s}).map
    (Fintype.linearCombination 𝕜 w) (injOn_linearCombination K w N)
    fun _ _ ↦ ⟨(Fintype.linearCombination 𝕜 w).toAffineMap, fun _ _ ↦ rfl⟩

/-- The points of a Kuhn simplex all have support in a face of `K` exactly when the simplex has one
face of `K` containing the supports of all its vertices. -/
private lemma convexHull_subset_iff {u : Finset (Fin (n + 1) → 𝕜)}
    (hu : u ∈ (kuhnComplex 𝕜 n N).faces) :
    convexHull 𝕜 (u : Set (Fin (n + 1) → 𝕜)) ⊆ {x | ∃ s ∈ K.faces, ∀ i, x i ≠ 0 → w i ∈ s} ↔
      ∃ s ∈ K.faces, ∀ x ∈ u, ∀ i, x i ≠ 0 → w i ∈ s := by
  constructor
  · intro h
    -- the support of the barycenter is the union of the supports of the vertices
    have hne := (kuhnComplex 𝕜 n N).nonempty_of_mem_faces hu
    have hpos : (0 : 𝕜) < #u := Nat.cast_pos.2 hne.card_pos
    obtain ⟨s, hs, hsup⟩ := h (Finset.mem_convexHull'.2 ⟨fun _ ↦ (#u : 𝕜)⁻¹,
      fun _ _ ↦ (inv_pos.2 hpos).le, by simp [hpos.ne'], rfl⟩)
    refine ⟨s, hs, fun x hx i hi ↦ hsup i ?_⟩
    have h0 (y) (hy : y ∈ u) : 0 ≤ y i :=
      (space_kuhnComplex_subset ((kuhnComplex 𝕜 n N).subset_space hu hy)).1 i
    rw [← smul_sum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact (mul_pos (inv_pos.2 hpos)
      (sum_pos' h0 ⟨x, hx, (h0 x hx).lt_of_ne' hi⟩)).ne'
  · rintro ⟨s, hs, h⟩ x hx
    refine ⟨s, hs, fun i hi ↦ ?_⟩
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
  rfl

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
  obtain ⟨hx0, hxN⟩ := space_kuhnComplex_subset ((kuhnComplex 𝕜 n N).subset_space hu hx)
  exact sum_smul_mem_smul_convexHull (K.nonempty_of_mem_faces hs) hx0 hxN (hus x hx)

/-- The vertices of the canonical refinement of a complex with vertices in `L` lie in `L`. -/
theorem vertices_canonicalRefinement_subset {L : Submodule ℤ E} (hL : K.vertices ⊆ L) :
    (K.canonicalRefinement w N).vertices ⊆ L := by
  classical
  intro p hp
  obtain ⟨u, hu, ⟨s, hs, hus⟩, hup⟩ := mem_faces_canonicalRefinement.1 (mem_vertices.1 hp)
  obtain ⟨x, hx, rfl⟩ := mem_image.1 (hup ▸ mem_singleton_self p)
  obtain ⟨-, c, -, huc⟩ := mem_kuhnComplex_faces.1 hu
  obtain ⟨y, -, rfl⟩ := mem_kuhnSimplex.1 (huc hx)
  refine L.sum_mem fun i _ ↦ ?_
  by_cases hi : y i = 0
  · simp [hi]
  · rw [Function.comp_apply, Int.cast_smul_eq_zsmul]
    exact L.smul_mem _ (hL (mem_vertices_of_mem_faces hs (hus _ hx i (by simpa using hi))))

/-- A point of the scaled simplex with support in a face of `K` lies in a Kuhn simplex consisting of
such points: the smallest one containing it. -/
private lemma mem_space_restrictConvexHull (hs : s ∈ K.faces) (hx : x ∈ (kuhnComplex 𝕜 n N).space)
    (hxs : ∀ i, x i ≠ 0 → w i ∈ s) :
    x ∈ ((kuhnComplex 𝕜 n N).restrictConvexHull
      {x | ∃ s ∈ K.faces, ∀ i, x i ≠ 0 → w i ∈ s}).space := by
  classical
  obtain ⟨u, hu, hxu⟩ := mem_space_iff.1 hx
  obtain ⟨a, ha0, ha1, rfl⟩ := Finset.mem_convexHull'.1 hxu
  have hx' : ∑ y ∈ u with a y ≠ 0, a y • y ∈
      convexHull 𝕜 ((u.filter fun y ↦ a y ≠ 0 : Finset _) : Set (Fin (n + 1) → 𝕜)) :=
    Finset.mem_convexHull'.2 ⟨a, fun y hy ↦ ha0 y (mem_filter.1 hy).1,
      by rw [sum_filter_ne_zero, ha1], rfl⟩
  have hu' : (u.filter fun y ↦ a y ≠ 0) ∈ (kuhnComplex 𝕜 n N).faces :=
    (kuhnComplex 𝕜 n N).down_closed hu (filter_subset _ _)
      (coe_nonempty.1 (convexHull_nonempty_iff.1 ⟨_, hx'⟩))
  have hsum : ∑ y ∈ u with a y ≠ 0, a y • y = ∑ y ∈ u, a y • y :=
    sum_filter_of_ne fun y _ h h0 ↦ h (by rw [h0, zero_smul])
  refine mem_space_iff.2 ⟨_, mem_restrictConvexHull_faces.2
    ⟨hu', (convexHull_subset_iff hu').2 ⟨s, hs, fun y hy i hi ↦ hxs i ?_⟩⟩, hsum ▸ hx'⟩
  obtain ⟨hyu, hay⟩ := mem_filter.1 hy
  have h0 (z) (hz : z ∈ u) : 0 ≤ z i :=
    (space_kuhnComplex_subset ((kuhnComplex 𝕜 n N).subset_space hu hz)).1 i
  rw [Finset.sum_apply]
  exact (sum_pos' (fun z hz ↦ mul_nonneg (ha0 z hz) (h0 z hz)) ⟨y, hyu,
    mul_pos ((ha0 y hyu).lt_of_ne' hay) ((h0 y hyu).lt_of_ne' hi)⟩).ne'

/-- For `0 < N`, the canonical refinement covers the dilate `N • |K|`, when `w` lists all the
vertices of `K`. -/
@[simp] theorem space_canonicalRefinement (hN : 0 < N) (hw : K.vertices ⊆ Set.range w) :
    (K.canonicalRefinement w N).space = (N : 𝕜) • K.space := by
  classical
  refine Set.Subset.antisymm (fun p hp ↦ ?_) ?_
  · obtain ⟨t, ht, hpt⟩ := mem_space_iff.1 hp
    obtain ⟨s, hs, hts⟩ := exists_subset_smul_convexHull_of_mem_faces_canonicalRefinement ht
    exact Set.smul_set_mono (convexHull_subset_space hs)
      (convexHull_min hts ((convex_convexHull 𝕜 _).smul _) hpt)
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨s, hs, hqs⟩ := mem_space_iff.1 hq
    obtain ⟨μ, hμ0, hμ1, rfl⟩ := Finset.mem_convexHull'.1 hqs
    -- the coordinate vector of the point lies in the scaled simplex
    obtain ⟨x, hxs, hx, hx1, hxq⟩ := exists_sum_smul_eq w
      (fun v hv ↦ hw (mem_vertices_of_mem_faces hs hv)) fun v ↦ N * μ v
    have hx0 (i) : 0 ≤ x i := by
      by_cases hi : w i ∈ s
      · exact hx i hi ▸ mul_nonneg N.cast_nonneg (hμ0 _ hi)
      · exact (not_imp_comm.1 (hxs i) hi).ge
    rw [canonicalRefinement, space_map]
    refine ⟨x, mem_space_restrictConvexHull hs ?_ hxs, ?_⟩
    · rw [space_kuhnComplex hN]
      exact ⟨hx0, by rw [hx1, ← mul_sum, hμ1, mul_one]⟩
    · simp only [Fintype.linearCombination_apply, hxq, mul_smul, smul_sum]

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Extending the coefficients by zero does not change a combination. -/
private lemma sum_extend_smul_eq {k : ℕ} (w : Fin (n + 1) ↪ E) (e : Fin (k + 1) ↪o Fin (n + 1))
    (x : Fin (k + 1) → 𝕜) :
    ∑ i, Function.extend e x 0 i • w i = ∑ i, x i • w (e i) := by
  rw [← sum_preimage e univ e.injective.injOn (fun i ↦ Function.extend e x 0 i • w i)
    fun i _ hi ↦ by rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply, zero_smul]]
  simp only [preimage_univ, e.injective.extend_apply]

/-- **The canonical refinement restricts to the canonical triangulations of the dilated faces**: at
a positive scale, its faces are the images of the Kuhn simplices in the coordinates of a single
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
    have hue {x} (hx : x ∈ u) : Function.extend e (x ∘ e) 0 = x := by
      funext i
      by_cases hi : i ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hi
        rw [e.injective.extend_apply, Function.comp_apply]
      · rw [Function.extend_apply' _ _ _ hi, Pi.zero_apply]
        exact (not_imp_comm.1 (hus x hx i) (fun h ↦ hi (by simpa [e, I] using h))).symm
    have huu : (u.image (· ∘ e)).image (Function.extend e · 0) = u := by
      rw [image_image]
      exact (image_congr fun x hx ↦ hue hx).trans image_id
    refine ⟨_, hIs, k, e, by rw [Set.range_comp, range_orderEmbOfFin, coe_image], u.image (· ∘ e),
      (image_extend_mem_kuhnComplex_faces_iff hN e).1 (huu.symm ▸ hu), ?_⟩
    rw [image_image]
    exact image_congr fun x hx ↦ (sum_extend_smul_eq w e (x ∘ e)).symm.trans (by rw [hue hx])
  · rintro ⟨s, hs, k, e, hes, u, hu, rfl⟩
    refine ⟨_, (image_extend_mem_kuhnComplex_faces_iff hN e).2 hu, ⟨s, hs, ?_⟩, ?_⟩
    · simp only [forall_mem_image]
      intro x _ i hi
      obtain ⟨a, rfl⟩ :=
        by_contra fun h ↦ hi (Function.extend_apply' x (0 : Fin (n + 1) → 𝕜) i h)
      exact mem_coe.1 (hes ▸ Set.mem_range_self a)
    · rw [image_image]
      exact image_congr fun x _ ↦ sum_extend_smul_eq w e x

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

/-- Let `t` be the image of a set `u` of vertices of a Kuhn simplex with support in an affinely
independent set `s` of lattice points. The vectors of the edge lattice of `s` that are parallel to
`t` lie in the edge lattice of `t`. -/
private lemma edgeLattice_inf_directionLattice_le [DecidableEq E] (hsL : (s : Set E) ⊆ L)
    (hind : AffineIndependent ℝ ((↑) : s → E)) {u : Finset (Fin (n + 1) → ℝ)}
    (hu : u ∈ (kuhnComplex ℝ n N).faces) (hus : ∀ x ∈ u, ∀ i, x i ≠ 0 → w i ∈ s)
    (htL : ((u.image fun x ↦ ∑ i, x i • w i : Finset E) : Set E) ⊆ L) :
    L.edgeLattice s ⊓ L.directionLattice (u.image fun x ↦ ∑ i, x i • w i) ≤
      L.edgeLattice (u.image fun x ↦ ∑ i, x i • w i) := by
  classical
  intro z hz
  obtain ⟨hzs, hzt⟩ := AddSubgroup.mem_inf.1 hz
  let f : (Fin (n + 1) → ℝ) →ₗ[ℝ] E := Fintype.linearCombination ℝ w
  have hf : ((u.image fun x ↦ ∑ i, x i • w i : Finset E) : Set E) = f '' u := coe_image
  -- `z` is the image of a combination `x` of the points of `u` with weights `a` of sum `0`
  have hzt := ((L.mem_directionLattice _).1 hzt).2
  rw [hf, ← f.coe_toAffineMap, ← AffineMap.map_vectorSpan, Submodule.mem_map] at hzt
  obtain ⟨x, hx, hxz⟩ := hzt
  replace hxz : ∑ i, x i • w i = z := hxz
  obtain ⟨a, ha, hax⟩ := mem_vectorSpan_finset_iff.1 hx
  -- `z` is an integer combination of the points of `s`, so the coordinates of `x` are integers
  rw [L.edgeLattice_eq_vectorSpan_int s hsL, Submodule.mem_toAddSubgroup,
    mem_vectorSpan_finset_iff] at hzs
  obtain ⟨m, hm, hmz⟩ := hzs
  have hxs (i) (hi : x i ≠ 0) : w i ∈ s := by
    rw [← hax, Finset.sum_apply] at hi
    obtain ⟨y, hy, hyi⟩ := exists_ne_zero_of_sum_ne_zero hi
    exact hus y hy i (right_ne_zero_of_mul hyi)
  have hx0 : ∑ i, x i = 0 := by
    rw [← hax]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum]
    rw [sum_congr rfl fun y hy ↦ by
      rw [(space_kuhnComplex_subset ((kuhnComplex ℝ n N).subset_space hu hy)).2], ← sum_mul, ha,
      zero_mul]
  have hxm : x = Int.cast ∘ fun i ↦ if w i ∈ s then m (w i) else 0 := by
    funext i
    by_cases hi : w i ∈ s
    · simpa [hi] using eq_of_sum_smul_eq hind w (a := fun v ↦ (m v : ℝ)) hxs
        (by rw [hx0]; exact_mod_cast hm.symm)
        (by simpa only [Int.cast_smul_eq_zsmul, hmz] using hxz) hi
    · simpa [hi] using not_imp_comm.1 (hxs i) hi
  -- since the Kuhn simplices are unimodular, `x` is an integer combination of differences
  obtain ⟨-, c, -, huc⟩ := mem_kuhnComplex_faces.1 hu
  have hxu : x ∈ vectorSpan ℤ (u : Set (Fin (n + 1) → ℝ)) := by
    rw [hxm] at hx ⊢
    exact intCast_comp_mem_vectorSpan_int_of_subset_kuhnSimplex huc hx
  rw [L.edgeLattice_eq_vectorSpan_int _ htL, Submodule.mem_toAddSubgroup, hf,
    ← LinearMap.coe_restrictScalars ℤ, ← LinearMap.coe_toAffineMap, ← AffineMap.map_vectorSpan]
  exact ⟨x, hxu, hxz⟩

/-- **The index does not grow under dilation**: the index of a simplex of the canonical refinement
of a complex with vertices in `L` divides the index of every face `s` of the complex whose dilate
contains the simplex. -/
theorem latticeIndex_dvd_of_mem_faces_canonicalRefinement (hL : K.vertices ⊆ L) (hs : s ∈ K.faces)
    (ht : t ∈ (K.canonicalRefinement w N).faces)
    (hts : (t : Set E) ⊆ (N : ℝ) • convexHull ℝ (s : Set E)) :
    L.latticeIndex t ∣ L.latticeIndex s := by
  classical
  have htL : (t : Set E) ⊆ L := fun p hp ↦
    vertices_canonicalRefinement_subset hL (mem_vertices_of_mem_faces ht hp)
  have hsL : (s : Set E) ⊆ L := fun v hv ↦ hL (mem_vertices_of_mem_faces hs hv)
  have hspan : vectorSpan ℝ (t : Set E) ≤ vectorSpan ℝ (s : Set E) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨p, hp, q, hq, rfl⟩
    obtain ⟨a, ha, rfl⟩ := hts hp
    obtain ⟨b, hb, rfl⟩ := hts hq
    rw [← direction_affineSpan]
    simpa only [vsub_eq_sub, ← smul_sub, SetLike.mem_coe] using Submodule.smul_mem _ (N : ℝ)
      (AffineSubspace.vsub_mem_direction (convexHull_subset_affineSpan (s : Set E) ha)
        (convexHull_subset_affineSpan (s : Set E) hb))
  have hdir : L.directionLattice t ≤ L.directionLattice s := fun z hz ↦ by
    rw [mem_directionLattice] at hz ⊢
    exact hz.imp_right fun h ↦ hspan h
  obtain ⟨u, hu, ⟨s', hs', hus'⟩, rfl⟩ := mem_faces_canonicalRefinement.1 ht
  have hus (x) (hx : x ∈ u) (i) (hi : x i ≠ 0) : w i ∈ s := by
    obtain ⟨hx0, hxN⟩ := space_kuhnComplex_subset ((kuhnComplex ℝ n N).subset_space hu hx)
    exact mem_of_sum_smul_mem_smul_convexHull hs' hs hx0 hxN (hus' x hx)
      (hts (mem_coe.2 (mem_image_of_mem _ hx))) hi
  rw [latticeIndex_def, latticeIndex_def]
  refine dvd_trans ?_ (AddSubgroup.relIndex_dvd_of_le_right hdir)
  rw [← AddSubgroup.inf_relIndex_right (L.edgeLattice s)]
  exact AddSubgroup.relIndex_dvd_of_le_left _
    (edgeLattice_inf_directionLattice_le hsL (K.indep hs) hu hus htL)

/-- **Dilation preserves unimodular triangulations**: if every face of a complex with vertices in
`L` has index `1`, then so does every simplex of its canonical refinement. -/
theorem latticeIndex_eq_one_of_mem_faces_canonicalRefinement (hL : K.vertices ⊆ L)
    (hK : ∀ s ∈ K.faces, L.latticeIndex s = 1) (ht : t ∈ (K.canonicalRefinement w N).faces) :
    L.latticeIndex t = 1 := by
  obtain ⟨s, hs, hts⟩ := exists_subset_smul_convexHull_of_mem_faces_canonicalRefinement ht
  exact Nat.dvd_one.1 (hK s hs ▸ latticeIndex_dvd_of_mem_faces_canonicalRefinement hL hs ht hts)

end Index

end Submodule
