/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import TauCeti.Geometry.Convex.AEquivalent
import TauCeti.Analysis.Convex.SimplicialComplex.Basic
import TauCeti.LinearAlgebra.AffineSpace.Combination
import TauCeti.LinearAlgebra.AffineSpace.Span

/-!
# Carriers of box points in A-equivalent simplices

Let `s` be an affinely independent set of points of a lattice `L : Submodule ℤ E`, and `u` a vector
of `L` parallel to `s`. The translates of the points of `s` by `u` are lattice points of the affine
span of `s`, and modulo integers their barycentric coordinates are the weights `a` of sum `0` with
`u = ∑ x ∈ s, a x • x`. The box carrier of `u` in `s` is the face of the points whose weight is not
an integer. It is empty exactly when `u` lies in the edge lattice of `s`. Otherwise it has a
non-degenerate box point: a lattice point of its affine span with no integer barycentric
coordinate. Such points are used to lower the index of the simplices that contain their carriers:
for a sufficiently divisible dilate of the triangulation, one looks for a suitable refinement, with
the box points among its vertices, whose simplices inside those simplices all have smaller index.

To do this for several simplices at the same time, no two of the carriers may lie in a common
simplex of the triangulation. For A-equivalent ordered simplices (`TauCeti.AEquivalent`) this can be
arranged: if the carriers of one vector `u` in two of them lie in a common simplex, the carriers are
equal. For instance, the segments `[0, 1]` and `[1, 2]` of the real line are A-equivalent, and the
carriers of `1 / 2` are the two segments, which do not lie in a common simplex.

For the proof, let `e i` be the differences of consecutive points of the first simplex and
`u = ∑ i, z i • e i`. The box carrier of `u` consists of the points with nonzero weight in
`∑ i, fract (z i) • e i`. That vector is the same for both simplices, and its weights on a simplex
that contains both carriers are unique.

## Main definitions

* `Finset.boxCarrier s u`: the points of `s` at which `u` has a weight that is not an integer.

## Main statements

* `Finset.boxCarrier_eq_empty_iff`, `Finset.boxCarrier_eq_empty_iff_mem_edgeLattice`: the box
  carrier of `u` is empty exactly when `u` is an integer combination of differences of points of
  `s`. If these differences are lattice vectors, this says that `u` lies in the edge lattice.
* `Finset.exists_sum_smul_mem_forall_ne_intCast_boxCarrier`: a nonempty box carrier of a lattice
  vector has a non-degenerate box point.
* `TauCeti.AEquivalent.boxCarrier_eq`: the box carriers of a vector in two A-equivalent simplices
  are equal if they lie in a common simplex.
* `Submodule.exists_subset_faces_of_latticeIndex_ne_one`: in a triangulation, the simplices
  A-equivalent to a given one of index different from `1` contain members of a set of faces with
  non-degenerate box points, no two of which lie in a common face.

## References

* C. Haase, A. Paffenholz, L. C. Piechnik, F. Santos, *Existence of unimodular triangulations -
  positive results*, Mem. Amer. Math. Soc. 270 (2021), no. 1321; arXiv:1405.1687v3, §4.3 and
  Lemma 4.25.
-/

public section

open Finset Geometry

namespace Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Finset E} {u p : E} {a : E → ℝ}

open Classical in
/-- The box carrier of a vector `u` in a finite set `s`: the points `p` of `s` such that
`u = ∑ x ∈ s, a x • x` for weights `a` of sum `0` whose value at `p` is not an integer. -/
noncomputable def boxCarrier (s : Finset E) (u : E) : Finset E :=
  s.filter fun p ↦ ∃ a : E → ℝ, ∑ x ∈ s, a x = 0 ∧ ∑ x ∈ s, a x • x = u ∧ ∀ n : ℤ, a p ≠ n

open Classical in
/-- The box carrier of `u` in `s` is the set of the points of `s` at which `u` has a weight that is
not an integer, as a filter of `s`. -/
theorem boxCarrier_def (s : Finset E) (u : E) : s.boxCarrier u =
    s.filter fun p ↦ ∃ a : E → ℝ, ∑ x ∈ s, a x = 0 ∧ ∑ x ∈ s, a x • x = u ∧ ∀ n : ℤ, a p ≠ n :=
  (rfl)

/-- A point of `s` lies in the box carrier of `u` when `u` is a combination of the points of `s`
with weights of sum `0` whose weight at the point is not an integer. -/
theorem mem_boxCarrier : p ∈ s.boxCarrier u ↔ p ∈ s ∧
    ∃ a : E → ℝ, ∑ x ∈ s, a x = 0 ∧ ∑ x ∈ s, a x • x = u ∧ ∀ n : ℤ, a p ≠ n := by
  simp [boxCarrier]

/-- The box carrier of a vector in `s` is a subset of `s`. -/
theorem boxCarrier_subset (s : Finset E) (u : E) : s.boxCarrier u ⊆ s :=
  fun _ hp ↦ (mem_boxCarrier.1 hp).1

/-- A vector whose box carrier in `s` is nonempty is parallel to `s`. -/
theorem mem_vectorSpan_of_boxCarrier_nonempty (h : (s.boxCarrier u).Nonempty) :
    u ∈ vectorSpan ℝ (s : Set E) := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨-, a, ha, hau, -⟩ := mem_boxCarrier.1 hp
  exact TauCeti.mem_vectorSpan_finset_iff.2 ⟨a, ha, hau⟩

/-- If `s` is affinely independent, the weights `a` of sum `0` with `∑ x ∈ s, a x • x = u` are
unique on `s`, and the box carrier of `u` consists of the points whose weight is not an integer. -/
theorem mem_boxCarrier_iff_of_sum_eq (hind : AffineIndependent ℝ ((↑) : s → E))
    (ha : ∑ x ∈ s, a x = 0) (hau : ∑ x ∈ s, a x • x = u) (hp : p ∈ s) :
    p ∈ s.boxCarrier u ↔ ∀ n : ℤ, a p ≠ n := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_boxCarrier.2 ⟨hp, a, ha, hau, h⟩⟩
  obtain ⟨-, b, hb, hbu, hbp⟩ := mem_boxCarrier.1 h
  rwa [hind.eq_of_sum_eq_sum_subtype (ha.trans hb.symm) (hau.trans hbu.symm) p hp]

/-- **Box points of the carrier.** Let `s` be a set of points of `L` and `u` a vector of `L` whose
box carrier in `s` is nonempty. If `s` is affinely independent, some affine combination of the
points of the box carrier lies in `L` and has no integer weight. -/
theorem exists_sum_smul_mem_forall_ne_intCast_boxCarrier {L : Submodule ℤ E}
    (hs : (s : Set E) ⊆ L) (hind : AffineIndependent ℝ ((↑) : s → E)) (hu : u ∈ L)
    (hne : (s.boxCarrier u).Nonempty) :
    ∃ a : E → ℝ, ∑ x ∈ s.boxCarrier u, a x = 1 ∧ ∑ x ∈ s.boxCarrier u, a x • x ∈ L ∧
      ∀ x ∈ s.boxCarrier u, ∀ n : ℤ, a x ≠ n := by
  classical
  obtain ⟨p, hp⟩ := hne
  obtain ⟨-, a, ha, hau, -⟩ := mem_boxCarrier.1 hp
  have hsub := s.boxCarrier_subset u
  -- Off the carrier the weights are integers, and they can be moved to the point `p`.
  have hint : ∀ x ∈ s \ s.boxCarrier u, ∃ n : ℤ, a x = n := fun x hx ↦ by
    obtain ⟨hxs, hxu⟩ := mem_sdiff.1 hx
    simpa [mem_boxCarrier_iff_of_sum_eq hind ha hau hxs] using hxu
  choose! m hm using hint
  set k : ℤ := 1 + ∑ x ∈ s \ s.boxCarrier u, m x
  have hsplit : ∑ x ∈ s.boxCarrier u, a x = -∑ x ∈ s \ s.boxCarrier u, (m x : ℝ) := by
    rw [← sum_congr rfl hm, eq_neg_iff_add_eq_zero, add_comm, sum_sdiff hsub, ha]
  refine ⟨fun x ↦ a x + ((if x = p then k else 0 : ℤ) : ℝ), ?_, ?_, fun x hx n h ↦ ?_⟩
  · simp [sum_add_distrib, hsplit, hp, k]
  · have h : ∑ x ∈ s.boxCarrier u, a x • x = u - ∑ x ∈ s \ s.boxCarrier u, m x • x := by
      have h' : ∑ x ∈ s \ s.boxCarrier u, m x • x = ∑ x ∈ s \ s.boxCarrier u, a x • x :=
        sum_congr rfl fun x hx ↦ by rw [hm x hx, Int.cast_smul_eq_zsmul]
      rw [eq_sub_iff_add_eq, add_comm, h', sum_sdiff hsub, hau]
    simp only [add_smul, sum_add_distrib, Int.cast_smul_eq_zsmul, h]
    exact L.add_mem (L.sub_mem hu (sum_mem fun x hx ↦ L.smul_mem _ (hs (sdiff_subset hx))))
      (sum_mem fun x hx ↦ L.smul_mem _ (hs (hsub hx)))
  · refine (mem_boxCarrier_iff_of_sum_eq hind ha hau (hsub hx)).1 hx (n - if x = p then k else 0) ?_
    push_cast at h ⊢
    linarith

/-- Let `s` be affinely independent. The box carrier in `s` of a vector parallel to `s` is empty
exactly when the vector is an integer combination of differences of points of `s`. -/
theorem boxCarrier_eq_empty_iff (hind : AffineIndependent ℝ ((↑) : s → E))
    (hu : u ∈ vectorSpan ℝ (s : Set E)) :
    s.boxCarrier u = ∅ ↔ u ∈ vectorSpan ℤ (s : Set E) := by
  obtain ⟨a, ha, hau⟩ := TauCeti.mem_vectorSpan_finset_iff.1 hu
  rw [TauCeti.mem_vectorSpan_finset_iff, eq_empty_iff_forall_notMem]
  constructor
  · intro h
    have hint : ∀ x ∈ s, ∃ n : ℤ, a x = n := fun x hx ↦ by
      simpa [mem_boxCarrier_iff_of_sum_eq hind ha hau hx] using h x
    choose! m hm using hint
    rw [sum_congr rfl hm] at ha
    refine ⟨m, by exact_mod_cast ha, ?_⟩
    rw [← hau]
    exact sum_congr rfl fun x hx ↦ by rw [hm x hx, Int.cast_smul_eq_zsmul]
  · rintro ⟨m, hm, hmu⟩ x hx
    have hxs := s.boxCarrier_subset u hx
    exact (mem_boxCarrier_iff_of_sum_eq (a := fun x ↦ (m x : ℝ)) hind (by exact_mod_cast hm)
      (by simpa [Int.cast_smul_eq_zsmul] using hmu) hxs).1 hx (m x) rfl

/-- Let `s` be an affinely independent set of points whose differences lie in `L`. The box carrier
in `s` of a vector parallel to `s` is empty exactly when the vector lies in the edge lattice of
`s`. -/
theorem boxCarrier_eq_empty_iff_mem_edgeLattice {L : Submodule ℤ E}
    (hs : vectorSpan ℤ (s : Set E) ≤ L) (hind : AffineIndependent ℝ ((↑) : s → E))
    (hu : u ∈ vectorSpan ℝ (s : Set E)) : s.boxCarrier u = ∅ ↔ u ∈ L.edgeLattice s := by
  rw [boxCarrier_eq_empty_iff hind hu, L.edgeLattice_eq_vectorSpan_int_of_vectorSpan_le s hs,
    Submodule.mem_toAddSubgroup]

end Finset

namespace TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} {v w : Fin (n + 1) → E}

/-- The weight at the `j`-th point of a combination of the differences `v (i + 1) - v i` with
coefficients `z i`, extended by `0` on both sides. -/
private def edgeWeight (z : Fin n → ℝ) (j : Fin (n + 1)) : ℝ :=
  (Fin.cons 0 z : Fin (n + 1) → ℝ) j - (Fin.snoc z 0 : Fin (n + 1) → ℝ) j

private theorem sum_edgeWeight (z : Fin n → ℝ) : ∑ j, edgeWeight z j = 0 := by
  simp [edgeWeight, sum_sub_distrib]

private theorem sum_edgeWeight_smul (z : Fin n → ℝ) (v : Fin (n + 1) → E) :
    ∑ j, edgeWeight z j • v j = ∑ i, z i • (v i.succ - v i.castSucc) := by
  simp only [edgeWeight, sub_smul, smul_sub, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc (fun j ↦ (Fin.snoc z 0 : Fin (n + 1) → ℝ) j • v j)]
  simp

/-- Replacing the coefficients by their fractional parts, the weights that are not integers become
the weights that are not `0`. -/
private theorem edgeWeight_fract_ne_zero_iff (z : Fin n → ℝ) (j : Fin (n + 1)) :
    edgeWeight (fun i ↦ Int.fract (z i)) j ≠ 0 ↔ ∀ m : ℤ, edgeWeight z j ≠ m := by
  have hcons : (Fin.cons 0 (fun i ↦ Int.fract (z i)) : Fin (n + 1) → ℝ) j =
      Int.fract ((Fin.cons 0 z : Fin (n + 1) → ℝ) j) := by
    simpa [Function.comp_def] using (congrFun (Fin.comp_cons Int.fract 0 z) j).symm
  have hsnoc : (Fin.snoc (fun i ↦ Int.fract (z i)) 0 : Fin (n + 1) → ℝ) j =
      Int.fract ((Fin.snoc z 0 : Fin (n + 1) → ℝ) j) := by
    simpa [Function.comp_def] using (congrFun (Fin.comp_snoc Int.fract z 0) j).symm
  simp only [edgeWeight, hcons, hsnoc, sub_ne_zero, ne_eq, Int.fract_eq_fract, not_exists]

variable [DecidableEq E]

/-- The box carrier of `∑ i, z i • (v (i + 1) - v i)` in an affinely independent family `v` is the
support of the weights of `∑ i, fract (z i) • (v (i + 1) - v i)`. These weights are given as a
function `b` on the points, so that they can be summed over any set containing the box carrier. -/
private theorem exists_weights_boxCarrier (hv : AffineIndependent ℝ v) {z : Fin n → ℝ} {u : E}
    (hu : ∑ i, z i • (v i.succ - v i.castSucc) = u) :
    ∃ b : E → ℝ, (∀ p, p ∈ (univ.image v).boxCarrier u ↔ b p ≠ 0) ∧
      ∀ t : Finset E, (univ.image v).boxCarrier u ⊆ t → ∑ p ∈ t, b p = 0 ∧
        ∑ p ∈ t, b p • p = ∑ i, Int.fract (z i) • (v i.succ - v i.castSucc) := by
  have hinj := hv.injective
  set b : E → ℝ := Function.extend v (edgeWeight fun i ↦ Int.fract (z i)) 0
  have hbv (j : Fin (n + 1)) : b (v j) = edgeWeight (fun i ↦ Int.fract (z i)) j :=
    hinj.extend_apply _ _ j
  have hb (p : E) : p ∈ (univ.image v).boxCarrier u ↔ b p ≠ 0 := by
    by_cases hp : ∃ j, v j = p
    · obtain ⟨j, rfl⟩ := hp
      rw [hbv, edgeWeight_fract_ne_zero_iff,
        mem_boxCarrier_iff_of_sum_eq (a := Function.extend v (edgeWeight z) 0)
          (hv.range.mono (s := ↑(univ.image v)) (by simp)) ?_ ?_ (mem_image_of_mem v (mem_univ j)),
        hinj.extend_apply]
      · simp [sum_image hinj.injOn, hinj.extend_apply, sum_edgeWeight]
      · simp [sum_image hinj.injOn, hinj.extend_apply, sum_edgeWeight_smul, hu]
    · refine iff_of_false (fun h ↦ hp ?_) (by simp [b, Function.extend_apply' _ _ _ hp])
      simpa using boxCarrier_subset _ _ h
  -- `b` vanishes off the box carrier, so sums over `t` agree with sums over the points of `v`.
  have hb0 {t : Finset E} (ht : (univ.image v).boxCarrier u ⊆ t) {p : E} (hp : p ∉ t) : b p = 0 :=
    not_not.1 fun h ↦ hp (ht ((hb p).2 h))
  have hbt {p : E} (hp : p ∉ univ.image v) : b p = 0 := hb0 (boxCarrier_subset _ _) hp
  refine ⟨b, hb, fun t ht ↦ ⟨?_, ?_⟩⟩
  · rw [sum_congr_of_eq_on_inter (s₂ := univ.image v) (g := b) (fun p _ hp ↦ hbt hp)
      (fun p _ hp ↦ hb0 ht hp) fun _ _ _ ↦ rfl, sum_image hinj.injOn]
    simp [hbv, sum_edgeWeight]
  · rw [sum_congr_of_eq_on_inter (s₂ := univ.image v) (g := fun p ↦ b p • p)
      (fun p _ hp ↦ by rw [hbt hp, zero_smul]) (fun p _ hp ↦ by rw [hb0 ht hp, zero_smul])
      fun _ _ _ ↦ rfl, sum_image hinj.injOn]
    simp [hbv, sum_edgeWeight_smul]

/-- **Carriers in A-equivalent simplices.** Let `v` and `w` be A-equivalent ordered simplices. If
the box carriers of a vector `u` in `v` and in `w` are faces of a common simplex, they are equal. -/
theorem AEquivalent.boxCarrier_eq (h : AEquivalent v w) (hv : AffineIndependent ℝ v) {u : E}
    (hind : AffineIndependent ℝ ((↑) :
      ↥((univ.image v).boxCarrier u ∪ (univ.image w).boxCarrier u) → E)) :
    (univ.image v).boxCarrier u = (univ.image w).boxCarrier u := by
  by_cases hu : u ∈ vectorSpan ℝ (Set.range v)
  · obtain ⟨z, hz⟩ : ∃ z : Fin n → ℝ, ∑ i, z i • (v i.succ - v i.castSucc) = u :=
      (Submodule.mem_span_range_iff_exists_fun ℝ).1 <|
        vectorSpan_range_le_iff_forall_succ_vsub_castSucc_mem.2
          (fun i ↦ Submodule.subset_span (Set.mem_range_self i)) hu
    have hw := h.affineIndependent_iff.1 hv
    obtain ⟨σ, hσ⟩ := aEquivalent_iff.1 h
    -- The coefficients of `u` in the differences of `w` are those in the differences of `v`,
    -- permuted, and so are their fractional parts.
    have hperm (f : Fin n → ℝ) : ∑ i, f (σ i) • (w i.succ - w i.castSucc) =
        ∑ i, f i • (v i.succ - v i.castSucc) := by
      simp only [hσ]
      exact Equiv.sum_comp σ fun i ↦ f i • (v i.succ - v i.castSucc)
    obtain ⟨b, hb, hbs⟩ := exists_weights_boxCarrier hv hz
    obtain ⟨c, hc, hcs⟩ := exists_weights_boxCarrier hw ((hperm z).trans hz)
    obtain ⟨hb0, hbu⟩ := hbs _ subset_union_left
    obtain ⟨hc0, hcu⟩ := hcs _ subset_union_right
    have hbc := hind.eq_of_sum_eq_sum_subtype (hb0.trans hc0.symm)
      (hbu.trans ((hperm fun i ↦ Int.fract (z i)).symm.trans hcu.symm))
    ext p
    refine ⟨fun hp ↦ (hc p).2 ?_, fun hp ↦ (hb p).2 ?_⟩
    · rw [← hbc p (mem_union_left _ hp)]
      exact (hb p).1 hp
    · rw [hbc p (mem_union_right _ hp)]
      exact (hc p).1 hp
  · have h1 : (univ.image v).boxCarrier u = ∅ := not_nonempty_iff_eq_empty.1 fun hne ↦
      hu (by simpa using mem_vectorSpan_of_boxCarrier_nonempty hne)
    have h2 : (univ.image w).boxCarrier u = ∅ := not_nonempty_iff_eq_empty.1 fun hne ↦
      hu (by simpa [h.vectorSpan_eq ℝ] using mem_vectorSpan_of_boxCarrier_nonempty hne)
    rw [h1, h2]

end TauCeti

namespace Submodule

open TauCeti

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {L : Submodule ℤ E}
  {K : SimplicialComplex ℝ E} {n : ℕ}

/-- **Carriers of an A-equivalence class.** Let `K` be a simplicial complex with vertices in `L`,
and let `v` be an ordered simplex, not necessarily with vertices in `L`, whose index is not `1`.
There is a set `T` of faces of `K`, each with an affine combination in `L` that has no integer
weight, such that no face of `K` contains two members of `T`, and every face of `K` that can be
ordered to be A-equivalent to `v` contains a member of `T`. -/
theorem exists_subset_faces_of_latticeIndex_ne_one (hK : K.vertices ⊆ L) {v : Fin (n + 1) → E}
    (hv : AffineIndependent ℝ v) (hidx : L.latticeIndex (univ.image v) ≠ 1) :
    ∃ T ⊆ K.faces,
      (∀ F ∈ T, ∃ a : E → ℝ, ∑ x ∈ F, a x = 1 ∧ ∑ x ∈ F, a x • x ∈ L ∧
        ∀ x ∈ F, ∀ m : ℤ, a x ≠ m) ∧
      (T.Pairwise fun F G ↦ F ∪ G ∉ K.faces) ∧
      ∀ w : Fin (n + 1) → E, AEquivalent v w → univ.image w ∈ K.faces →
        ∃ F ∈ T, F ⊆ univ.image w := by
  rw [ne_eq, latticeIndex_eq_one_iff, not_le_iff_exists_mem_notMem] at hidx
  obtain ⟨u, hu, hue⟩ := hidx
  have hsL {s : Finset E} (hs : s ∈ K.faces) : (s : Set E) ⊆ L := fun x hx ↦
    hK (SimplicialComplex.mem_vertices_of_mem_faces hs hx)
  have hne {w : Fin (n + 1) → E} (hw : AEquivalent v w) (hwK : univ.image w ∈ K.faces) :
      ((univ.image w).boxCarrier u).Nonempty := by
    have hwL (i) : w i ∈ L := hsL hwK (by simp)
    have hspan : vectorSpan ℤ (Set.range w) ≤ L :=
      vectorSpan_range_le_iff_forall_succ_vsub_castSucc_mem.2 fun i ↦ L.sub_mem (hwL _) (hwL _)
    rw [hw.directionLattice_eq L] at hu
    rw [← hw.symm.edgeLattice_eq hspan] at hue
    exact ne_empty_iff_nonempty.1 fun h ↦ hue <|
      (boxCarrier_eq_empty_iff_mem_edgeLattice (by simpa using hspan) (K.indep hwK)
        ((L.mem_directionLattice _).1 hu).2).1 h
  refine ⟨{F | ∃ w, AEquivalent v w ∧ univ.image w ∈ K.faces ∧ (univ.image w).boxCarrier u = F},
    ?_, ?_, ?_, fun w hw hwK ↦ ⟨_, ⟨w, hw, hwK, rfl⟩, boxCarrier_subset _ _⟩⟩
  · rintro _ ⟨w, hw, hwK, rfl⟩
    exact K.down_closed hwK (boxCarrier_subset _ _) (hne hw hwK)
  · rintro _ ⟨w, hw, hwK, rfl⟩
    exact exists_sum_smul_mem_forall_ne_intCast_boxCarrier (hsL hwK) (K.indep hwK)
      ((L.mem_directionLattice _).1 hu).1 (hne hw hwK)
  · rintro _ ⟨w, hw, -, rfl⟩ _ ⟨w', hw', -, rfl⟩ hww hF
    exact hww ((hw.symm.trans hw').boxCarrier_eq (hw.affineIndependent_iff.1 hv) (K.indep hF))

end Submodule
