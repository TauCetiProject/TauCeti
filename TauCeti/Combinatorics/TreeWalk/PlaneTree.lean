/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.DepthFirstWalk
public import TauCeti.Combinatorics.TreeWalk.Leading
import TauCeti.Combinatorics.Tree.Plane.Enumeration
import TauCeti.Data.List.Infix

/-!
# Plane trees and closed tree walks

The depth-first walk around a plane tree with `n` edges visits `n + 1` addresses in `2 * n` steps
and crosses each edge twice. Labelling each vertex by the time of its first visit turns it into a
closed tree walk of length `2 * n`, which keeps the coincidences of the walk: it is at the same
label at two times iff the walk around the tree is at the same address. It also keeps the depths,
since the walk goes away from the root exactly at the steps that discover a vertex. So it determines
the contour of the tree, hence the tree when the vertices carry no labels, and since both sides are
counted by `catalan n`, every closed tree walk of length `2 * n` comes from a plane tree.

## Main definitions

* `TauCeti.PlaneTree.toClosedTreeWalk`: the closed tree walk of a plane tree.
* `TauCeti.PlaneTree.equivClosedTreeWalk`: unlabelled plane trees with `n` edges are in bijection
  with closed tree walks of length `2 * n`.

## Main statements

* `TauCeti.PlaneTree.toClosedTreeWalk_eq_iff`: the coincidences of the closed tree walk.
* `TauCeti.PlaneTree.length_contourAddr_add_one_eq_iff`: the steps away from the root are those that
  discover a vertex.
* `TauCeti.PlaneTree.card_filter_sym2_contourAddr_eq`: the depth-first walk crosses each edge
  exactly twice.
* `TauCeti.PlaneTree.card_mul_le_card_filter_contourAddr_mul`: the proportion of the steps of the
  walk that start or end in a set of vertices is at least the proportion of vertices in the set, for
  a tree with at least one edge.
* `TauCeti.PlaneTree.toClosedTreeWalk_inj`: the closed tree walk determines an unlabelled plane
  tree.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.1.3, Lemma 2.1.6, for the closed walks that cross each edge of a tree
  twice.
-/

public section

open Finset

namespace TauCeti.PlaneTree

open TreeWalk

variable {α : Type*} {n : ℕ}

/-- Labelling each vertex by the time of its first visit turns the depth-first walk around a plane
tree with `n` edges into a closed tree walk of length `2 * n`. -/
private theorem isTreeWalk_canonicalWalk_contourAddr {t : PlaneTree α} (ht : t.size = n + 1) :
    IsTreeWalk n (canonicalWalk fun i : Fin (2 * n + 1) ↦ t.contourAddr i) := by
  have himage : #(univ.image fun i : Fin (2 * n + 1) ↦ t.contourAddr i) = n + 1 := by
    have hvertices : (univ.image fun i : Fin (2 * n + 1) ↦ t.contourAddr i) =
        t.vertices.toFinset := by
      ext u
      rw [List.mem_toFinset, ← mem_contourAddresses, ← ofFn_contourAddr ht, List.mem_ofFn]
      simp
    rw [hvertices, card_toFinset_vertices, ht]
  have hclosed : t.contourAddr (2 * n) = [] := t.contourAddr_eq_nil_of_le (by omega)
  rcases n.eq_zero_or_pos with rfl | hn
  · exact isTreeWalk_canonicalWalk _ (by simp) himage fun i ↦ i.elim0
  have : NeZero n := ⟨hn.ne'⟩
  have hcyc := cyclicPath_castSucc_eq (v := fun i : Fin (2 * n + 1) ↦ t.contourAddr i)
    (by simp [hclosed])
  rw [← hcyc] at himage ⊢
  rw [image_cyclicPath] at himage
  refine isTreeWalk_canonicalWalk_cyclic _ (fun i ↦ ?_) himage
  simp only [Fin.val_castSucc, contourAddr_finRotate ht]
  obtain ⟨j, hj, h₁, h₂⟩ :=
    t.exists_contourAddr_eq_and_contourAddr_add_one_eq (i := i) (by omega)
  refine ⟨⟨j, by omega⟩, ?_, by rw [h₁, h₂, Sym2.eq_swap]⟩
  rintro rfl
  exact t.contourAddr_ne_contourAddr_add_one hj h₁

/-- The closed tree walk of a plane tree with `n` edges: the depth-first walk around the tree, with
each vertex labelled by the time of its first visit. -/
def toClosedTreeWalk (t : PlaneTree α) (ht : t.size = n + 1) : ClosedTreeWalk n :=
  canonicalTreeWalk ⟨_, isTreeWalk_canonicalWalk_contourAddr ht⟩

/-- The closed tree walk of a plane tree labels each vertex by the time of its first visit. -/
theorem toClosedTreeWalk_apply {t : PlaneTree α} (ht : t.size = n + 1) (i : ℕ) :
    (t.toClosedTreeWalk ht).val i = t.contourAddresses.idxOf (t.contourAddr i) := by
  rw [toClosedTreeWalk, canonicalTreeWalk_val]
  rcases Nat.lt_or_ge i (2 * n + 1) with hi | hi
  · rw [canonicalWalk_apply _ hi, ofFn_contourAddr ht]
    congr! -- the two sides use different instances of `BEq (List ℕ)`
  · have h0 : t.contourAddr i = t.contourAddr 0 := by
      rw [t.contourAddr_eq_nil_of_le (by omega), contourAddr_zero]
    rw [canonicalWalk_eq_zero _ hi, h0, contourAddr_zero,
      idxOf_contourAddresses_eq_zero_iff.2 rfl]

/-- The closed tree walk of a plane tree has the same label at two times iff the depth-first walk
around the tree is at the same address. -/
@[simp]
theorem toClosedTreeWalk_eq_iff {t : PlaneTree α} (ht : t.size = n + 1) {i j : ℕ} :
    (t.toClosedTreeWalk ht).val i = (t.toClosedTreeWalk ht).val j ↔
      t.contourAddr i = t.contourAddr j := by
  rw [toClosedTreeWalk_apply, toClosedTreeWalk_apply,
    List.idxOf_inj (mem_contourAddresses.2 (contourAddr_mem_vertices t i))]

/-- The depth-first walk around a plane tree makes a step away from the root exactly when it
discovers a vertex. -/
theorem length_contourAddr_add_one_eq_iff {t : PlaneTree α} (ht : t.size = n + 1) {i : ℕ} :
    (t.contourAddr (i + 1)).length = (t.contourAddr i).length + 1 ↔
      (t.toClosedTreeWalk ht).val (i + 1) = i + 1 := by
  have hw := (t.toClosedTreeWalk ht).property.1
  -- The step before the first visit of a vertex starts at its parent.
  have hpar (j : ℕ) : t.contourAddr ((t.toClosedTreeWalk ht).val j - 1) =
      (t.contourAddr j).dropLast := by
    rw [toClosedTreeWalk_apply, contourAddr_idxOf_sub_one (contourAddr_mem_vertices t j)]
  constructor
  · contrapose!
    intro h
    rcases Nat.lt_or_ge i (2 * n) with hi | hi
    · obtain ⟨-, h₂, -⟩ := hw.step_down hi h
      rw [toClosedTreeWalk_eq_iff, hpar] at h₂
      rw [h₂, List.length_dropLast]
      omega
    · simp [t.contourAddr_eq_nil_of_le (i := i + 1) (by omega)]
  · intro h
    have hne : t.contourAddr (i + 1) ≠ [] := fun h0 ↦ by
      rw [toClosedTreeWalk_apply, h0, idxOf_contourAddresses_eq_zero_iff.2 rfl] at h
      omega
    have hdrop := hpar (i + 1)
    rw [h, Nat.add_sub_cancel] at hdrop
    have := List.length_pos_of_ne_nil hne
    rw [hdrop, List.length_dropLast]
    omega

/-- **The depth-first walk crosses each edge exactly twice.** The edge is the one between a vertex
`u` other than the root and its parent `u.dropLast`. -/
theorem card_filter_sym2_contourAddr_eq {t : PlaneTree α} (ht : t.size = n + 1) {u : List ℕ}
    (hu : u ∈ t.vertices) (hne : u ≠ []) :
    #{i : Fin (2 * n) | s(t.contourAddr i, t.contourAddr (i + 1)) = s(u, u.dropLast)} = 2 := by
  obtain ⟨j, hj, h₁, h₂⟩ := exists_contourAddr_eq_and_contourAddr_add_one_eq_dropLast hu hne
  have h := (t.toClosedTreeWalk ht).property.1.card_edge j (by omega)
  simp only [Sym2.eq_iff, toClosedTreeWalk_eq_iff, h₁, h₂] at h
  simpa only [card_filter, Sym2.eq_iff, Fin.sum_univ_eq_sum_range (fun i ↦
    if t.contourAddr i = u ∧ t.contourAddr (i + 1) = u.dropLast ∨
      t.contourAddr i = u.dropLast ∧ t.contourAddr (i + 1) = u then 1 else 0)] using h

/-- For a proper set `A` of vertices, at least `2 * #A` steps of the depth-first walk start or end
in `A`. For the set of all vertices of a tree with `n` edges, there are only `2 * n` steps. -/
theorem two_mul_card_le_card_filter_contourAddr {t : PlaneTree α} (ht : t.size = n + 1)
    {A : Finset (List ℕ)} (hA : A ⊂ t.vertices.toFinset) :
    2 * #A ≤ #{i : Fin (2 * n) | t.contourAddr i ∈ A ∨ t.contourAddr (i + 1) ∈ A} := by
  -- `E` is the set of edges that touch `A`, and `F v` is the set of the two steps that cross `v`.
  let E := {v ∈ t.vertices.toFinset | v ≠ [] ∧ (v ∈ A ∨ v.dropLast ∈ A)}
  let F (v : List ℕ) : Finset (Fin (2 * n)) :=
    {i | s(t.contourAddr i, t.contourAddr (i + 1)) = s(v, v.dropLast)}
  have hF : (E : Set (List ℕ)).PairwiseDisjoint F := fun v _ w _ hvw ↦
    disjoint_filter.2 fun i _ hi hi' ↦ hvw (List.sym2_dropLast_injective (hi.symm.trans hi'))
  have hV : ∀ ⦃u⦄, u ∈ t.vertices.toFinset → ∀ ⦃v⦄, v <+: u → v ∈ t.vertices.toFinset := by
    rintro _ hu v ⟨w, rfl⟩
    exact List.mem_toFinset.2 (mem_vertices_of_append_mem (List.mem_toFinset.1 hu))
  calc 2 * #A ≤ 2 * #E :=
        Nat.mul_le_mul_left 2 (List.card_le_card_filter_mem_or_dropLast_mem hV hA)
    _ = ∑ v ∈ E, #(F v) := by
      rw [mul_comm, sum_const_nat fun v hv ↦ ?_]
      rw [mem_filter, List.mem_toFinset] at hv
      exact card_filter_sym2_contourAddr_eq ht hv.1 hv.2.1
    _ = #(E.biUnion F) := (card_biUnion hF).symm
    _ ≤ _ := card_le_card fun i hi ↦ ?_
  simp only [mem_biUnion, F, E, mem_filter, mem_univ, true_and] at hi ⊢
  obtain ⟨v, ⟨-, -, hv⟩, h⟩ := hi
  rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂]
  exacts [hv, hv.symm]

/-- **The depth-first walk sees every set of vertices at least in its proportion**: in a tree with
`n > 0` edges, the proportion of the `2 * n` steps that start or end in `A` is at least the
proportion of the `n + 1` vertices that are in `A`. For `n = 0` both sides are `0`. -/
theorem card_mul_le_card_filter_contourAddr_mul {t : PlaneTree α} (ht : t.size = n + 1)
    {A : Finset (List ℕ)} (hA : A ⊆ t.vertices.toFinset) :
    #A * (2 * n) ≤
      #{i : Fin (2 * n) | t.contourAddr i ∈ A ∨ t.contourAddr (i + 1) ∈ A} * (n + 1) := by
  rcases hA.eq_or_ssubset with rfl | hA
  · simp [ht, mul_comm]
  · calc #A * (2 * n) = 2 * #A * n := by ring
      _ ≤ _ := Nat.mul_le_mul (two_mul_card_le_card_filter_contourAddr ht hA) n.le_succ

/-- **An unlabelled plane tree is determined by its closed tree walk.** -/
@[simp]
theorem toClosedTreeWalk_inj [Subsingleton α] {t t' : PlaneTree α} (ht : t.size = n + 1)
    (ht' : t'.size = n + 1) : t.toClosedTreeWalk ht = t'.toClosedTreeWalk ht' ↔ t = t' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  -- Both walks go up at the same steps, so the two contours agree.
  have hlen (i : ℕ) (hi : i ≤ 2 * n) :
      (t.contourAddr i).length = (t'.contourAddr i).length := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hup := length_contourAddr_add_one_eq_iff ht (i := i)
      rw [h, ← length_contourAddr_add_one_eq_iff ht'] at hup
      have h₁ := t.length_contourAddr_add_one (i := i) (by omega)
      have h₂ := t'.length_contourAddr_add_one (i := i) (by omega)
      have := ih (by omega)
      omega
  refine contour_injective (List.ext_getElem (by simp [ht, ht']) fun i hi hi' ↦ ?_)
  have := hlen i (by rw [length_contour] at hi; omega)
  rwa [length_contourAddr, length_contourAddr, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ hi'] at this

/-- **Plane trees with `n` edges are the closed tree walks of length `2 * n`**: the walk of a tree
is its depth-first walk, with each vertex labelled by the time of its first visit. -/
noncomputable def equivClosedTreeWalk (n : ℕ) :
    {t : PlaneTree Unit // t.size = n + 1} ≃ ClosedTreeWalk n :=
  .ofBijective (fun t ↦ t.val.toClosedTreeWalk t.property) <|
    Function.Injective.bijective_of_nat_card_le
      (fun t t' h ↦ Subtype.ext ((toClosedTreeWalk_inj t.property t'.property).1 h))
      (by rw [card_closedTreeWalk, card_planeTree_size (by omega), Nat.add_sub_cancel])

/-- The equivalence sends a plane tree to its closed tree walk. -/
@[simp] theorem equivClosedTreeWalk_apply (t : {t : PlaneTree Unit // t.size = n + 1}) :
    equivClosedTreeWalk n t = t.val.toClosedTreeWalk t.property := (rfl)

end TauCeti.PlaneTree
