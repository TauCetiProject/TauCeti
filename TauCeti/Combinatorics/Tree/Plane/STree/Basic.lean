/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.LeafCount
import TauCeti.Combinatorics.Tree.Plane.Enumeration

/-!
# Plane trees with prescribed numbers of children

For a set `S` of natural numbers, a plane `S`-tree is a plane tree in which every vertex that is
not a leaf has its number of children in `S`. Leaves are always allowed, so it makes no difference
whether `0 ∈ S`. This file defines plane `S`-trees and shows that their depth-first words are the
forest codes for `1` in which every letter other than `0` is in `S`. The vertices of the tree are
the letters of its word, and the leaves are the letters `0`.

The trees are counted by two parameters, the number `n` of vertices and the number `m` of leaves;
the other `n - m` vertices are the internal ones. For `S = {2}` these are the full binary trees.
There are finitely many of them with `n` vertices. The number of leaves alone does not bound the
number of vertices if `1 ∈ S`: every path is a plane `S`-tree with one leaf. If `1 ∉ S`, a plane
`S`-tree with `m` leaves has fewer than `2 m` vertices.

## Main definitions

* `TauCeti.PlaneTree.IsSTree S`: the predicate on plane trees of being an `S`-tree.
* `TauCeti.PlaneTree.sTrees S n m`: the set of unlabelled plane `S`-trees with `n` vertices and `m`
  leaves.
* `TauCeti.PlaneTree.sCodes S n m`: the set of forest codes for `1` of length `n` with `m` letters
  `0` and all other letters in `S`.

## Main results

* `TauCeti.PlaneTree.IsSTree.size_lt_two_mul_leafCount`: for `1 ∉ S`, a plane `S`-tree with `m`
  leaves has fewer than `2 m` vertices.
* `TauCeti.PlaneTree.finite_sTrees`: there are finitely many unlabelled plane `S`-trees with `n`
  vertices and `m` leaves.
* `TauCeti.PlaneTree.bijOn_degrees_sTrees`: the depth-first word is a bijection from `sTrees S n m`
  onto `sCodes S n m`. Its inverse is the decoder `List.toPlaneForest`
  (`TauCeti.PlaneTree.exists_mem_sTrees_toPlaneForest_eq`).

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd ed., Cambridge University Press (2023),
  Proposition 6.2.1 (i), p. 184.
-/

public section

namespace TauCeti.PlaneTree

variable {α : Type*} {S T : Set ℕ} {n m : ℕ}

/-! ### Plane `S`-trees -/

/-- A plane tree is an `S`-tree if every vertex with children has its number of children in `S`.
Leaves are always allowed, whether or not `0 ∈ S`. -/
def IsSTree (S : Set ℕ) (t : PlaneTree α) : Prop :=
  ∀ k ∈ t.degrees, k = 0 ∨ k ∈ S

/-- A tree is an `S`-tree exactly when every letter of its depth-first word is `0` or in `S`. -/
theorem isSTree_iff {t : PlaneTree α} : t.IsSTree S ↔ ∀ k ∈ t.degrees, k = 0 ∨ k ∈ S := by
  rw [IsSTree]

/-- A tree is an `S`-tree exactly when its root has no children or a number of children in `S`, and
the subtrees of the children are `S`-trees. -/
@[simp] theorem isSTree_node_iff {a : α} {ts : PlaneForest α} :
    (node a ts).IsSTree S ↔ (ts = [] ∨ ts.length ∈ S) ∧ ∀ t ∈ ts, t.IsSTree S := by
  simp only [isSTree_iff, degrees_node, PlaneForest.degrees_eq_flatMap, List.mem_cons,
    List.mem_flatMap, forall_eq_or_imp, List.length_eq_zero_iff]
  grind

@[simp] theorem isSTree_leaf (a : α) : (leaf a).IsSTree S := by
  simp [leaf_def]

theorem IsSTree.mono {t : PlaneTree α} (h : t.IsSTree S) (hST : S ⊆ T) : t.IsSTree T :=
  isSTree_iff.2 fun k hk ↦ (isSTree_iff.1 h k hk).imp_right (@hST k)

/-- Every plane tree is an `S`-tree for the set `S` of all natural numbers. -/
@[simp] theorem isSTree_univ (t : PlaneTree α) : t.IsSTree Set.univ := by
  simp [isSTree_iff]

/-- It makes no difference whether `0 ∈ S`. -/
@[simp] theorem isSTree_insert_zero {t : PlaneTree α} : t.IsSTree (insert 0 S) ↔ t.IsSTree S := by
  simp [isSTree_iff]

/-- If no entry of a list of natural numbers is `1`, its nonzero entries are at least `2`, so their
number is at most half the sum of the list. -/
private theorem two_mul_countP_ne_zero_le_sum {w : List ℕ} (h : ∀ k ∈ w, k ≠ 1) :
    2 * w.countP (· ≠ 0) ≤ w.sum := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.forall_mem_cons] at h
    have := ih h.2
    rw [List.countP_cons, List.sum_cons]
    split_ifs with ha <;> grind

/-- If `1 ∉ S`, so that no vertex of a plane `S`-tree has exactly one child, the tree has fewer
than twice as many vertices as leaves. -/
theorem IsSTree.size_lt_two_mul_leafCount (h1 : 1 ∉ S) {t : PlaneTree α} (ht : t.IsSTree S) :
    t.size < 2 * t.leafCount := by
  -- The letters of the word other than `0` are at least `2`, and they add up to `size - 1`.
  have hle := two_mul_countP_ne_zero_le_sum (w := t.degrees) fun k hk hk1 ↦
    (isSTree_iff.1 ht k hk).elim (by omega) fun hkS ↦ h1 (hk1 ▸ hkS)
  have hsum := t.sum_degrees_add_one
  have hcount := t.countP_ne_zero_degrees_add_leafCount
  omega

/-- The set of unlabelled plane `S`-trees with `n` vertices and `m` leaves. -/
def sTrees (S : Set ℕ) (n m : ℕ) : Set (PlaneTree Unit) :=
  {t | t.IsSTree S ∧ t.size = n ∧ t.leafCount = m}

@[simp] theorem mem_sTrees_iff {t : PlaneTree Unit} :
    t ∈ sTrees S n m ↔ t.IsSTree S ∧ t.size = n ∧ t.leafCount = m := by
  rw [sTrees, Set.mem_ofPred_eq]

/-- Allowing zero as an outdegree leaves the set of trees unchanged. -/
@[simp↓] theorem sTrees_insert_zero (S : Set ℕ) (n m : ℕ) :
    sTrees (insert 0 S) n m = sTrees S n m := by
  ext t
  simp

/-- There are finitely many unlabelled plane `S`-trees with `n` vertices and `m` leaves. -/
theorem finite_sTrees (S : Set ℕ) (n m : ℕ) : (sTrees S n m).Finite := by
  have h : {t : PlaneTree Unit | t.size = n}.Finite := Set.finite_coe_iff.1 (finite_size_eq n)
  exact h.subset fun _ ht ↦ (mem_sTrees_iff.1 ht).2.1

/-- If there is a plane `S`-tree with `n` vertices and `m` leaves, then `1 ≤ m ≤ n`. -/
theorem mem_Icc_of_sTrees_nonempty (h : (sTrees S n m).Nonempty) : m ∈ Set.Icc 1 n := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨-, rfl, rfl⟩ := mem_sTrees_iff.1 ht
  exact ⟨t.leafCount_pos, t.leafCount_le_size⟩

/-! ### The words of plane `S`-trees -/

/-- The set of forest codes for `1` of length `n` with exactly `m` letters `0` and every other
letter in `S`. These are the depth-first words of the plane `S`-trees with `n` vertices and `m`
leaves, see `bijOn_degrees_sTrees`. -/
def sCodes (S : Set ℕ) (n m : ℕ) : Set (List ℕ) :=
  {w | w.IsForestCode 1 ∧ w.length = n ∧ w.count 0 = m ∧ ∀ k ∈ w, k = 0 ∨ k ∈ S}

@[simp] theorem mem_sCodes_iff {w : List ℕ} :
    w ∈ sCodes S n m ↔
      w.IsForestCode 1 ∧ w.length = n ∧ w.count 0 = m ∧ ∀ k ∈ w, k = 0 ∨ k ∈ S := by
  rw [sCodes, Set.mem_ofPred_eq]

/-- An unlabelled tree has its word in `sCodes S n m` exactly when it is an `S`-tree with `n`
vertices and `m` leaves. -/
theorem degrees_mem_sCodes_iff {t : PlaneTree Unit} :
    t.degrees ∈ sCodes S n m ↔ t ∈ sTrees S n m := by
  simp only [mem_sCodes_iff, mem_sTrees_iff, isSTree_iff, leafCount_def, length_degrees,
    t.isForestCode_degrees, true_and]
  tauto

/-- **Words of plane `S`-trees.** The depth-first word is a bijection from the plane `S`-trees with
`n` vertices and `m` leaves onto the forest codes for `1` of length `n` with `m` letters `0` and
every other letter in `S`. -/
theorem bijOn_degrees_sTrees (S : Set ℕ) (n m : ℕ) :
    Set.BijOn degrees (sTrees S n m) (sCodes S n m) := by
  refine ⟨fun t ht ↦ degrees_mem_sCodes_iff.2 ht, degrees_injective.injOn, fun w hw ↦ ?_⟩
  obtain ⟨t, rfl⟩ := range_degrees.ge (mem_sCodes_iff.1 hw).1
  exact ⟨t, degrees_mem_sCodes_iff.1 hw, rfl⟩

/-- The decoder inverts the depth-first word on plane `S`-trees: a word in `sCodes S n m` decodes
to a forest with one tree, which is an `S`-tree with `n` vertices and `m` leaves and has the given
word. -/
theorem exists_mem_sTrees_toPlaneForest_eq {w : List ℕ} (hw : w ∈ sCodes S n m) :
    ∃ t ∈ sTrees S n m, w.toPlaneForest = [t] ∧ t.degrees = w := by
  obtain ⟨t, ht, rfl⟩ := (bijOn_degrees_sTrees S n m).surjOn hw
  refine ⟨t, ht, ?_, rfl⟩
  rw [← PlaneForest.degrees_singleton, PlaneForest.toPlaneForest_degrees]

end TauCeti.PlaneTree
