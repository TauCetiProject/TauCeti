/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Tree.DyadicIntervals
public import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring

/-!
# Expanding a leaf of a binary tree

Replacing a leaf of a binary tree by a node with two leaves is the elementary refinement step for
the dyadic subdivisions of `[0, 1]` that binary trees describe: it bisects one interval of the
subdivision and keeps the others. Every tree is reached from the one-leaf tree by such steps, and
any two trees have a common iterated expansion, for instance a large perfect tree.

Expanding corresponding leaves of two trees with the same number of leaves does not change the
piecewise linear map that carries the intervals of the first tree onto those of the second. This is
why pairs of trees describe elements of Thompson's group `F` only up to expansion.

## Main definitions

* `BinaryTree.expandLeaf T i`: the tree `T` with its `i`-th leaf replaced by `nil △ nil`.
* `BinaryTree.IsLeafExpansion S T`: the tree `T` is obtained from `S` by expanding one leaf.
* `BinaryTree.leafDepths T`: the depths of the leaves of `T`, from left to right.

## Main results

* `BinaryTree.leafIntervals_expandLeaf`, `BinaryTree.dyadicIntervals_expandLeaf`: expanding a leaf
  bisects its interval.
* `BinaryTree.exists_expandLeaf_eq`: if two consecutive intervals of a tree are the halves of a
  standard dyadic interval, then the tree is an expansion of another tree.
* `BinaryTree.reflTransGen_isLeafExpansion_perfect`: a tree of height at most `n` has the perfect
  tree of height `n` as an iterated expansion.
* `BinaryTree.map_sub_dyadicIntervals`: the interval of a leaf of depth `d` has length `1 / 2 ^ d`.

## References

* J. W. Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*,
  Enseign. Math. 42 (1996), 215–256, §2.
* M. Clay and D. Margalit (eds.), *Office Hours with a Geometric Group Theorist*, Princeton
  University Press (2017), Office Hour 16 (S. Cleary, *Thompson's group*), §16.2.
-/

public section

open Real

namespace BinaryTree

/-! ### Expanding a leaf -/

/-- The tree `T` with its `i`-th leaf, counted from `0` on the left, replaced by a node with two
leaves. If `T` has at most `i` leaves, the last leaf is replaced. -/
def expandLeaf : BinaryTree Unit → ℕ → BinaryTree Unit
  | nil, _ => nil △ nil
  | node _ l r, i =>
    if i < l.numLeaves then l.expandLeaf i △ r else l △ r.expandLeaf (i - l.numLeaves)

@[simp]
theorem expandLeaf_nil (i : ℕ) : nil.expandLeaf i = nil △ nil := by
  rw [expandLeaf]

theorem expandLeaf_node_of_lt {l : BinaryTree Unit} (r : BinaryTree Unit) {i : ℕ}
    (hi : i < l.numLeaves) : (l △ r).expandLeaf i = l.expandLeaf i △ r := by
  rw [expandLeaf, ite_eq_left hi]

@[simp]
theorem expandLeaf_node_numLeaves_add (l r : BinaryTree Unit) (i : ℕ) :
    (l △ r).expandLeaf (l.numLeaves + i) = l △ r.expandLeaf i := by
  rw [expandLeaf, ite_eq_right (by omega), Nat.add_sub_cancel_left]

@[simp]
theorem numLeaves_expandLeaf (T : BinaryTree Unit) (i : ℕ) :
    (T.expandLeaf i).numLeaves = T.numLeaves + 1 := by
  induction T generalizing i with
  | nil => simp
  | node _ l r hl hr =>
    rw [expandLeaf]
    split_ifs
    · simp only [numLeaves, hl]
      omega
    · simp only [numLeaves, hr]
      omega

/-- Expanding a leaf bisects its interval and keeps the other ones. -/
theorem leafIntervals_expandLeaf {T : BinaryTree Unit} {a b : ℝ} {P Q : List (ℝ × ℝ)} {I : ℝ × ℝ}
    (h : T.leafIntervals a b = P ++ I :: Q) :
    (T.expandLeaf P.length).leafIntervals a b =
      P ++ (I.1, (I.1 + I.2) / 2) :: ((I.1 + I.2) / 2, I.2) :: Q := by
  induction T generalizing a b P Q with
  | nil =>
    rw [leafIntervals_nil, eq_comm, List.append_eq_singleton_iff] at h
    obtain ⟨rfl, h⟩ | ⟨_, h⟩ := h
    · obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h
      simp
    · simp at h
  | node _ l r hl hr =>
    rw [leafIntervals_node, List.append_eq_append_iff] at h
    obtain ⟨P', rfl, h⟩ | ⟨P', h, h'⟩ := h
    · rw [List.length_append, length_leafIntervals, expandLeaf_node_numLeaves_add,
        leafIntervals_node, hr h, List.append_assoc]
    · cases P' with
      | nil =>
        rw [List.append_nil] at h
        rw [List.nil_append] at h'
        have := hr (P := []) h'.symm
        rw [← h, length_leafIntervals, ← Nat.add_zero l.numLeaves, expandLeaf_node_numLeaves_add,
          leafIntervals_node]
        simpa using this
      | cons J P' =>
        obtain ⟨rfl, rfl⟩ := List.cons_eq_cons.1 h'
        have hlt : P.length < l.numLeaves := by
          rw [← length_leafIntervals l a ((a + b) / 2), h]
          simp
        rw [expandLeaf_node_of_lt r hlt, leafIntervals_node, hl h]
        simp

/-- Expanding a leaf bisects its interval in the subdivision of `[0, 1]`. -/
theorem dyadicIntervals_expandLeaf {T : BinaryTree Unit} {P Q : List (ℝ × ℝ)} {I : ℝ × ℝ}
    (h : T.dyadicIntervals = P ++ I :: Q) :
    (T.expandLeaf P.length).dyadicIntervals =
      P ++ (I.1, (I.1 + I.2) / 2) :: ((I.1 + I.2) / 2, I.2) :: Q := by
  rw [dyadicIntervals_def] at h ⊢
  exact leafIntervals_expandLeaf h

/-- If two consecutive intervals of a tree are the halves of a standard dyadic interval `[a, b]`,
then the tree is obtained by expanding a leaf with interval `[a, b]`. -/
theorem exists_expandLeaf_eq {T : BinaryTree Unit} {P Q : List (ℝ × ℝ)} {a b : ℝ}
    (hab : IsDyadicInterval a b)
    (h : T.dyadicIntervals = P ++ (a, (a + b) / 2) :: ((a + b) / 2, b) :: Q) :
    ∃ S : BinaryTree Unit, S.dyadicIntervals = P ++ (a, b) :: Q ∧ S.expandLeaf P.length = T := by
  have hT := T.isDyadicSubdivision_dyadicIntervals
  rw [h, List.isDyadicSubdivision_append] at hT
  obtain ⟨c, hP, hQ⟩ := hT
  simp only [List.isDyadicSubdivision_cons] at hQ
  obtain ⟨S, hS⟩ := List.isDyadicSubdivision_zero_one_iff.1
    (hP.append (M := (a, b) :: Q) (by simpa [hab] using ⟨hQ.1, hQ.2.2.2.2⟩))
  exact ⟨S, hS, dyadicIntervals_injective (by rw [dyadicIntervals_expandLeaf hS, h])⟩

/-! ### Iterated expansions -/

/-- `T` is a *leaf expansion* of `S` if it is obtained by replacing one leaf of `S` by a node with
two leaves. -/
def IsLeafExpansion (S T : BinaryTree Unit) : Prop :=
  ∃ i < S.numLeaves, S.expandLeaf i = T

theorem isLeafExpansion_iff {S T : BinaryTree Unit} :
    S.IsLeafExpansion T ↔ ∃ i < S.numLeaves, S.expandLeaf i = T :=
  Iff.rfl

theorem isLeafExpansion_expandLeaf {S : BinaryTree Unit} {i : ℕ} (hi : i < S.numLeaves) :
    S.IsLeafExpansion (S.expandLeaf i) :=
  ⟨i, hi, rfl⟩

namespace IsLeafExpansion

variable {S T : BinaryTree Unit}

theorem numLeaves_eq (h : S.IsLeafExpansion T) : T.numLeaves = S.numLeaves + 1 := by
  obtain ⟨i, -, rfl⟩ := h
  exact numLeaves_expandLeaf S i

/-- A leaf expansion of the left subtree is a leaf expansion of the tree. -/
theorem node_left (h : S.IsLeafExpansion T) (r : BinaryTree Unit) :
    (S △ r).IsLeafExpansion (T △ r) := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨i, by simp only [numLeaves]; omega, expandLeaf_node_of_lt r hi⟩

/-- A leaf expansion of the right subtree is a leaf expansion of the tree. -/
theorem node_right (h : S.IsLeafExpansion T) (l : BinaryTree Unit) :
    (l △ S).IsLeafExpansion (l △ T) := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ⟨l.numLeaves + i, by simp only [numLeaves]; omega, expandLeaf_node_numLeaves_add l S i⟩

end IsLeafExpansion

open Relation

/-- Iterated expansions of the two subtrees give an iterated expansion of the tree. -/
theorem reflTransGen_isLeafExpansion_node {l l' r r' : BinaryTree Unit}
    (hl : ReflTransGen IsLeafExpansion l l') (hr : ReflTransGen IsLeafExpansion r r') :
    ReflTransGen IsLeafExpansion (l △ r) (l' △ r') :=
  (hl.lift (· △ r) fun _ _ h ↦ h.node_left r).trans
    (hr.lift (l' △ ·) fun _ _ h ↦ h.node_right l')

/-- Every tree is an iterated expansion of the tree with one leaf. -/
theorem reflTransGen_isLeafExpansion_nil (T : BinaryTree Unit) :
    ReflTransGen IsLeafExpansion nil T := by
  induction T with
  | nil => exact .refl
  | node _ l r hl hr =>
    exact .head ⟨0, by simp, expandLeaf_nil 0⟩ (reflTransGen_isLeafExpansion_node hl hr)

/-- A tree of height at most `n` has the perfect tree of height `n` as an iterated expansion. -/
theorem reflTransGen_isLeafExpansion_perfect {T : BinaryTree Unit} {n : ℕ} (h : T.height ≤ n) :
    ReflTransGen IsLeafExpansion T (perfect n) := by
  induction T generalizing n with
  | nil => exact reflTransGen_isLeafExpansion_nil _
  | node _ l r hl hr =>
    obtain _ | n := n
    · simp [height] at h
    · simp only [height, Nat.add_le_add_iff_right, max_le_iff] at h
      rw [perfect_succ]
      exact reflTransGen_isLeafExpansion_node (hl h.1) (hr h.2)

/-! ### Depths of the leaves -/

/-- The depths of the leaves of a binary tree, from left to right. The only leaf of `nil` has
depth `0`. -/
def leafDepths {α : Type*} : BinaryTree α → List ℕ
  | nil => [0]
  | node _ l r => (l.leafDepths ++ r.leafDepths).map (· + 1)

section leafDepths

variable {α : Type*}

@[simp]
theorem leafDepths_nil : (nil : BinaryTree α).leafDepths = [0] := by
  rw [leafDepths]

@[simp]
theorem leafDepths_node (v : α) (l r : BinaryTree α) :
    (node v l r).leafDepths = (l.leafDepths ++ r.leafDepths).map (· + 1) := by
  rw [leafDepths]

@[simp]
theorem length_leafDepths (T : BinaryTree α) : T.leafDepths.length = T.numLeaves := by
  induction T <;> simp [*]

/-- When the root has the interval `[a, b]`, a leaf of depth `d` has an interval of length
`(b - a) / 2 ^ d`. -/
theorem map_sub_leafIntervals (T : BinaryTree α) (a b : ℝ) :
    (T.leafIntervals a b).map (fun I ↦ I.2 - I.1) =
      T.leafDepths.map fun d ↦ (b - a) / 2 ^ d := by
  induction T generalizing a b with
  | nil => simp
  | node v l r hl hr =>
    rw [leafIntervals_node, List.map_append, hl, hr, leafDepths_node, List.map_map,
      List.map_append]
    congr 1 <;> refine List.map_congr_left fun d _ ↦ ?_ <;>
      simp only [Function.comp_apply, pow_succ] <;> ring

/-- A leaf of depth `d` has an interval of length `1 / 2 ^ d` in the subdivision of `[0, 1]`. -/
theorem map_sub_dyadicIntervals (T : BinaryTree α) :
    T.dyadicIntervals.map (fun I ↦ I.2 - I.1) = T.leafDepths.map fun d ↦ 1 / 2 ^ d := by
  rw [dyadicIntervals_def, map_sub_leafIntervals, sub_zero]

end leafDepths

end BinaryTree
