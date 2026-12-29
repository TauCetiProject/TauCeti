/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.STree.Bracketing
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-!
# Binary trees as plane `{2}`-trees

Mathlib's binary trees `BinaryTree Unit` have an empty tree `nil` and trees `node () l r` with a
left and a right subtree. Reading `nil` as a leaf and `node () l r` as a vertex with the two
children `l` and `r`, in this order, turns a binary tree into a plane tree in which every vertex
has `0` or `2` children, that is, a plane `{2}`-tree. The internal nodes of the binary tree are the
vertices with two children and its empty subtrees are the leaves, so a binary tree with `n` internal
nodes gives a plane tree with `n + 1` leaves and `2n + 1` vertices. The map forgets the labels, so
it is defined for binary trees `BinaryTree α` with labels in any type, but only on `BinaryTree Unit`
is it injective.

This is a bijection, so the plane `{2}`-trees with `2n + 1` vertices and `n + 1` leaves are counted
by the Catalan number `catalan n`, and through bracketings the binary trees with `n` internal nodes
correspond to the bracketings of `n + 1` letters `x` by `n` pairs of parentheses, each enclosing two
factors.

A binary tree is not the same as a plane tree with at most two children at each vertex: a left and
a right only child are different in a binary tree. Here the missing child becomes a leaf.

## Main definitions

* `BinaryTree.toPlaneTree`: the plane tree of a binary tree.

## Main results

* `BinaryTree.toPlaneTree_injective`, `BinaryTree.range_toPlaneTree`: a plane tree comes from a
  binary tree exactly when it is a `{2}`-tree, and then from only one.
* `BinaryTree.bijOn_toPlaneTree`: the plane tree of a binary tree is a bijection from the binary
  trees with `n` internal nodes onto the plane `{2}`-trees with `2n + 1` vertices and `n + 1`
  leaves.
* `BinaryTree.bijOn_bracketing_toPlaneTree`: the bracketing of the plane tree is a bijection from
  the binary trees with `n` internal nodes onto the `{2}`-bracketings with `n + 1` letters `x` and
  `n` letters `(`.
* `TauCeti.PlaneTree.ncard_sTrees_two`: there are `catalan n` plane `{2}`-trees with `2n + 1`
  vertices and `n + 1` leaves.

## References

* R. P. Stanley, *Catalan Numbers*, Cambridge University Press (2015), Theorem 1.5.1 (ii), (v),
  p. 8.
* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press (1999),
  Corollary 6.2.3, p. 173.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge University Press (2009),
  Example I.13, p. 67.
-/

public section

open TauCeti TauCeti.PlaneTree TauCeti.BracketLetter

namespace BinaryTree

/-- The plane tree of a binary tree: the empty binary tree is a leaf, and a binary tree with a root
and the subtrees `l` and `r` is a root with two children, whose subtrees are those of `l` and `r`
in this order. -/
def toPlaneTree {α : Type*} : BinaryTree α → PlaneTree Unit
  | nil => leaf ()
  | node _ l r => .node () [l.toPlaneTree, r.toPlaneTree]

@[simp] theorem toPlaneTree_nil {α : Type*} : (nil : BinaryTree α).toPlaneTree = leaf () := by
  rw [toPlaneTree]

@[simp] theorem toPlaneTree_node {α : Type*} (a : α) (l r : BinaryTree α) :
    (node a l r).toPlaneTree = .node () [l.toPlaneTree, r.toPlaneTree] := by
  rw [toPlaneTree]

/-- The plane tree of a binary tree with `n` internal nodes has `2n + 1` vertices. -/
@[simp] theorem size_toPlaneTree {α : Type*} (t : BinaryTree α) :
    t.toPlaneTree.size = 2 * t.numNodes + 1 := by
  induction t with
  | nil => simp
  | node a l r hl hr => simp [hl, hr]; omega

/-- The leaves of the plane tree of a binary tree are the empty subtrees of the binary tree. -/
@[simp] theorem leafCount_toPlaneTree {α : Type*} (t : BinaryTree α) :
    t.toPlaneTree.leafCount = t.numLeaves := by
  induction t with
  | nil => simp
  | node a l r hl hr => simp [hl, hr]

/-- The plane tree of a binary tree is a `{2}`-tree. -/
@[simp] theorem isSTree_toPlaneTree {α : Type*} (t : BinaryTree α) : t.toPlaneTree.IsSTree {2} := by
  induction t with
  | nil => simp
  | node a l r hl hr => simp [hl, hr]

/-- A binary tree with unlabelled nodes is determined by its plane tree. -/
theorem toPlaneTree_injective : Function.Injective (toPlaneTree : BinaryTree Unit → _) := by
  intro s
  induction s with
  | nil => rintro (_ | ⟨_, _, _⟩) h <;> simp [leaf_def] at h ⊢
  | node a l r hl hr =>
    rintro (_ | ⟨b, l', r'⟩) h
    · simp [leaf_def] at h
    · simp only [toPlaneTree_node, PlaneTree.node.injEq, List.cons.injEq, and_true,
        true_and] at h
      rw [hl h.1, hr h.2]

/-- Two binary trees with unlabelled nodes have the same plane tree only if they are equal. -/
@[simp] theorem toPlaneTree_inj {s t : BinaryTree Unit} : s.toPlaneTree = t.toPlaneTree ↔ s = t :=
  toPlaneTree_injective.eq_iff

/-- The plane trees of binary trees are the plane `{2}`-trees. -/
theorem range_toPlaneTree :
    Set.range (toPlaneTree : BinaryTree Unit → _) = {t | t.IsSTree {2}} := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 isSTree_toPlaneTree) fun t ht ↦ ?_
  induction t with
  | step a ts ih =>
    obtain ⟨hts, hsub⟩ := isSTree_node_iff.1 ht
    rcases hts with rfl | hts
    · exact ⟨nil, by simp [leaf_def]⟩
    · obtain ⟨u, v, rfl⟩ := List.length_eq_two.1 hts
      obtain ⟨l, hl⟩ := ih u (by simp) (hsub u (by simp))
      obtain ⟨r, hr⟩ := ih v (by simp) (hsub v (by simp))
      exact ⟨node () l r, by simp [hl, hr]⟩

/-- **Binary trees as plane `{2}`-trees.** The plane tree of a binary tree is a bijection from the
binary trees with `n` internal nodes onto the plane `{2}`-trees with `2n + 1` vertices and `n + 1`
leaves. -/
theorem bijOn_toPlaneTree (n : ℕ) :
    Set.BijOn (toPlaneTree : BinaryTree Unit → _) {t | t.numNodes = n}
      (sTrees {2} (2 * n + 1) (n + 1)) := by
  refine ⟨fun t ht ↦ ?_, toPlaneTree_injective.injOn, fun t ht ↦ ?_⟩
  · simp [ht.out, numLeaves_eq_numNodes_succ]
  · obtain ⟨hS, hn, -⟩ := mem_sTrees_iff.1 ht
    obtain ⟨s, rfl⟩ := range_toPlaneTree.ge hS
    exact ⟨s, by simpa using hn, rfl⟩

/-- **Binary trees as bracketings.** The bracketing of the plane tree of a binary tree is a
bijection from the binary trees with `n` internal nodes onto the `{2}`-bracketings with `n + 1`
letters `x` and `n` letters `(`. -/
theorem bijOn_bracketing_toPlaneTree (n : ℕ) :
    Set.BijOn (fun t : BinaryTree Unit ↦ t.toPlaneTree.bracketing) {t | t.numNodes = n}
      {w | IsSBracketing {2} w ∧ w.count x = n + 1 ∧ w.count lp = n} := by
  have hset : {w | IsSBracketing {2} w ∧ w.count x = n + 1 ∧ w.count lp = n} =
      {w | IsSBracketing {2} w ∧ w.count x = n + 1 ∧ w.count lp + (n + 1) = 2 * n + 1} := by
    ext w
    exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ by omega
  rw [hset]
  exact (bijOn_bracketing_sTrees {2} (2 * n + 1) (n + 1)).comp (bijOn_toPlaneTree n)

end BinaryTree

namespace TauCeti.PlaneTree

/-- There are `catalan n` plane `{2}`-trees with `2n + 1` vertices and `n + 1` leaves. -/
theorem ncard_sTrees_two (n : ℕ) : (sTrees {2} (2 * n + 1) (n + 1)).ncard = catalan n := by
  rw [← (BinaryTree.bijOn_toPlaneTree n).ncard_eq, ← BinaryTree.coe_treesOfNumNodesEq,
    Set.ncard_coe_finset, BinaryTree.treesOfNumNodesEq_card_eq_catalan]

end TauCeti.PlaneTree
