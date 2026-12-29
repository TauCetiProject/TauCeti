/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Tree.Basic
public import Mathlib.Algebra.Ring.Parity
import TauCeti.Data.List.AppendCons

/-!
# The vertices of a binary tree as subtrees, and complete binary trees

Labels of a binary tree may repeat, so a label does not always determine a vertex. A vertex is
determined by its position in the symmetric order. Listing, in this order, the subtrees that consist
of a vertex and everything below it gives access to the children of the vertex at each position: the
subtree at position `i` has the `i`-th label of the symmetric order at its root, and its left and
right subtrees tell which children the vertex has.

A binary tree is *complete* when every vertex has no child or two children. A nonempty complete
tree has an odd number of vertices.

## Main definitions

* `BinaryTree.inorderSubtrees t`: the subtrees of `t` rooted at the vertices of `t`, in symmetric
  order.
* `BinaryTree.IsComplete t`: every vertex of `t` has no child or two children.

## Main results

* `BinaryTree.getElem_inorderSubtrees`: the root of the `i`-th subtree is the `i`-th label in
  symmetric order.
* `BinaryTree.exists_inorder_eq_append_inorder_getElem_inorderSubtrees`: the labels of the `i`-th
  subtree are consecutive in symmetric order.
* `BinaryTree.isComplete_node`: the recursive description of complete trees.
* `BinaryTree.IsComplete.odd_numNodes`: a nonempty complete tree has an odd number of vertices.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.5, p. 52.
* `BinaryTree.IsComplete` is `IsComplete` in `EnumerativeCombinatorics/Definitions.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, which defines it by recursion as in
  `BinaryTree.isComplete_node`. The consecutive labels of a subtree follow `exists_subtreeAt_eq` in
  `EnumerativeCombinatorics/Permutation/CDIndex/MinMaxTree.lean` there, which finds a subtree by its
  label.
-/

public section

namespace BinaryTree

variable {α β : Type*}

/-- The subtrees of a binary tree rooted at its vertices, listed in the symmetric order of their
roots. -/
def inorderSubtrees : BinaryTree α → List (BinaryTree α)
  | nil => []
  | node a l r => l.inorderSubtrees ++ node a l r :: r.inorderSubtrees

@[simp]
theorem inorderSubtrees_nil : (nil : BinaryTree α).inorderSubtrees = [] := (rfl)

@[simp]
theorem inorderSubtrees_node (a : α) (l r : BinaryTree α) :
    (node a l r).inorderSubtrees = l.inorderSubtrees ++ node a l r :: r.inorderSubtrees := (rfl)

/-- Only the empty tree has no vertices. -/
@[simp]
theorem inorderSubtrees_eq_nil_iff {t : BinaryTree α} : t.inorderSubtrees = [] ↔ t = nil := by
  cases t <;> simp

/-- There is one subtree for each vertex. -/
@[simp]
theorem length_inorderSubtrees (t : BinaryTree α) : t.inorderSubtrees.length = t.numNodes := by
  induction t with
  | nil => simp
  | node a l r hl hr => simp [hl, hr, Nat.add_assoc]

/-- The subtree at position `i` is rooted at the vertex at position `i` of the symmetric order. -/
theorem getElem_inorderSubtrees (t : BinaryTree α) {i : ℕ} (hi : i < t.inorderSubtrees.length) :
    t.inorderSubtrees[i] = node (t.inorder[i]'(by simpa using hi))
      t.inorderSubtrees[i].left t.inorderSubtrees[i].right := by
  induction t generalizing i with
  | nil => simp at hi
  | node a l r hl hr =>
    simp only [inorderSubtrees_node, inorder_node, List.getElem_append, length_inorderSubtrees,
      length_inorder]
    grind [left, right, length_inorderSubtrees]

/-- The labels of the subtree rooted at the vertex at position `i` are consecutive in the symmetric
order of the tree, and those of its left subtree come immediately before the position `i`. -/
theorem exists_inorder_eq_append_inorder_getElem_inorderSubtrees (t : BinaryTree α) {i : ℕ}
    (hi : i < t.inorderSubtrees.length) :
    ∃ p q, t.inorder = p ++ t.inorderSubtrees[i].inorder ++ q ∧
      p.length + t.inorderSubtrees[i].left.numNodes = i := by
  induction t generalizing i with
  | nil => simp at hi
  | node a l r hl hr =>
    simp only [inorderSubtrees_node, inorder_node]
    rcases lt_trichotomy i l.inorderSubtrees.length with h | rfl | h
    · obtain ⟨p, q, h₁, h₂⟩ := hl h
      rw [List.getElem_append_left h]
      exact ⟨p, q ++ a :: r.inorder, by rw [h₁]; simp, h₂⟩
    · exact ⟨[], [], by simp⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
      have hk : k < r.inorderSubtrees.length := by
        simp only [List.length_append, List.length_cons, inorderSubtrees_node] at hi
        omega
      obtain ⟨p, q, h₁, h₂⟩ := hr hk
      rw [List.getElem_append_cons_add_succ _ _ _ rfl hk]
      refine ⟨l.inorder ++ a :: p, q, by rw [h₁]; simp, ?_⟩
      simp only [List.length_append, List.length_cons, length_inorder, length_inorderSubtrees]
      omega

/-- The subtrees rooted at the vertices are not empty. -/
@[simp]
theorem nil_notMem_inorderSubtrees (t : BinaryTree α) : nil ∉ t.inorderSubtrees := by
  induction t with
  | nil => simp
  | node a l r hl hr => simp [hl, hr]

/-- Relabeling a tree relabels the subtrees rooted at its vertices. -/
@[simp]
theorem inorderSubtrees_map (f : α → β) (t : BinaryTree α) :
    (t.map f).inorderSubtrees = t.inorderSubtrees.map (map f) := by
  induction t with
  | nil => simp [map]
  | node a l r hl hr => simp [map, hl, hr]

/-- A binary tree is **complete** when every vertex has no child or two children. The empty tree is
complete. -/
def IsComplete (t : BinaryTree α) : Prop :=
  ∀ s ∈ t.inorderSubtrees, s.left = nil ↔ s.right = nil

/-- A tree is complete when each of its vertices has a left child exactly when it has a right
child. -/
theorem isComplete_def {t : BinaryTree α} :
    t.IsComplete ↔ ∀ s ∈ t.inorderSubtrees, s.left = nil ↔ s.right = nil := Iff.rfl

-- Emptiness of a subtree is tested on its list of labels, so labels are never compared.
/-- Completeness is decidable for labels of any type. -/
instance (t : BinaryTree α) : Decidable t.IsComplete :=
  decidable_of_iff (∀ s ∈ t.inorderSubtrees, s.left.inorder = [] ↔ s.right.inorder = [])
    (by simp [isComplete_def])

@[simp]
theorem isComplete_nil : (nil : BinaryTree α).IsComplete := by
  simp [isComplete_def]

/-- A nonempty tree is complete exactly when both subtrees of its root are complete and either both
or none of them are empty. -/
@[simp]
theorem isComplete_node {a : α} {l r : BinaryTree α} :
    (node a l r).IsComplete ↔ (l = nil ↔ r = nil) ∧ l.IsComplete ∧ r.IsComplete := by
  simp only [isComplete_def, inorderSubtrees_node, List.forall_mem_append, List.forall_mem_cons,
    left, right]
  tauto

/-- Relabeling a tree does not change whether it is complete. -/
@[simp]
theorem isComplete_map {f : α → β} {t : BinaryTree α} : (t.map f).IsComplete ↔ t.IsComplete := by
  induction t with
  | nil => simp [map]
  | node a l r hl hr => cases l <;> cases r <;> simp_all [map]

/-- A nonempty complete binary tree has an odd number of vertices. -/
theorem IsComplete.odd_numNodes {t : BinaryTree α} (ht : t.IsComplete) (hne : t ≠ nil) :
    Odd t.numNodes := by
  induction t with
  | nil => exact absurd rfl hne
  | node a l r hl hr =>
    obtain ⟨h, h₁, h₂⟩ := isComplete_node.1 ht
    by_cases hlr : l = nil
    · simp [hlr, h.1 hlr]
    · rw [numNodes]
      exact ((hl h₁ hlr).add_odd (hr h₂ (mt h.2 hlr))).add_one

end BinaryTree
