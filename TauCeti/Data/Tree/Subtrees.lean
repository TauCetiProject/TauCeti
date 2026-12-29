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
* `BinaryTree.inorder_right_getElem_inorderSubtrees_prefix`: the labels of the right subtree of the
  vertex at position `i` come immediately after the position `i`.
* `BinaryTree.add_numNodes_right_getElem_inorderSubtrees_lt_or_le`: a vertex together with its right
  subtree occupies an interval of positions, and two such intervals are disjoint or nested.
* `BinaryTree.getElem_mem_inorderSubtrees_right_getElem`,
  `BinaryTree.getElem_mem_inorderSubtrees_left_getElem`: the vertices immediately before and after a
  subtree in symmetric order are ancestors of it.
* `BinaryTree.isComplete_node`: the recursive description of complete trees.
* `BinaryTree.IsComplete.odd_numNodes`: a nonempty complete tree has an odd number of vertices.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.5, p. 52.
* `BinaryTree.IsComplete` is `IsComplete` in `EnumerativeCombinatorics/Definitions.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, which defines it by recursion as in
  `BinaryTree.isComplete_node`. The consecutive labels of a subtree follow `exists_subtreeAt_eq` in
  `EnumerativeCombinatorics/Permutation/CDIndex/MinMaxTree.lean` there, which finds a subtree by its
  label, and the comparison of two right subtrees corresponds to `rightLabels_laminar` in the same
  file. The vertices next to a subtree correspond to the letters next to the factor in
  `exists_block` in the same file, which is a statement about min-max trees.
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

/-- The labels of a subtree rooted at a vertex are consecutive in the symmetric order of the
tree. -/
theorem inorder_infix_of_mem_inorderSubtrees {s t : BinaryTree α} (hs : s ∈ t.inorderSubtrees) :
    s.inorder <:+: t.inorder := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  obtain ⟨p, q, h, -⟩ := t.exists_inorder_eq_append_inorder_getElem_inorderSubtrees hi
  exact ⟨p, q, h.symm⟩

/-- The label of a vertex and the labels of its right subtree are consecutive in the symmetric order
of the tree. -/
theorem cons_inorder_infix_of_node_mem_inorderSubtrees {a : α} {l r t : BinaryTree α}
    (h : node a l r ∈ t.inorderSubtrees) : a :: r.inorder <:+: t.inorder := by
  have h := inorder_infix_of_mem_inorderSubtrees h
  rw [inorder_node] at h
  exact (List.suffix_append _ _).isInfix.trans h

/-- The labels of the right subtree of the vertex at position `i` come immediately after the
position `i` in the symmetric order of the tree. -/
theorem inorder_right_getElem_inorderSubtrees_prefix (t : BinaryTree α) {i : ℕ}
    (hi : i < t.inorderSubtrees.length) :
    t.inorderSubtrees[i].right.inorder <+: t.inorder.drop (i + 1) := by
  obtain ⟨p, q, h, hp⟩ := t.exists_inorder_eq_append_inorder_getElem_inorderSubtrees hi
  rw [getElem_inorderSubtrees, inorder_node] at h
  generalize t.inorder[i]'(by simpa using hi) = a at h
  have hlen : (p ++ t.inorderSubtrees[i].left.inorder ++ [a]).length = i + 1 := by
    simp only [List.length_append, length_inorder, hp, List.length_singleton]
  have h' : t.inorder = (p ++ t.inorderSubtrees[i].left.inorder ++ [a]) ++
      (t.inorderSubtrees[i].right.inorder ++ q) := by
    rw [h]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [h', ← hlen, List.drop_left]
  exact List.prefix_append _ _

/-- The vertex at position `i` and its right subtree occupy the positions from `i` to
`i + right.numNodes`, and the last of these is a position of the tree. -/
theorem add_numNodes_right_getElem_inorderSubtrees_lt (t : BinaryTree α) {i : ℕ}
    (hi : i < t.inorderSubtrees.length) :
    i + t.inorderSubtrees[i].right.numNodes < t.numNodes := by
  have h := (t.inorder_right_getElem_inorderSubtrees_prefix hi).length_le
  simp only [length_inorder, List.length_drop, length_inorderSubtrees] at h hi
  omega

/-- For positions `i < j`, the vertex at position `j` and its right subtree lie either after the
right subtree of the vertex at position `i` or inside it. -/
theorem add_numNodes_right_getElem_inorderSubtrees_lt_or_le (t : BinaryTree α) {i j : ℕ}
    (hij : i < j) (hj : j < t.inorderSubtrees.length) :
    i + t.inorderSubtrees[i].right.numNodes < j ∨
      j + t.inorderSubtrees[j].right.numNodes ≤ i + t.inorderSubtrees[i].right.numNodes := by
  induction t generalizing i j with
  | nil => simp at hj
  | node a l r hl hr =>
    have hend := (node a l r).add_numNodes_right_getElem_inorderSubtrees_lt hj
    simp only [inorderSubtrees_node] at hj hend ⊢
    rcases lt_trichotomy i l.inorderSubtrees.length with hi | rfl | hi
    · rw [List.getElem_append_left hi]
      rcases lt_or_ge j l.inorderSubtrees.length with hj' | hj'
      · rw [List.getElem_append_left hj']
        exact hl hij hj'
      · have := l.add_numNodes_right_getElem_inorderSubtrees_lt hi
        rw [length_inorderSubtrees] at hj'
        omega
    · -- The right subtree of the root contains everything after the root.
      right
      rw [List.getElem_of_append rfl rfl, right, length_inorderSubtrees]
      simp only [numNodes] at hend
      omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (lt_trans hi hij)
      have hj' : j < r.inorderSubtrees.length := by
        simp only [List.length_append, List.length_cons] at hj
        omega
      rw [List.getElem_append_cons_add_succ _ _ _ rfl hj',
        List.getElem_append_cons_add_succ _ _ _ rfl (by omega)]
      have := hr (i := i) (j := j) (by omega) hj'
      omega

/-- The vertex immediately before a subtree in symmetric order is an ancestor of it: the subtree is
contained in the right subtree of this vertex. The subtree rooted at the vertex at position `i`
begins at the position `i - left.numNodes`. -/
theorem getElem_mem_inorderSubtrees_right_getElem (t : BinaryTree α) {i j : ℕ}
    (hi : i < t.inorderSubtrees.length) (h : j + t.inorderSubtrees[i].left.numNodes + 1 = i) :
    t.inorderSubtrees[i] ∈ (t.inorderSubtrees[j]'(by omega)).right.inorderSubtrees := by
  induction t generalizing i j with
  | nil => simp at hi
  | node a l r hl hr =>
    simp only [inorderSubtrees_node] at hi h ⊢
    rcases lt_trichotomy i l.inorderSubtrees.length with hi' | rfl | hi'
    · simp only [List.getElem_append_left hi'] at h ⊢
      rw [List.getElem_append_left (by omega)]
      exact hl hi' h
    · -- The tree itself begins at the first position.
      rw [List.getElem_of_append rfl rfl, left, length_inorderSubtrees] at h
      omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi'
      have hir : i < r.inorderSubtrees.length := by
        simp only [List.length_append, List.length_cons] at hi
        omega
      simp only [List.getElem_append_cons_add_succ _ _ _ rfl hir] at h ⊢
      -- The left subtree lies in `r`, so it has at most `i` vertices.
      obtain ⟨p, q, -, hp⟩ := r.exists_inorder_eq_append_inorder_getElem_inorderSubtrees hir
      obtain rfl | hj := Nat.eq_or_lt_of_le (show l.inorderSubtrees.length ≤ j by omega)
      · rw [List.getElem_of_append rfl rfl, right]
        exact List.getElem_mem hir
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hj
        rw [List.getElem_append_cons_add_succ _ _ _ rfl (by omega)]
        exact hr hir (by omega)

/-- The vertex immediately after a subtree in symmetric order is an ancestor of it: the subtree is
contained in the left subtree of this vertex. The subtree rooted at the vertex at position `i` ends
at the position `i + right.numNodes`. -/
theorem getElem_mem_inorderSubtrees_left_getElem (t : BinaryTree α) {i j : ℕ}
    (hi : i < t.inorderSubtrees.length) (hj : j < t.inorderSubtrees.length)
    (h : i + t.inorderSubtrees[i].right.numNodes + 1 = j) :
    t.inorderSubtrees[i] ∈ t.inorderSubtrees[j].left.inorderSubtrees := by
  induction t generalizing i j with
  | nil => simp at hi
  | node a l r hl hr =>
    simp only [inorderSubtrees_node] at hi hj h ⊢
    rcases lt_trichotomy i l.inorderSubtrees.length with hi' | rfl | hi'
    · have hend := l.add_numNodes_right_getElem_inorderSubtrees_lt hi'
      rw [← l.length_inorderSubtrees] at hend
      simp only [List.getElem_append_left hi'] at h ⊢
      obtain hj' | rfl := Nat.lt_or_eq_of_le (show j ≤ l.inorderSubtrees.length by omega)
      · rw [List.getElem_append_left hj']
        exact hl hi' hj' h
      · rw [List.getElem_of_append (l₁ := l.inorderSubtrees) rfl rfl, left]
        exact List.getElem_mem hi'
    · -- The tree itself ends at the last position.
      rw [List.getElem_of_append rfl rfl, right, ← length_inorderSubtrees] at h
      simp only [List.length_append, List.length_cons] at hj
      omega
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt hi'
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (show l.inorderSubtrees.length < j by omega)
      simp only [List.length_append, List.length_cons] at hi hj
      have hir : i < r.inorderSubtrees.length := by omega
      have hjr : j < r.inorderSubtrees.length := by omega
      simp only [List.getElem_append_cons_add_succ _ _ _ rfl hir,
        List.getElem_append_cons_add_succ _ _ _ rfl hjr] at h ⊢
      exact hr hir hjr (by omega)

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
