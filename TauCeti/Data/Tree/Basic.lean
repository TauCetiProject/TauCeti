/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Tree.Get

/-!
# The root, the symmetric order, the left children and the leaf depths of a binary tree

The labels of a binary tree can be read in *symmetric order* (or *in-order*): first the left
subtree, then the root, then the right subtree. Reading the root before the subtrees instead gives
the order in which `BinaryTree.traverse` visits the vertices.

## Main definitions

* `BinaryTree.root? t`: the label of the root of `t`, if `t` is not empty.
* `BinaryTree.inorder t`: the list of the labels of `t` in symmetric order.
* `BinaryTree.numLeftChildren t`: the number of vertices of `t` that have a left child.
* `BinaryTree.leafDepths t`: the depths of the leaves of `t`, from left to right.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.5, pp. 51–52.
* The definitions follow `symmOrder` and `numWithLeft` in
  `EnumerativeCombinatorics/Definitions.lean` of AxiomMath/EnumerativeCombinatorics by Colin Defant
  (Apache-2.0), commit 21382f1a5df31de0b713e59fd2bd0f8318cd6bfa. `root?`,
  `root?_map`, `mem_inorder_of_root?_eq_some` and `nodup_inorder_node_iff` follow `rootLabel`,
  `rootLabel_map`, `rootLabel_mem` and `nodup_node_iff` in
  `EnumerativeCombinatorics/Permutation/UnorderedBinaryTree.lean` there, where the empty tree has
  the root label `0`.
-/

public section

namespace BinaryTree

variable {α β : Type*}

/-- The label of the root of a binary tree, or `none` if the tree is empty. This is Mathlib's lookup
`BinaryTree.get` at the position `PosNum.one` of the root. -/
def root? (t : BinaryTree α) : Option α :=
  t.get PosNum.one

theorem root?_def (t : BinaryTree α) : t.root? = t.get PosNum.one := (rfl)

@[simp]
theorem root?_nil : (nil : BinaryTree α).root? = none := (rfl)

@[simp]
theorem root?_node (a : α) (l r : BinaryTree α) : (node a l r).root? = some a := (rfl)

/-- Only the empty tree has no root. -/
@[simp]
theorem root?_eq_none_iff {t : BinaryTree α} : t.root? = none ↔ t = nil := by
  cases t <;> simp

theorem root?_eq_some_iff {t : BinaryTree α} {a : α} :
    t.root? = some a ↔ ∃ l r, t = node a l r := by
  cases t <;> simp

/-- Relabeling a tree relabels its root. -/
@[simp]
theorem root?_map (f : α → β) (t : BinaryTree α) : (t.map f).root? = t.root?.map f := by
  cases t <;> simp [map]

/-- The labels of a binary tree in **symmetric order**: those of the left subtree, then the label of
the root, then those of the right subtree. -/
def inorder : BinaryTree α → List α
  | nil => []
  | node a l r => l.inorder ++ a :: r.inorder

@[simp]
theorem inorder_nil : (nil : BinaryTree α).inorder = [] := (rfl)

@[simp]
theorem inorder_node (a : α) (l r : BinaryTree α) :
    (node a l r).inorder = l.inorder ++ a :: r.inorder := (rfl)

/-- Only the empty tree has no labels. -/
@[simp]
theorem inorder_eq_nil_iff {t : BinaryTree α} : t.inorder = [] ↔ t = nil := by
  cases t <;> simp

/-- The labels of `node a l r` are distinct exactly when those of `l` and of `r` are, `a` is not
among them, and `l` and `r` have no common label. -/
theorem nodup_inorder_node_iff {a : α} {l r : BinaryTree α} :
    (node a l r).inorder.Nodup ↔ l.inorder.Nodup ∧ r.inorder.Nodup ∧ a ∉ l.inorder ∧
      a ∉ r.inorder ∧ l.inorder.Disjoint r.inorder := by
  rw [inorder_node, List.nodup_middle, List.nodup_cons, List.nodup_append', List.mem_append]
  grind

/-- The label of the root is a label of the tree. -/
@[grind →]
theorem mem_inorder_of_root?_eq_some {t : BinaryTree α} {a : α} (h : t.root? = some a) :
    a ∈ t.inorder := by
  obtain ⟨l, r, rfl⟩ := root?_eq_some_iff.1 h
  simp

/-- The symmetric order lists as many labels as the tree has vertices. -/
@[simp]
theorem length_inorder (t : BinaryTree α) : t.inorder.length = t.numNodes := by
  induction t with
  | nil => simp
  | node a l r hl hr => simp [hl, hr, Nat.add_assoc]

/-- Only the empty tree has no vertices. -/
@[simp]
theorem numNodes_eq_zero_iff {t : BinaryTree α} : t.numNodes = 0 ↔ t = nil := by
  rw [← length_inorder, List.length_eq_zero_iff, inorder_eq_nil_iff]

/-- Relabeling a tree relabels its symmetric order. -/
@[simp]
theorem inorder_map (f : α → β) (t : BinaryTree α) : (t.map f).inorder = t.inorder.map f := by
  induction t with
  | nil => simp [map]
  | node a l r hl hr => simp [map, hl, hr]

/-- The number of vertices of a binary tree that have a left child. -/
def numLeftChildren : BinaryTree α → ℕ
  | nil => 0
  | node _ nil r => r.numLeftChildren
  | node _ (node b l₁ l₂) r => (node b l₁ l₂).numLeftChildren + r.numLeftChildren + 1

@[simp]
theorem numLeftChildren_nil : (nil : BinaryTree α).numLeftChildren = 0 := (rfl)

@[simp]
theorem numLeftChildren_node_nil (a : α) (r : BinaryTree α) :
    (node a nil r).numLeftChildren = r.numLeftChildren := by
  rw [numLeftChildren]

/-- If the left subtree is not empty, then the root has a left child. -/
theorem numLeftChildren_node_of_ne_nil (a : α) {l : BinaryTree α} (hl : l ≠ nil)
    (r : BinaryTree α) :
    (node a l r).numLeftChildren = l.numLeftChildren + r.numLeftChildren + 1 := by
  cases l with
  | nil => exact absurd rfl hl
  | node b l₁ l₂ => rw [numLeftChildren]

@[simp]
theorem numLeftChildren_node_node (a b : α) (l₁ l₂ r : BinaryTree α) :
    (node a (node b l₁ l₂) r).numLeftChildren =
      (node b l₁ l₂).numLeftChildren + r.numLeftChildren + 1 :=
  numLeftChildren_node_of_ne_nil a (by simp) r

/-- Relabeling a tree does not change the number of vertices with a left child. -/
@[simp]
theorem numLeftChildren_map (f : α → β) (t : BinaryTree α) :
    (t.map f).numLeftChildren = t.numLeftChildren := by
  induction t with
  | nil => simp [map]
  | node a l r hl hr => cases l <;> simp_all [map]

/-- A tree has more than one vertex exactly when its root has a child. -/
theorem one_lt_numNodes_iff {t : BinaryTree α} :
    1 < t.numNodes ↔ t.left ≠ nil ∨ t.right ≠ nil := by
  rcases t with _ | ⟨_, _ | _, _ | _⟩ <;> grind [numNodes, left, right]

/-- If the root of a tree has a right child whenever it has a left child, then the tree has more
than one vertex exactly when its root has a right child. -/
theorem one_lt_numNodes_iff_right_ne_nil {t : BinaryTree α} (h : t.right = nil → t.left = nil) :
    1 < t.numNodes ↔ t.right ≠ nil :=
  one_lt_numNodes_iff.trans (or_iff_right_of_imp (mt h))

-- `left_map` and `right_map` are not simp lemmas: Mathlib tags the definitions `BinaryTree.left`
-- and `BinaryTree.right` with `@[simp]`, so `simp` unfolds the left-hand sides before they apply.

/-- Relabeling a tree relabels its left subtree. -/
theorem left_map (f : α → β) (t : BinaryTree α) : (t.map f).left = t.left.map f := by
  cases t <;> simp only [map, left]

/-- Relabeling a tree relabels its right subtree. -/
theorem right_map (f : α → β) (t : BinaryTree α) : (t.map f).right = t.right.map f := by
  cases t <;> simp only [map, right]

/-! ### Depths of the leaves -/

/-- The depths of the leaves of a binary tree, from left to right. The only leaf of `nil` has
depth `0`. -/
def leafDepths : BinaryTree α → List ℕ
  | nil => [0]
  | node _ l r => (l.leafDepths ++ r.leafDepths).map (· + 1)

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

end BinaryTree
