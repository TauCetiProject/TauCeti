/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Tree.Basic

/-!
# Parents and children in a labeled binary tree

For a labeled binary tree `t`, the relation `t.IsParent a b` holds when a vertex labeled `a` has a
child labeled `b`. It does not record whether the child is a left or a right child. If the labels of
`t` are distinct, this relation is the unordered rooted tree underlying `t`: the root is the only
label without a parent.

## Main definitions

* `BinaryTree.IsParent t a b`: some vertex of `t` labeled `a` has a child labeled `b`.

## Main results

* `BinaryTree.root?_eq_some_iff_forall_not_isParent`: in a tree with distinct labels, the root is
  the only label without a parent.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §1.6.2, pp. 56–57.
* `IsParent` follows `treeEdges` in
  `EnumerativeCombinatorics/Permutation/UnorderedBinaryTree.lean` of
  AxiomMath/EnumerativeCombinatorics by Colin Defant (Apache-2.0), commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa, which is the finite set of
  these pairs. The statements follow `mem_of_mem_treeEdges`, `children_node_root`,
  `children_node_left`, `children_node_right`, `snd_ne_rootLabel` and `exists_mem_treeEdges` there.
-/

public section

namespace BinaryTree

variable {α β : Type*}

/-- `t.IsParent a b` says that some vertex of `t` labeled `a` has a left or a right child labeled
`b`. -/
def IsParent : BinaryTree α → α → α → Prop
  | nil, _, _ => False
  | node c l r, a, b => (a = c ∧ (l.root? = some b ∨ r.root? = some b)) ∨
      l.IsParent a b ∨ r.IsParent a b

@[simp]
theorem not_isParent_nil (a b : α) : ¬ (nil : BinaryTree α).IsParent a b := by
  simp [IsParent]

@[simp]
theorem isParent_node {a b c : α} {l r : BinaryTree α} :
    (node c l r).IsParent a b ↔ (a = c ∧ (l.root? = some b ∨ r.root? = some b)) ∨
      l.IsParent a b ∨ r.IsParent a b := Iff.rfl

/-- A parent is a label of the tree. -/
theorem IsParent.left_mem {t : BinaryTree α} {a b : α} (h : t.IsParent a b) : a ∈ t.inorder := by
  induction t with
  | nil => exact absurd h (not_isParent_nil a b)
  | node c l r hl hr => grind [isParent_node, inorder_node]

/-- A child is a label of the tree. -/
theorem IsParent.right_mem {t : BinaryTree α} {a b : α} (h : t.IsParent a b) : b ∈ t.inorder := by
  induction t with
  | nil => exact absurd h (not_isParent_nil a b)
  | node c l r hl hr => grind [isParent_node, inorder_node, mem_inorder_of_root?_eq_some]

/-- If the root label `a` occurs only once in `node a l r`, then the children of the vertex labeled
`a` are the roots of `l` and `r`. -/
theorem isParent_node_self {a b : α} {l r : BinaryTree α} (hl : a ∉ l.inorder)
    (hr : a ∉ r.inorder) :
    (node a l r).IsParent a b ↔ l.root? = some b ∨ r.root? = some b := by
  grind [isParent_node, IsParent.left_mem]

/-- A label that is neither the root nor in the right subtree has the same children in the tree as
in the left subtree. -/
theorem isParent_node_of_notMem_right {a b c : α} {l r : BinaryTree α} (hac : a ≠ c)
    (ha : a ∉ r.inorder) : (node c l r).IsParent a b ↔ l.IsParent a b := by
  grind [isParent_node, IsParent.left_mem]

/-- A label that is neither the root nor in the left subtree has the same children in the tree as
in the right subtree. -/
theorem isParent_node_of_notMem_left {a b c : α} {l r : BinaryTree α} (hac : a ≠ c)
    (ha : a ∉ l.inorder) : (node c l r).IsParent a b ↔ r.IsParent a b := by
  grind [isParent_node, IsParent.left_mem]

/-- Relabeling along an injective map relabels the pairs of a parent and a child. -/
theorem isParent_map {f : α → β} (hf : f.Injective) {t : BinaryTree α} {a b : α} :
    (t.map f).IsParent (f a) (f b) ↔ t.IsParent a b := by
  induction t with
  | nil => simp [map]
  | node c l r hl hr => simp [map, hl, hr, hf.eq_iff]

/-- In a tree with distinct labels, the root is the only label without a parent. -/
theorem root?_eq_some_iff_forall_not_isParent {t : BinaryTree α} (ht : t.inorder.Nodup) {a : α} :
    t.root? = some a ↔ a ∈ t.inorder ∧ ∀ b, ¬ t.IsParent b a := by
  induction t with
  | nil => simp
  | node c l r ihl ihr =>
    obtain ⟨hl, hr, hcl, hcr, -⟩ := nodup_inorder_node_iff.1 ht
    simp only [root?_node, Option.some_inj, inorder_node, List.mem_append, List.mem_cons,
      isParent_node]
    refine ⟨?_, by grind⟩
    rintro rfl
    grind [IsParent.right_mem, mem_inorder_of_root?_eq_some]

end BinaryTree
