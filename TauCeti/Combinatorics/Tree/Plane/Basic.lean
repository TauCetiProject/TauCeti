/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.Group.Nat

/-!
# Labelled plane trees

`TauCeti.PlaneTree` is the type of finite rooted trees with labelled nodes and ordered children.
Its `label` and `children` determine the tree. The recursor `TauCeti.PlaneTree.rec'` supports
definitions and proofs from results on the children, `TauCeti.PlaneTree.size` counts nodes, and
`TauCeti.PlaneTree.labels` lists the labels of all nodes. `TauCeti.PlaneTree.leaf` is the tree
with one node, and a `TauCeti.PlaneForest` is an ordered list of plane trees, whose
`TauCeti.PlaneForest.size` is the total number of nodes. The equivalence
`TauCeti.PlaneForest.singletonEquiv` identifies the plane trees `t` such that `P [t]` with the
forests of one tree which satisfy `P`.

These trees are the objects of the plane-tree form of Kruskal’s theorem, where a well-quasi-order
on labels induces a well-quasi-order on trees under homeomorphic embedding. The recursor and
the strict decrease of size from parent to child provide two ways to reason inductively.
-/

public section

namespace TauCeti

/-- A finite rooted plane tree labelled by `α`. The children of a `node` are ordered by their
positions in its list; a leaf has an empty list of children. -/
inductive PlaneTree (α : Type*) where
  | node (label : α) (children : List (PlaneTree α))

namespace PlaneTree

variable {α : Type*}

/-- The label of the root of a plane tree. -/
def label : PlaneTree α → α
  | node a _ => a

/-- The ordered list of subtrees rooted at the children of the root. -/
def children : PlaneTree α → List (PlaneTree α)
  | node _ ts => ts

/-- The root label of a tree built with `node` is its given label. -/
@[simp] theorem label_node (a : α) (ts : List (PlaneTree α)) : (node a ts).label = a := by
  rw [label]

/-- The children of a tree built with `node` are its given child list. -/
@[simp] theorem children_node (a : α) (ts : List (PlaneTree α)) : (node a ts).children = ts := by
  rw [children]

/-- A plane tree is reconstructed from its root label and its ordered child list. -/
@[simp] theorem node_label_children (t : PlaneTree α) : node t.label t.children = t := by
  cases t
  rfl

/-- Two plane trees agree if their root labels and ordered child lists agree. -/
@[ext] theorem ext {s t : PlaneTree α} (hl : s.label = t.label)
    (hc : s.children = t.children) : s = t := by
  rw [← node_label_children s, ← node_label_children t, hl, hc]

/-- The plane tree with one node, labelled `a`. -/
def leaf (a : α) : PlaneTree α := node a []

theorem leaf_def (a : α) : leaf a = node a [] := (rfl)

@[simp] theorem label_leaf (a : α) : (leaf a).label = a := by
  simp [leaf]

@[simp] theorem children_leaf (a : α) : (leaf a).children = [] := by
  simp [leaf]

/-- The number of nodes of a `PlaneTree`, counting its root. -/
def size : PlaneTree α → ℕ
  | node _ ts => 1 + (ts.map fun t ↦ size t).sum

/-- The size of a `node` is one plus the sum of the sizes of its children. -/
@[simp] theorem size_node (a : α) (ts : List (PlaneTree α)) :
    (node a ts).size = 1 + (ts.map size).sum := by
  rw [size]

@[simp] theorem size_leaf (a : α) : (leaf a).size = 1 := by
  simp [leaf]

/-- The size of a plane tree is positive since it counts at least the root. -/
theorem size_pos (t : PlaneTree α) : 0 < t.size := by
  cases t with
  | node a ts =>
    rw [size_node, Nat.add_comm]
    exact Nat.zero_lt_succ _

/-- Each child has strictly fewer nodes than its parent. -/
theorem size_lt_size_of_mem {a : α} {ts : List (PlaneTree α)} {t : PlaneTree α}
    (h : t ∈ ts) : t.size < (node a ts).size := by
  have hle : t.size ≤ (ts.map size).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem h)
  simpa only [size_node, Nat.add_comm 1] using Nat.lt_succ_of_le hle

/-- The labels of the nodes of a plane tree, listed in preorder: the root first, then the labels of
each child's subtree in turn. -/
def labels : PlaneTree α → List α
  | node a ts => a :: ts.flatMap fun t ↦ labels t

/-- The labels of a `node` are its label followed by the labels of its children in order. -/
@[simp] theorem labels_node (a : α) (ts : List (PlaneTree α)) :
    (node a ts).labels = a :: ts.flatMap labels := by
  rw [labels]

/-- To construct `motive` at a node, use its label, its ordered child list, and a result
of type `motive t` for each child `t`. The motive may be a type or a proposition. -/
@[elab_as_elim, induction_eliminator]
protected def rec' {motive : PlaneTree α → Sort*}
    (step : ∀ a ts, (∀ t ∈ ts, motive t) → motive (.node a ts)) : ∀ t, motive t
  | .node a ts => step a ts fun t _ ↦ PlaneTree.rec' step t
termination_by t => t.size
decreasing_by exact size_lt_size_of_mem (by assumption)

/-- On a `node`, `PlaneTree.rec'` applies the step to the recursive results on its children. -/
@[simp] theorem rec'_node {motive : PlaneTree α → Sort*}
    (step : ∀ a ts, (∀ t ∈ ts, motive t) → motive (.node a ts)) (a : α) (ts : List (PlaneTree α)) :
    PlaneTree.rec' step (.node a ts) = step a ts (fun t _ ↦ PlaneTree.rec' step t) := by
  rw [PlaneTree.rec']

/-- A plane tree has one label for each of its nodes. -/
@[simp] theorem length_labels (t : PlaneTree α) : t.labels.length = t.size := by
  induction t with
  | step a ts ih =>
    simp [List.length_flatMap, List.map_congr_left ih, Nat.add_comm]

end PlaneTree

/-- A plane forest labelled by `α`: an ordered list of plane trees. -/
abbrev PlaneForest (α : Type*) := List (PlaneTree α)

namespace PlaneForest

variable {α : Type*}

/-- The number of nodes of a forest: the sum of the sizes of its trees. -/
def size (f : PlaneForest α) : ℕ := (f.map PlaneTree.size).sum

/-- The number of nodes of a forest is the sum of the sizes of its trees. -/
theorem size_def (f : PlaneForest α) : f.size = (f.map PlaneTree.size).sum := (rfl)

@[simp] theorem size_nil : size ([] : PlaneForest α) = 0 := by
  simp [size]

@[simp] theorem size_cons (t : PlaneTree α) (f : PlaneForest α) :
    size (t :: f) = t.size + size f := by
  simp [size]

/-- Replacing the first tree of a forest by the subtrees of its root's children removes the root,
so it lowers the number of nodes. -/
theorem size_append_lt_size_node_cons (a : α) (ts f : PlaneForest α) :
    size (ts ++ f) < size (.node a ts :: f) := by
  simp [size_def]

/-- Forests of one tree are plane trees: the plane trees `t` such that `P [t]` correspond to the
forests of one tree which satisfy `P`, by sending `t` to `[t]`. -/
def singletonEquiv (P : PlaneForest α → Prop) :
    {t : PlaneTree α // P [t]} ≃ {f : PlaneForest α // f.length = 1 ∧ P f} where
  toFun t := ⟨[t.val], rfl, t.property⟩
  invFun f := ⟨f.val.head (List.ne_nil_of_length_eq_add_one f.property.1), by
    obtain ⟨f, hlen, hf⟩ := f
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hlen
    exact hf⟩
  left_inv _ := rfl
  right_inv f := by
    obtain ⟨f, hlen, hf⟩ := f
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hlen
    rfl

/-- The forest of one tree attached to the tree `t` is `[t]`. -/
@[simp] theorem singletonEquiv_apply_coe (P : PlaneForest α → Prop)
    (t : {t : PlaneTree α // P [t]}) : (singletonEquiv P t).val = [t.val] :=
  (rfl)

/-- The tree attached to a forest of one tree is the only tree of the forest. -/
@[simp] theorem singleton_singletonEquiv_symm_apply (P : PlaneForest α → Prop)
    (f : {f : PlaneForest α // f.length = 1 ∧ P f}) :
    [((singletonEquiv P).symm f).val] = f.val := by
  rw [← singletonEquiv_apply_coe, Equiv.apply_symm_apply]

end PlaneForest

end TauCeti
