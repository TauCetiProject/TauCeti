/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Defs

/-!
# Labelled plane trees

`TauCeti.PlaneTree` is the type of finite rooted trees with labelled nodes and ordered children.
`TauCeti.PlaneTree.size` counts their nodes using `List.sum`, and `TauCeti.PlaneTree.induction`
gives an induction hypothesis for each child.
-/

public section

namespace TauCeti

/-- A finite rooted plane tree labelled by `α`. The children of a `node` are ordered by their
positions in its list; a leaf has an empty list of children. -/
inductive PlaneTree (α : Type*) where
  | node (label : α) (children : List (PlaneTree α))

namespace PlaneTree

variable {α : Type*}

/-- The number of nodes of a `PlaneTree`, counting its root. -/
def size : PlaneTree α → ℕ
  | node _ ts => 1 + (ts.map fun t ↦ size t).sum

/-- The size of a `node` is one plus the sum of the sizes of its children. -/
@[simp] theorem size_node (a : α) (ts : List (PlaneTree α)) :
    (node a ts).size = 1 + (ts.map size).sum := by
  rw [size]

/-- To prove `motive` for every plane tree, prove it at each `node` assuming it for every
member of the child list. -/
@[elab_as_elim, induction_eliminator]
protected theorem induction {motive : PlaneTree α → Prop}
    (node : ∀ a ts, (∀ t ∈ ts, motive t) → motive (.node a ts)) (t : PlaneTree α) : motive t := by
  have nil : ∀ s ∈ ([] : List (PlaneTree α)), motive s := fun _ h ↦ nomatch h
  have cons (s : PlaneTree α) (ss : List (PlaneTree α)) (hs : motive s)
      (hss : ∀ u ∈ ss, motive u) : ∀ u ∈ s :: ss, motive u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hs
    · exact hss u hu
  exact PlaneTree.rec (motive_1 := motive) (motive_2 := fun ts ↦ ∀ s ∈ ts, motive s)
    node nil cons t

end PlaneTree
end TauCeti
