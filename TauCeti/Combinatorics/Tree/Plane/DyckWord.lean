/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import TauCeti.Combinatorics.Tree.Plane.Contour
import TauCeti.Combinatorics.Enumerative.DyckWord

/-!
# Plane trees and Dyck words

The depth-first walk around a plane tree crosses every edge twice. Writing an up step `U` for each
crossing away from the root and a down step `D` for each crossing back gives a Dyck word,
`TauCeti.PlaneTree.toDyckWord`, whose semilength is the number of edges of the tree. The contour
of the tree is the walk with these steps. The word of a tree depends only on the forest of the
subtrees at the children of the root: a forest with trees `t₁, …, tᵣ` has the word
`U w₁ D ⋯ U wᵣ D`, where `wᵢ` is the word of `tᵢ`. This is `TauCeti.PlaneForest.toDyckWord`.

When there is only one label, both maps are bijective. The inverse map `DyckWord.toPlaneForest` is
the first-return decomposition: a nonempty Dyck word is `U p D q` for unique Dyck words `p` and
`q`, and its forest is the tree with the forest of `p` above its root, followed by the forest of
`q`. The recursion, and the proof that it is a right inverse, follow Mathlib's `DyckWord.toTree`
and `DyckWord.ofTree_toTree`, which treat binary trees.

## Main definitions

* `TauCeti.PlaneTree.dyckSteps` and `TauCeti.PlaneForest.dyckSteps`: the lists of steps.
* `TauCeti.PlaneTree.toDyckWord` and `TauCeti.PlaneForest.toDyckWord`: the same steps as a Dyck
  word.
* `DyckWord.toPlaneForest`: the plane forest of a Dyck word.
* `TauCeti.PlaneForest.equivDyckWord` and `TauCeti.PlaneTree.equivDyckWord`: unlabelled plane
  forests, and unlabelled plane trees, are in bijection with Dyck words.

## Main results

* `TauCeti.PlaneTree.semilength_toDyckWord_add_one` and
  `TauCeti.PlaneForest.semilength_toDyckWord`: the word of a tree with `n + 1` vertices, or of a
  forest with `n` vertices, has semilength `n`.
* `TauCeti.PlaneTree.contour_getD_add_count_D`: after `i` steps the contour is at the height given
  by the number of steps `U` minus the number of steps `D`.

## References

* J.-F. Le Gall, *Random trees and applications*, Probab. Surveys 2 (2005), §1.1, p. 249, for the
  contour of a plane tree and its steps.
-/

public section

open DyckStep

namespace TauCeti

variable {α : Type*}

/-! ### The steps of the walk -/

mutual
/-- The steps of the depth-first walk around a plane tree: `U` along an edge away from the root,
and `D` along an edge back towards it. -/
def PlaneTree.dyckSteps : PlaneTree α → List DyckStep
  | .node _ ts => PlaneForest.dyckSteps ts
/-- The steps of the depth-first walk around the tree whose root has the trees of the forest as
subtrees at its children: for each tree, a step `U` to its root, the steps around it, and a step
`D` back. -/
def PlaneForest.dyckSteps : PlaneForest α → List DyckStep
  | [] => []
  | t :: ts => U :: t.dyckSteps ++ D :: PlaneForest.dyckSteps ts
end

@[simp] theorem PlaneTree.dyckSteps_node (a : α) (ts : PlaneForest α) :
    (node a ts).dyckSteps = PlaneForest.dyckSteps ts := by
  rw [PlaneTree.dyckSteps]

namespace PlaneForest

@[simp] theorem dyckSteps_nil : dyckSteps ([] : PlaneForest α) = [] := by
  rw [dyckSteps]

@[simp] theorem dyckSteps_cons (t : PlaneTree α) (f : PlaneForest α) :
    dyckSteps (t :: f) = U :: t.dyckSteps ++ D :: dyckSteps f := by
  rw [dyckSteps]

/-- The steps of a concatenation of forests are those of the first forest followed by those of the
second. -/
@[simp] theorem dyckSteps_append (f g : PlaneForest α) :
    dyckSteps (f ++ g) = dyckSteps f ++ dyckSteps g := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih]

end PlaneForest

/-- The walk around a tree with one vertex has no steps. -/
@[simp] theorem PlaneTree.dyckSteps_leaf (a : α) : (leaf a).dyckSteps = [] := by
  simp [leaf_def]

/-! ### The Dyck word of a tree or forest -/

mutual
/-- The Dyck word of a plane tree: the steps of the depth-first walk around it. -/
def PlaneTree.toDyckWord : PlaneTree α → DyckWord
  | .node _ ts => PlaneForest.toDyckWord ts
/-- The Dyck word of a plane forest: the steps of the depth-first walk around the tree whose root
has the trees of the forest as subtrees at its children. -/
def PlaneForest.toDyckWord : PlaneForest α → DyckWord
  | [] => 0
  | t :: ts => t.toDyckWord.nest + PlaneForest.toDyckWord ts
end

/-- The Dyck word of a tree is that of the forest of the subtrees at the children of its root. -/
@[simp] theorem PlaneTree.toDyckWord_node (a : α) (ts : PlaneForest α) :
    (node a ts).toDyckWord = PlaneForest.toDyckWord ts := by
  rw [PlaneTree.toDyckWord]

namespace PlaneForest

@[simp] theorem toDyckWord_nil : toDyckWord ([] : PlaneForest α) = 0 := by
  rw [toDyckWord]

/-- The Dyck word of a nonempty forest is `U w D` followed by the word of the remaining trees,
where `w` is the word of the first tree. -/
@[simp] theorem toDyckWord_cons (t : PlaneTree α) (f : PlaneForest α) :
    toDyckWord (t :: f) = t.toDyckWord.nest + toDyckWord f := by
  rw [toDyckWord]

/-- The Dyck word of a concatenation of forests is the sum of their Dyck words. -/
@[simp] theorem toDyckWord_append (f g : PlaneForest α) :
    toDyckWord (f ++ g) = toDyckWord f + toDyckWord g := by
  induction f with
  | nil => simp
  | cons t f ih => simp [ih, add_assoc]

end PlaneForest

/-- The Dyck word of a tree with one vertex is empty. -/
@[simp] theorem PlaneTree.toDyckWord_leaf (a : α) : (leaf a).toDyckWord = 0 := by
  simp [leaf_def]

mutual
/-- The letters of the Dyck word of a tree are the steps of the walk around it. -/
@[simp] theorem PlaneTree.toList_toDyckWord :
    ∀ t : PlaneTree α, t.toDyckWord.toList = t.dyckSteps
  | .node _ ts => by simpa using PlaneForest.toList_toDyckWord ts
/-- The letters of the Dyck word of a forest are its steps. -/
@[simp] theorem PlaneForest.toList_toDyckWord :
    ∀ f : PlaneForest α, f.toDyckWord.toList = f.dyckSteps
  | [] => by simp [DyckWord.toList_eq_nil]
  | t :: ts => by simp [PlaneTree.toList_toDyckWord t, PlaneForest.toList_toDyckWord ts]
end

mutual
/-- The semilength of the Dyck word of a tree, its number of edges, is one less than its number of
vertices. -/
@[simp] theorem PlaneTree.semilength_toDyckWord_add_one :
    ∀ t : PlaneTree α, t.toDyckWord.semilength + 1 = t.size
  | .node a ts => by
    rw [PlaneTree.toDyckWord_node, PlaneForest.semilength_toDyckWord ts, PlaneTree.size_node,
      PlaneForest.size_def, Nat.add_comm]
/-- The semilength of the Dyck word of a forest is its number of vertices. -/
@[simp] theorem PlaneForest.semilength_toDyckWord :
    ∀ f : PlaneForest α, f.toDyckWord.semilength = f.size
  | [] => by simp
  | t :: ts => by
    simp [PlaneTree.semilength_toDyckWord_add_one t, PlaneForest.semilength_toDyckWord ts]
end

/-- The walk around a tree with `n` vertices has `2 * (n - 1)` steps. -/
@[simp] theorem PlaneTree.length_dyckSteps (t : PlaneTree α) :
    t.dyckSteps.length = 2 * (t.size - 1) := by
  rw [← toList_toDyckWord, ← DyckWord.two_mul_semilength_eq_length,
    ← semilength_toDyckWord_add_one, Nat.add_sub_cancel]

/-- A forest with `n` vertices has `2 * n` steps: two for the edge below each vertex, when a root is
added below its trees. -/
@[simp] theorem PlaneForest.length_dyckSteps (f : PlaneForest α) :
    f.dyckSteps.length = 2 * f.size := by
  rw [← toList_toDyckWord, ← DyckWord.two_mul_semilength_eq_length, semilength_toDyckWord]

/-! ### The contour as the walk of the steps -/

mutual
/-- **The contour is the walk of the steps**: after `i` steps it is at the height given by the
number of steps `U` minus the number of steps `D`. Past the end of the contour, which is at height
zero, the height is read as zero. -/
theorem PlaneTree.contour_getD_add_count_D : ∀ (t : PlaneTree α) (i : ℕ),
    t.contour.getD i 0 + (t.dyckSteps.take i).count D = (t.dyckSteps.take i).count U
  | .node _ ts, i => by
    simpa using PlaneForest.zero_cons_flatMap_contour_getD_add_count_D ts i
private theorem PlaneForest.zero_cons_flatMap_contour_getD_add_count_D :
    ∀ (f : PlaneForest α) (i : ℕ),
      (0 :: f.flatMap fun t ↦ t.contour.map Nat.succ ++ [0]).getD i 0 +
        (f.dyckSteps.take i).count D = (f.dyckSteps.take i).count U
  | [], i => by cases i <;> simp
  | t :: ts, 0 => by simp
  | t :: ts, i + 1 => by
    have hlen : t.contour.length = t.dyckSteps.length + 1 := by
      have := t.size_pos
      rw [PlaneTree.length_contour, PlaneTree.length_dyckSteps]
      omega
    rw [List.getD_cons_succ, List.flatMap_cons, List.append_assoc, List.singleton_append,
      PlaneForest.dyckSteps_cons]
    rcases Nat.lt_or_ge i t.contour.length with hi | hi
    · -- The walk is around the first tree, at one more than the height in that tree.
      have ht := PlaneTree.contour_getD_add_count_D t i
      have hget : (t.contour.map Nat.succ ++
          0 :: ts.flatMap fun s : PlaneTree α ↦ s.contour.map Nat.succ ++ [0]).getD i 0 =
            t.contour.getD i 0 + 1 := by
        rw [List.getD_append _ _ _ _ (by simpa using hi),
          List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map,
          List.getD_eq_getElem _ _ hi]
      rw [hget, List.cons_append, List.take_succ_cons, List.take_append_of_le_length (by omega)]
      simp only [List.count_cons_self, List.count_cons_of_ne (by decide : U ≠ D)]
      omega
    · -- The walk has returned from the first tree, whose steps `U` and `D` balance.
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      have hts := PlaneForest.zero_cons_flatMap_contour_getD_add_count_D ts k
      have ht : t.dyckSteps.count U = t.dyckSteps.count D := by
        rw [← PlaneTree.toList_toDyckWord, t.toDyckWord.count_U_eq_count_D]
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, Nat.add_sub_cancel_left,
        show t.contour.length + k + 1 = (U :: t.dyckSteps).length + (k + 1) by
          rw [List.length_cons]; omega,
        List.take_length_add_append, List.take_succ_cons]
      simp only [List.count_append, List.count_cons_self, List.count_cons_of_ne (by decide : U ≠ D),
        List.count_cons_of_ne (by decide : D ≠ U)]
      omega
end

/-! ### The inverse map -/

end TauCeti

namespace DyckWord

open TauCeti

variable {α : Type*}

/-- The plane forest of a Dyck word, with every label equal to `default`. The empty word gives the
empty forest. A nonempty word is `U v D w` for unique Dyck words `v` and `w`; it gives the tree
with the forest of `v` above its root, followed by the forest of `w`. -/
def toPlaneForest [Inhabited α] (p : DyckWord) : PlaneForest α :=
  if p = 0 then [] else .node default p.insidePart.toPlaneForest :: p.outsidePart.toPlaneForest
termination_by p.semilength
decreasing_by exacts [semilength_insidePart_lt ‹_›, semilength_outsidePart_lt ‹_›]

@[simp] theorem toPlaneForest_zero [Inhabited α] :
    (0 : DyckWord).toPlaneForest = ([] : PlaneForest α) := by
  rw [toPlaneForest, ite_eq_left rfl]

/-- The first-return equation for the forest of a nonempty Dyck word. -/
theorem toPlaneForest_of_ne_zero [Inhabited α] {p : DyckWord} (h : p ≠ 0) :
    p.toPlaneForest = (.node default p.insidePart.toPlaneForest :: p.outsidePart.toPlaneForest :
      PlaneForest α) := by
  rw [toPlaneForest, ite_eq_right h]

/-- The forest of `U p D` has one tree, with the forest of `p` above its root. -/
@[simp] theorem toPlaneForest_nest [Inhabited α] (p : DyckWord) :
    p.nest.toPlaneForest = ([.node default p.toPlaneForest] : PlaneForest α) := by
  rw [toPlaneForest_of_ne_zero nest_ne_zero]
  simp

/-- The forest of a sum of Dyck words is the concatenation of their forests. -/
@[simp] theorem toPlaneForest_add [Inhabited α] (p q : DyckWord) :
    (p + q).toPlaneForest = (p.toPlaneForest ++ q.toPlaneForest : PlaneForest α) := by
  by_cases h : p = 0
  · simp [h]
  · rw [toPlaneForest_of_ne_zero (p := p + q) (by simp [h]), insidePart_add h, outsidePart_add h,
      toPlaneForest_add p.outsidePart q, toPlaneForest_of_ne_zero h, List.cons_append]
termination_by p.semilength
decreasing_by exact semilength_outsidePart_lt h

/-- The forest of a Dyck word has that word. -/
@[simp] theorem toDyckWord_toPlaneForest [Inhabited α] (p : DyckWord) :
    (p.toPlaneForest : PlaneForest α).toDyckWord = p := by
  by_cases h : p = 0
  · simp [h]
  · rw [toPlaneForest_of_ne_zero h, PlaneForest.toDyckWord_cons, PlaneTree.toDyckWord_node,
      toDyckWord_toPlaneForest p.insidePart, toDyckWord_toPlaneForest p.outsidePart,
      nest_insidePart_add_outsidePart h]
termination_by p.semilength
decreasing_by exacts [semilength_insidePart_lt h, semilength_outsidePart_lt h]

end DyckWord

namespace TauCeti

variable {α : Type*}

mutual
/-- An unlabelled tree is recovered from its Dyck word. -/
@[simp] theorem PlaneTree.node_toPlaneForest_toDyckWord [Unique α] :
    ∀ t : PlaneTree α, .node default t.toDyckWord.toPlaneForest = t
  | .node a ts => by
    rw [PlaneTree.toDyckWord_node, PlaneForest.toPlaneForest_toDyckWord ts, Unique.default_eq a]
/-- An unlabelled forest is recovered from its Dyck word. -/
@[simp] theorem PlaneForest.toPlaneForest_toDyckWord [Unique α] :
    ∀ f : PlaneForest α, f.toDyckWord.toPlaneForest = f
  | [] => by simp
  | t :: ts => by
    rw [PlaneForest.toDyckWord_cons, DyckWord.toPlaneForest_add, DyckWord.toPlaneForest_nest,
      PlaneTree.node_toPlaneForest_toDyckWord t, PlaneForest.toPlaneForest_toDyckWord ts,
      List.singleton_append]
end

/-- **Unlabelled plane forests are in bijection with Dyck words.** Concatenation of forests is
addition of Dyck words (`TauCeti.PlaneForest.toDyckWord_append`). -/
def PlaneForest.equivDyckWord [Unique α] : PlaneForest α ≃ DyckWord where
  toFun f := f.toDyckWord
  invFun p := p.toPlaneForest
  left_inv f := f.toPlaneForest_toDyckWord
  right_inv p := p.toDyckWord_toPlaneForest

@[simp] theorem PlaneForest.equivDyckWord_apply [Unique α] (f : PlaneForest α) :
    PlaneForest.equivDyckWord f = f.toDyckWord := (rfl)

@[simp] theorem PlaneForest.equivDyckWord_symm_apply [Unique α] (p : DyckWord) :
    PlaneForest.equivDyckWord.symm p = (p.toPlaneForest : PlaneForest α) := (rfl)

/-- **Unlabelled plane trees are in bijection with Dyck words**: a tree is sent to the steps of
the depth-first walk around it. -/
def PlaneTree.equivDyckWord [Unique α] : PlaneTree α ≃ DyckWord where
  toFun t := t.toDyckWord
  invFun p := .node default p.toPlaneForest
  left_inv t := t.node_toPlaneForest_toDyckWord
  right_inv p := by simp

@[simp] theorem PlaneTree.equivDyckWord_apply [Unique α] (t : PlaneTree α) :
    PlaneTree.equivDyckWord t = t.toDyckWord := (rfl)

@[simp] theorem PlaneTree.equivDyckWord_symm_apply [Unique α] (p : DyckWord) :
    PlaneTree.equivDyckWord.symm p = (node default p.toPlaneForest : PlaneTree α) := (rfl)

end TauCeti
