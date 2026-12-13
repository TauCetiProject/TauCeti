/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Basic
public import TauCeti.Combinatorics.ButcherTree.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Unit-labelled plane trees as ordered trees

`TauCeti.PlaneTree.equivOrderedTree` identifies unit-labelled plane trees with ordered trees.
It preserves the position of every root child and the number of vertices. The forward map drops
the trivial `Unit` label; the inverse supplies it and lists each `Fin`-indexed child family in
increasing index order. No quotient by child permutations is involved.
-/

public section

namespace TauCeti.PlaneTree

private def toOrderedTree : PlaneTree Unit → OrderedTree :=
  PlaneTree.rec' fun _ ts ih =>
    OrderedTree.node ts.length (fun i => ih (ts.get i) (List.get_mem ts i))

private theorem toOrderedTree_node (ts : List (PlaneTree Unit)) :
    toOrderedTree (.node () ts) =
      OrderedTree.node ts.length (fun i => toOrderedTree ts[i]) := by
  rw [toOrderedTree, PlaneTree.rec'_node]
  congr 1

private def ofOrderedTree : OrderedTree → PlaneTree Unit
  | .node _ ch => .node () (List.ofFn fun i => ofOrderedTree (ch i))

private theorem ofOrderedTree_node (m : ℕ) (ch : Fin m → OrderedTree) :
    ofOrderedTree (.node m ch) = .node () (List.ofFn fun i => ofOrderedTree (ch i)) := rfl

private theorem node_congr_cast {m n : ℕ} (h : m = n)
    {ch : Fin m → OrderedTree} {ch' : Fin n → OrderedTree}
    (hch : ∀ i, ch i = ch' (Fin.cast h i)) : OrderedTree.node m ch = OrderedTree.node n ch' := by
  subst n
  congr 1
  funext i
  simpa using hch i

/-- The ordered tree with the same root child positions as a unit-labelled plane tree. -/
def equivOrderedTree : PlaneTree Unit ≃ OrderedTree where
  toFun := toOrderedTree
  invFun := ofOrderedTree
  left_inv t := by
    induction t using PlaneTree.rec' with
    | step a ts ih =>
      cases a
      rw [toOrderedTree_node]
      simp only [ofOrderedTree]
      congr 1
      calc
        List.ofFn (fun i => ofOrderedTree (toOrderedTree ts[i])) =
            ts.map (fun t => ofOrderedTree (toOrderedTree t)) := by
          exact List.ofFn_getElem_eq_map ts (fun t => ofOrderedTree (toOrderedTree t))
        _ = ts.map id := List.map_congr_left ih
        _ = ts := List.map_id ts
  right_inv t := by
    induction t with
    | node m ch ih =>
      rw [ofOrderedTree_node, toOrderedTree_node]
      apply node_congr_cast List.length_ofFn
      intro i
      change toOrderedTree ((List.ofFn fun i => ofOrderedTree (ch i)).get i) = _
      simpa only [List.get_ofFn] using ih (Fin.cast List.length_ofFn i)

/-- The forward map sends the ordered child list to the family with the same `Fin` indices. -/
@[simp] theorem equivOrderedTree_node (ts : List (PlaneTree Unit)) :
    equivOrderedTree (.node () ts) =
      OrderedTree.node ts.length (fun i => equivOrderedTree ts[i]) :=
  toOrderedTree_node ts

/-- The inverse lists the child family in increasing `Fin` order. -/
@[simp] theorem equivOrderedTree_symm_node (m : ℕ) (ch : Fin m → OrderedTree) :
    equivOrderedTree.symm (.node m ch) =
      .node () (List.ofFn fun i => equivOrderedTree.symm (ch i)) :=
  ofOrderedTree_node m ch

/-- The plane-tree/ordered-tree equivalence preserves the number of vertices. -/
@[simp] theorem order_equivOrderedTree (t : PlaneTree Unit) :
    (equivOrderedTree t).order = t.size := by
  induction t using PlaneTree.rec' with
  | step a ts ih =>
    cases a
    rw [equivOrderedTree_node, OrderedTree.order_node, size_node, ← List.sum_ofFn]
    congr 1
    calc
      (List.ofFn fun i => (equivOrderedTree ts[i]).order).sum =
          (ts.map (fun t => (equivOrderedTree t).order)).sum := by
        congr 1
        exact List.ofFn_getElem_eq_map ts (fun t => (equivOrderedTree t).order)
      _ = (ts.map size).sum := by rw [List.map_congr_left ih]

/-- The inverse preserves the number of vertices. -/
@[simp] theorem size_equivOrderedTree_symm (t : OrderedTree) :
    (equivOrderedTree.symm t).size = t.order := by
  simpa only [Equiv.apply_symm_apply] using
    (order_equivOrderedTree (equivOrderedTree.symm t)).symm

/-- Unit-labelled plane trees are equivalent to ordered trees, preserving root children in order
and the number of vertices. -/
theorem exists_equiv_orderedTree :
    ∃ e : PlaneTree Unit ≃ OrderedTree,
      (∀ ts : List (PlaneTree Unit), e (.node () ts) =
        OrderedTree.node ts.length (fun i => e ts[i])) ∧
        ∀ t : PlaneTree Unit, (e t).order = t.size :=
  ⟨equivOrderedTree, equivOrderedTree_node, order_equivOrderedTree⟩

end TauCeti.PlaneTree
