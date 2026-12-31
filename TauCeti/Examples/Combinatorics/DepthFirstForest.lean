/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Data.Fintype.Sum
public import TauCeti.Combinatorics.DepthFirstForest.Components

/-!
# Two tests for depth-first search on quivers

On one arrow, Kosaraju and Sharir's second search separates the endpoints. Reversing the
priority or retaining the original arrow gives a single tree. The same arrow shows why
Tarjan's criterion requires a sink component. On a directed triangle, the closing arrow
lowers the low-link values of both proper descendants of the first vertex.

## References

* Jeff Erickson, *Algorithms* (2019), §6.6, p. 240 and Lemma 6.4 on p. 242, for the criteria.
* M. Sharir, *A strong-connectivity algorithm and its applications in data flow analysis*
  (1981), and R. Tarjan, *Depth-First Search and Linear Graph Algorithms* (1972), for the
  original algorithms.
-/

namespace TauCeti.Examples.DepthFirstForest

open _root_.Quiver

section OneArrow

-- The only arrow goes from false to true.
local instance arrow : _root_.Quiver Bool := ⟨fun a b ↦ PLift (a = false ∧ b = true)⟩

private theorem nonempty_hom_iff {a b : Bool} :
    Nonempty (a ⟶ b) ↔ a = false ∧ b = true := by
  simp only [Quiver.Hom, nonempty_plift, nonempty_prop]

private def post (v : Bool) : ℕ := if v then 2 else 3
private def parent (v : Bool) : Option Bool := if v then some false else none

private theorem first :
    IsDFSForest (fun a b : Bool ↦ Nonempty (a ⟶ b)) Bool.toNat post parent := by
  simp only [nonempty_hom_iff]
  constructor <;> decide

-- On the reversed graph the higher priority endpoint is a sink.
private def start (v : Bool) : ℕ := if v then 2 else 0
private def finish (v : Bool) : ℕ := start v + 1

private theorem second :
    IsDFSForest (fun a b : Bool ↦ Nonempty (b ⟶ a)) start finish (fun _ ↦ none) := by
  simp only [nonempty_hom_iff]
  constructor <;> decide

private theorem priority : RootsByKey post start (fun _ ↦ none) := by
  rw [rootsByKey_iff]
  decide

private theorem distinct :
    StronglyConnectedComponent.mk true ≠ StronglyConnectedComponent.mk false := by
  rw [Ne, ← first.isAncestor_iff_mk_eq_of_rootsByKey second priority (x := false) rfl,
    second.isAncestor_iff]
  decide

-- Repeating the first search respects the priorities but joins different components.
example : RootsByKey post Bool.toNat parent ∧ parent false = none ∧ IsAncestor parent false true ∧
    StronglyConnectedComponent.mk true ≠ StronglyConnectedComponent.mk false := by
  rw [rootsByKey_iff, first.isAncestor_iff]
  exact ⟨by decide, by decide, by decide, distinct⟩

-- Starting with the smaller finishing time on the reversed graph also joins the endpoints.
private def otherParent (v : Bool) : Option Bool := if v then none else some true

example :
    IsDFSForest (fun a b : Bool ↦ Nonempty (b ⟶ a)) (Bool.toNat ∘ Bool.not) (post ∘ Bool.not)
      otherParent ∧
    ¬RootsByKey post (Bool.toNat ∘ Bool.not) otherParent ∧
    otherParent true = none ∧ IsAncestor otherParent true false ∧
    StronglyConnectedComponent.mk false ≠ StronglyConnectedComponent.mk true := by
  rw [rootsByKey_iff]
  refine ⟨?_, by decide, by decide, isAncestor_of_parent_eq_some (by decide), distinct.symm⟩
  simp only [nonempty_hom_iff]
  constructor <;> decide

-- Search the original graph from the sink. The source is first in its singleton
-- component, yet its arrow reaches a previously finished tree.
private theorem sinkFirst :
    IsDFSForest (fun a b : Bool ↦ Nonempty (a ⟶ b)) (start ∘ Bool.not) (finish ∘ Bool.not)
      (fun _ ↦ none) := by
  simp only [nonempty_hom_iff]
  constructor <;> decide

private theorem sinkFirst_lowLink_eq_zero (v : Bool) :
    lowLink (fun a b : Bool ↦ Nonempty (a ⟶ b)) (start ∘ Bool.not) (fun _ ↦ none) v = 0 := by
  apply Nat.eq_zero_of_le_zero
  calc
    _ ≤ (start ∘ Bool.not) true := by
      cases v
      · exact IsAncestor.rfl.lowLink_le_pre_of_rel (nonempty_hom_iff.2 ⟨rfl, rfl⟩)
      · exact lowLink_le_pre
    _ = 0 := by decide

/-- A vertex can be first in its component and still have a smaller low-link value
when the component is not a sink. -/
public theorem exists_forall_pre_le_and_lowLink_lt_pre :
    ∃ (_ : _root_.Quiver.{0} Bool) (pre post : Bool → ℕ) (parent : Bool → Option Bool),
      IsDFSForest (fun a b : Bool ↦ Nonempty (a ⟶ b)) pre post parent ∧
      (∀ w, StronglyConnectedComponent.mk w = StronglyConnectedComponent.mk false →
        pre false ≤ pre w) ∧
      lowLink (fun a b : Bool ↦ Nonempty (a ⟶ b)) pre parent false < pre false ∧
      ¬IsMax (StronglyConnectedComponent.mk false) := by
  refine ⟨arrow, _, _, _, sinkFirst, ?_⟩
  have hearly := (sinkFirst.forall_parent_mk_ne_iff_forall_pre_le (v := false)).mp (by simp)
  have hlt := (sinkFirst_lowLink_eq_zero false).trans_lt (by decide : 0 < (start ∘ Bool.not) false)
  exact ⟨hearly, hlt, fun hmax ↦
    hlt.ne ((sinkFirst.isMax_and_le_iff_lowLink false).1 ⟨hmax, hearly⟩).1⟩

-- The other endpoint is a sink, with low-link value equal to its discovery time of zero.
example : lowLink (fun a b : Bool ↦ Nonempty (a ⟶ b)) (start ∘ Bool.not)
    (fun _ ↦ none) true = 0 ∧ IsMax (StronglyConnectedComponent.mk true) := by
  refine ⟨sinkFirst_lowLink_eq_zero true, ((sinkFirst.isMax_and_le_iff_lowLink true).2 ?_).1⟩
  simp only [sinkFirst_lowLink_eq_zero, sinkFirst.isAncestor_iff]
  decide

end OneArrow

section Triangle

local instance cycle : _root_.Quiver (Fin 3) := ⟨fun i j ↦ PLift (j = i + 1)⟩

private theorem nonempty_cycle_hom_iff {i j : Fin 3} : Nonempty (i ⟶ j) ↔ j = i + 1 := by
  simp only [Quiver.Hom, nonempty_plift, nonempty_prop]

private def tree (v : Fin 3) : Option (Fin 3) := if v = 0 then none else some (v - 1)

private theorem triangle :
    IsDFSForest (fun a b : Fin 3 ↦ Nonempty (a ⟶ b)) Fin.val (fun v ↦ 5 - v.val) tree := by
  simp only [nonempty_cycle_hom_iff]
  constructor <;> decide

-- The arc from 2 to 0 is available from every subtree.
private theorem lowLink_eq_zero (v : Fin 3) :
    lowLink (fun a b : Fin 3 ↦ Nonempty (a ⟶ b)) Fin.val tree v = 0 := by
  have hv : IsAncestor tree v 2 := by
    rw [triangle.isAncestor_iff]
    decide +revert
  simpa only [Fin.val_zero, Nat.le_zero] using
    hv.lowLink_le_pre_of_rel (pre := Fin.val) (r := fun i j : Fin 3 ↦ Nonempty (i ⟶ j))
      (x := 0) (nonempty_cycle_hom_iff.2 (by decide))

example :
    IsMax (StronglyConnectedComponent.mk (0 : Fin 3)) ∧
    ∀ w, StronglyConnectedComponent.mk w = StronglyConnectedComponent.mk (0 : Fin 3) →
      (0 : Fin 3).val ≤ w.val := by
  rw [triangle.isMax_and_le_iff_lowLink]
  simp only [lowLink_eq_zero, Fin.val_zero, true_and]
  intro w _ hw
  exact Fin.val_pos_iff.2 (Fin.pos_of_ne_zero hw)

end Triangle

end TauCeti.Examples.DepthFirstForest
