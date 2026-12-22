/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Height
public import TauCeti.Combinatorics.Tree.Plane.OrderedTree
public import TauCeti.Combinatorics.Tree.Plane.LocallyFinite
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

/-!
# Forgetting the order of a plane tree

The projection `TauCeti.PlaneTree.forgetPlane` retains each occurrence of a child,
including repeated isomorphic branches. For unit labels it agrees with passing through
`TauCeti.PlaneTree.equivOrderedTree` and taking the quotient by sibling permutations.

The projection preserves vertex and leaf counts, so it respects both size conventions
for random rooted trees. It also preserves height and commutes with taking finite balls
in the sense of C. Pagnard,
[*Local limits of Markov Branching trees and their volume growth*](https://arxiv.org/abs/1608.06968),
§2.1.
-/

public section

namespace TauCeti.PlaneTree

variable {α : Type*}

/-- Erase labels and sibling orders, grafting the resulting multiset of children. -/
noncomputable def forgetPlane : PlaneTree α → ButcherTree :=
  PlaneTree.rec' fun _ ts ih ↦
    ButcherTree.node (ts.attach.map fun t ↦ ih t.val t.property)

/-- The unordered children are the projections of the entries of the child list. -/
@[simp] theorem forgetPlane_node (a : α) (ts : PlaneForest α) :
    (node a ts).forgetPlane = ButcherTree.node (ts.map forgetPlane) := by
  unfold forgetPlane
  simp [rec'_node]

@[simp] theorem forgetPlane_leaf (a : α) :
    (leaf a).forgetPlane = ButcherTree.node 0 := by
  simp [leaf_def]

/-- On unlabelled trees the projection is the usual quotient of ordered trees. -/
theorem forgetPlane_eq_mk (t : PlaneTree Unit) :
    t.forgetPlane = ButcherTree.mk (equivOrderedTree t) := by
  induction t using PlaneTree.rec' with
  | step a ts ih =>
    cases a
    rw [forgetPlane_node, equivOrderedTree_node, ButcherTree.mk_node]
    simp only [Fin.getElem_fin]
    rw [List.ofFn_getElem_eq_map ts (fun u ↦ ButcherTree.mk (equivOrderedTree u)),
      List.map_congr_left ih]

/-- Every finite rooted shape has an unlabelled plane representative. -/
theorem forgetPlane_surjective : Function.Surjective (forgetPlane (α := Unit)) := by
  intro t
  exact ⟨equivOrderedTree.symm t.out, by simp [forgetPlane_eq_mk]⟩

/-- Erasing labels and order preserves the number of vertices. -/
@[simp] theorem order_forgetPlane (t : PlaneTree α) : t.forgetPlane.order = t.size := by
  induction t using PlaneTree.rec' with
  | step a ts ih =>
    simp only [forgetPlane_node, ButcherTree.order_node, Multiset.map_coe, Multiset.sum_coe,
      List.map_map, Function.comp_def, List.map_congr_left ih, size_node]

/-- The leaves of the underlying shape are counted by the zeros of the plane degree word. -/
@[simp] theorem leafCount_forgetPlane (t : PlaneTree α) :
    t.forgetPlane.leafCount = t.degrees.count 0 := by
  induction t using PlaneTree.rec' with
  | step a ts ih =>
    rw [forgetPlane_node, ButcherTree.leafCount_node, degrees_node,
      PlaneForest.degrees_eq_flatMap, List.count_cons, List.count_flatMap]
    simp only [Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def,
      List.map_congr_left ih]
    cases ts <;> simp

/-- The projection preserves maximum depth. -/
@[simp] theorem height_forgetPlane (t : PlaneTree α) : t.forgetPlane.height = t.height := by
  induction t using PlaneTree.rec' with
  | step a ts ih =>
    -- On ℕ the supremum operation in the multiset fold is definitionally max.
    rw [forgetPlane_node, ButcherTree.height_node, Multiset.map_coe, Multiset.sup_coe,
      Nat.bot_eq_zero, List.map_map, height_node]
    exact congrArg (List.foldr max 0) (List.map_congr_left fun u hu ↦
      congrArg (· + 1) (ih u hu))

/-- The plane ball at every radius projects to the unordered ball at that radius. -/
@[simp] theorem forgetPlane_truncate_toLocallyFinite (r : ℕ) (t : PlaneTree α) :
    (t.toLocallyFinite.truncate r).forgetPlane = ButcherTree.trunc r t.forgetPlane := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    cases t with
    | node a ts =>
      simp only [LocallyFiniteTree.truncate_succ, rootDegree_toLocallyFinite, children_node,
        forgetPlane_node, ButcherTree.trunc_succ_node, Multiset.map_coe, List.map_map,
        List.map_ofFn, Function.comp_def]
      rw [← List.ofFn_getElem_eq_map ts (fun u ↦ ButcherTree.trunc r u.forgetPlane)]
      congr 3
      funext i
      rw [Fin.val_cast, child_toLocallyFinite_node a i.isLt, ih]

end TauCeti.PlaneTree
