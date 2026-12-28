/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.KeptSubtree
import TauCeti.Combinatorics.Tree.Plane.LocalTopology

/-!
# The reduced tree of a locally finite plane tree

A vertex of a locally finite plane tree has an *infinite line of descent* when it has infinitely
many descendants. The *reduced tree* `TauCeti.LocallyFiniteTree.reducedTree T` consists of the root
and of the vertices with an infinite line of descent, the children of each vertex being renumbered
in increasing order. The root is kept even when `T` is finite, and the reduced tree is then the
one-vertex tree; when `T` is infinite, every vertex of the reduced tree has a child.

For a Bienaymé–Galton–Watson tree the reduced tree describes the surviving part of the population:
its root degree is the number of children of the root whose own line does not die out.

## Main definitions

* `TauCeti.LocallyFiniteTree.reducedTree T`: the reduced tree of `T`.

## Main statements

* `TauCeti.LocallyFiniteTree.rootDegree_reducedTree`: the root degree of the reduced tree is the
  number of children of the root of `T` whose subtree is infinite.
* `TauCeti.LocallyFiniteTree.child_reducedTree`: the subtree of the reduced tree at a child of its
  root is the reduced tree of the corresponding subtree of `T`.
* `TauCeti.LocallyFiniteTree.val_reducedTree_ne_zero`: the reduced tree of an infinite tree has no
  leaf.
* `TauCeti.LocallyFiniteTree.isFinite_reducedTree_iff`: the reduced tree is finite exactly when `T`
  is.
* `TauCeti.LocallyFiniteTree.measurable_reducedTree`: the reduced tree is a measurable function of
  the tree.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Proposition 5.28.
-/

public section

open MeasureTheory

namespace TauCeti.LocallyFiniteTree

variable {T : LocallyFiniteTree}

/-- A word has infinitely many descendants in `T` exactly when it is a vertex of `T` and the subtree
at this vertex is infinite. -/
theorem infinite_setOf_isVertex_append_iff {x : List ℕ} :
    {y | T.IsVertex (x ++ y)}.Infinite ↔ T.IsVertex x ∧ ¬(x.foldl child T).IsFinite := by
  rw [isFinite_iff, Set.not_finite]
  by_cases hx : T.IsVertex x <;> simp [isVertex_append_iff_foldl_child, hx]

variable (T) in
/-- The *reduced tree* of `T`: the root and the vertices with infinitely many descendants, the
children of each vertex being renumbered in increasing order. If `T` is finite, it is the one-vertex
tree. -/
noncomputable def reducedTree : LocallyFiniteTree :=
  T.keptTree {x | {y | T.IsVertex (x ++ y)}.Infinite}

variable (T) in
/-- Unfolding `TauCeti.LocallyFiniteTree.reducedTree`. -/
theorem reducedTree_def : T.reducedTree = T.keptTree {x | {y | T.IsVertex (x ++ y)}.Infinite} :=
  (rfl)

/-- The children of the root kept in the reduced tree are those whose subtree is infinite. -/
theorem mem_keptChildren_setOf_infinite_nil_iff {j : ℕ} :
    j ∈ T.keptChildren {x | {y | T.IsVertex (x ++ y)}.Infinite} [] ↔
      j ∈ Finset.Icc 1 T.rootDegree ∧ ¬(T.child j).IsFinite := by
  simp only [mem_keptChildren, List.nil_append, Set.mem_ofPred_eq,
    infinite_setOf_isVertex_append_iff, isVertex_singleton, List.foldl_cons, List.foldl_nil,
    Finset.mem_Icc, ← rootDegree_eq]
  tauto

/-- The root degree of the reduced tree is the number of children of the root of `T` whose subtree
is infinite. -/
theorem rootDegree_reducedTree [DecidablePred fun j ↦ ¬(T.child j).IsFinite] :
    T.reducedTree.rootDegree =
      (Finset.filter (fun j ↦ ¬(T.child j).IsFinite) (Finset.Icc 1 T.rootDegree)).card := by
  classical
  rw [reducedTree_def, rootDegree_keptTree,
    ← List.toFinset_card_of_nodup (T.pairwise_lt_keptChildren _ _).nodup]
  congr 1
  ext j
  rw [List.mem_toFinset, mem_keptChildren_setOf_infinite_nil_iff, Finset.mem_filter]

/-- The root of the reduced tree has at most as many children as the root of the tree. -/
theorem rootDegree_reducedTree_le : T.reducedTree.rootDegree ≤ T.rootDegree := by
  classical
  rw [rootDegree_reducedTree]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The root of the reduced tree has no child exactly when the tree is finite. -/
@[simp] theorem rootDegree_reducedTree_eq_zero_iff :
    T.reducedTree.rootDegree = 0 ↔ T.IsFinite := by
  classical
  rw [rootDegree_reducedTree, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    isFinite_iff_forall_child]
  simp only [not_not]

/-- The subtree of the reduced tree at the child `[l]` of its root is the reduced tree of the
subtree of `T` at the `l`-th child of the root with infinitely many descendants, whose index is `i`
(see `mem_keptChildren_setOf_infinite_nil_iff`). -/
theorem child_reducedTree {l : ℕ} (hl : T.reducedTree.IsVertex [l]) :
    let i := (T.keptChildren {x | {y | T.IsVertex (x ++ y)}.Infinite} []).getD (l - 1) 0
    T.reducedTree.child l = (T.child i).reducedTree := by
  intro i
  rw [reducedTree_def] at hl ⊢
  have hl' := isVertex_singleton.1 hl
  rw [rootDegree_keptTree] at hl'
  have hi : i ∈ T.keptChildren {x | {y | T.IsVertex (x ++ y)}.Infinite} [] := by
    simp only [i]
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hi := Finset.mem_Icc.1 (mem_keptChildren_setOf_infinite_nil_iff.1 hi).1
  rw [child_keptTree _ _ hl, reducedTree_def]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.cons_append, isVertex_cons]
  exact iff_of_eq (congrArg Set.Infinite (Set.ext fun y ↦
    ⟨fun h ↦ h.2.2, fun h ↦ ⟨hi.1, hi.2, h⟩⟩))

/-- The reduced tree of a finite tree is the one-vertex tree. -/
theorem IsFinite.reducedTree_eq (hT : T.IsFinite) : T.reducedTree = prune fun _ ↦ 0 := by
  refine Subtype.ext (funext fun u ↦ ?_)
  rw [val_prune_apply, ite_self]
  cases u with
  | nil => rw [← rootDegree_eq, rootDegree_reducedTree_eq_zero_iff.2 hT]
  | cons j u =>
    refine val_eq_zero_of_not_isVertex fun h ↦ ?_
    rw [isVertex_cons, rootDegree_reducedTree_eq_zero_iff.2 hT] at h
    omega

/-- The reduced tree of an infinite tree has no leaf: each of its vertices has a child. -/
theorem val_reducedTree_ne_zero (hT : ¬T.IsFinite) {u : List ℕ} (hu : T.reducedTree.IsVertex u) :
    T.reducedTree.val u ≠ 0 := by
  induction u generalizing T with
  | nil => rwa [← rootDegree_eq, ne_eq, rootDegree_reducedTree_eq_zero_iff]
  | cons l u ih =>
    have hl : T.reducedTree.IsVertex [l] := hu.of_append (v := u)
    rw [← val_child_apply, child_reducedTree hl]
    refine ih ?_ (by rw [← child_reducedTree hl]; exact (isVertex_cons.1 hu).2.2)
    have hl' := isVertex_singleton.1 hl
    rw [reducedTree_def, rootDegree_keptTree] at hl'
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact (mem_keptChildren_setOf_infinite_nil_iff.1 (List.getElem_mem _)).2

/-- The reduced tree is finite exactly when the tree is finite. -/
@[simp] theorem isFinite_reducedTree_iff : T.reducedTree.IsFinite ↔ T.IsFinite := by
  refine ⟨fun h ↦ not_not.1 fun hT ↦ ?_,
    fun hT ↦ hT.reducedTree_eq ▸ isFinite_prune_const_iff.2 rfl⟩
  -- a finite tree has a last nonempty generation, whose vertices have no child
  obtain ⟨n, hn⟩ := isFinite_iff_exists_generationSize_eq_zero.1 h
  induction n with
  | zero => simp at hn
  | succ n ih =>
    refine ih (generationSize_eq_zero_iff.2 fun u hu hlen ↦ ?_)
    exact generationSize_eq_zero_iff.1 hn (u ++ [1])
      (isVertex_append_singleton.2 ⟨hu, le_rfl,
        Nat.one_le_iff_ne_zero.2 (val_reducedTree_ne_zero hT hu)⟩) (by simp [hlen])

/-- The reduced tree is a measurable function of the tree. -/
@[fun_prop]
theorem measurable_reducedTree : Measurable reducedTree := by
  have hkeep : Measurable fun T : LocallyFiniteTree ↦
      {x : List ℕ | {y | T.IsVertex (x ++ y)}.Infinite} := by
    refine measurable_set_iff.2 fun x ↦ ?_
    simp only [Set.mem_ofPred_eq, infinite_setOf_isVertex_append_iff]
    simp only [isVertex_iff]
    exact (measurableSet_setOfPred.1
      (measurable_subtypeVal (measurableSet_setOf_isAddress x))).and
      (measurableSet_setOfPred.1
        (x.measurable_foldl_child measurableSet_setOf_isFinite)).not
  exact measurable_keptTree.comp (measurable_id.prodMk hkeep)

end TauCeti.LocallyFiniteTree
