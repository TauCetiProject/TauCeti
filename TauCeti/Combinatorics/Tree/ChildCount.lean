/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.LocallyFinite
import Mathlib.MeasureTheory.Group.Arithmetic
import TauCeti.MeasureTheory.MeasurableSpace.Eval

/-!
# Counting the children of the root whose subtree has a given property

For a set `A` of locally finite plane trees, `T.childCount A` is the number of children of the root
of `T` whose subtree lies in `A`. Properties of trees that are decided at the root by how many of
the children have them, such as being infinite or containing a `d`-ary subtree, are recursions for
this number. For the Bienaymé–Galton–Watson tree its law is the binomial thinning of the offspring
law (`MeasureTheory.Measure.IsBGW.map_childCount`, in
`TauCeti.Probability.GaltonWatson.ChildCount`).

## Main definitions

* `TauCeti.LocallyFiniteTree.childCount T A`: the number of children of the root of `T` whose
  subtree lies in `A`.

## Main statements

* `TauCeti.LocallyFiniteTree.le_childCount_iInter_iff`: for a decreasing sequence `A n`, at least
  `d` children have their subtree in every `A n` as soon as, for each `n`, at least `d` children
  have their subtree in `A n`. This is the compactness coming from local finiteness.
* `TauCeti.LocallyFiniteTree.measurable_childCount`: for a measurable set `A`, the count is a
  measurable function of the tree.
-/

public section

namespace TauCeti.LocallyFiniteTree

variable (T : LocallyFiniteTree) {A B : Set LocallyFiniteTree}

/-- The number of children of the root of `T` whose subtree lies in `A`. -/
noncomputable def childCount (A : Set LocallyFiniteTree) : ℕ :=
  {j | j ∈ Finset.Icc 1 T.rootDegree ∧ T.child j ∈ A}.ncard

/-- Unfolding `TauCeti.LocallyFiniteTree.childCount`. -/
theorem childCount_def (A : Set LocallyFiniteTree) :
    T.childCount A = {j | j ∈ Finset.Icc 1 T.rootDegree ∧ T.child j ∈ A}.ncard := (rfl)

/-- The count as the cardinality of a filtered finset. -/
theorem childCount_eq_card_filter (A : Set LocallyFiniteTree) [DecidablePred (T.child · ∈ A)] :
    T.childCount A = {j ∈ Finset.Icc 1 T.rootDegree | T.child j ∈ A}.card := by
  rw [childCount_def, ← Set.ncard_coe_finset, Finset.coe_filter]

/-- Every child of the root has its subtree in the set of all trees. -/
@[simp] theorem childCount_univ : T.childCount Set.univ = T.rootDegree := by
  classical simp [childCount_eq_card_filter]

/-- No child of the root has its subtree in the empty set. -/
@[simp] theorem childCount_empty : T.childCount ∅ = 0 := by
  classical simp [childCount_eq_card_filter]

/-- The count is monotone in the set of trees. -/
@[gcongr] theorem childCount_mono (h : A ⊆ B) : T.childCount A ≤ T.childCount B :=
  Set.ncard_le_ncard (fun _ hj ↦ ⟨hj.1, h hj.2⟩)
    ((Finset.Icc 1 T.rootDegree).finite_toSet.subset fun _ hj ↦ hj.1)

/-- The count is at most the number of children of the root. -/
theorem childCount_le_rootDegree (A : Set LocallyFiniteTree) : T.childCount A ≤ T.rootDegree :=
  (T.childCount_mono A.subset_univ).trans_eq T.childCount_univ

/-- Some child of the root has its subtree in `A` exactly when the count is not zero. -/
theorem childCount_ne_zero_iff :
    T.childCount A ≠ 0 ↔ ∃ j ∈ Finset.Icc 1 T.rootDegree, T.child j ∈ A := by
  classical simp [childCount_eq_card_filter, Finset.filter_eq_empty_iff, and_assoc]

/-- **Compactness.** For a decreasing sequence `A n` of sets of trees, at least `d` children of the
root have their subtree in all the sets `A n` exactly when, for every `n`, at least `d` children
have their subtree in `A n`: the root has finitely many children, so the sets of these children
are eventually constant. -/
theorem le_childCount_iInter_iff {A : ℕ → Set LocallyFiniteTree} (hA : Antitone A) {d : ℕ} :
    d ≤ T.childCount (⋂ n, A n) ↔ ∀ n, d ≤ T.childCount (A n) := by
  refine ⟨fun h n ↦ h.trans (T.childCount_mono (Set.iInter_subset A n)), fun h ↦ ?_⟩
  -- from some index `N` on, a subtree at a child of the root in `A N` lies in every `A m`
  have hev (j : ℕ) : ∀ᶠ n in Filter.atTop, T.child j ∈ A n → T.child j ∈ ⋂ m, A m := by
    by_cases hj : ∀ m, T.child j ∈ A m
    · exact .of_forall fun _ _ ↦ Set.mem_iInter.2 hj
    · obtain ⟨m, hm⟩ := not_forall.1 hj
      filter_upwards [Filter.eventually_ge_atTop m] with n hn hjn
      exact absurd (hA hn hjn) hm
  obtain ⟨N, hN⟩ :=
    ((Filter.eventually_all_finset (Finset.Icc 1 T.rootDegree)).2 fun j _ ↦ hev j).exists
  exact (h N).trans (Set.ncard_le_ncard (fun j hj ↦ ⟨hj.1, hN j hj.1 hj.2⟩)
    ((Finset.Icc 1 T.rootDegree).finite_toSet.subset fun _ hj ↦ hj.1))

/-- For a measurable set `A` of trees, the number of children of the root whose subtree lies in `A`
is a measurable function of the tree. -/
theorem measurable_childCount (hA : MeasurableSet A) : Measurable fun T ↦ childCount T A := by
  classical
  simp only [childCount_eq_card_filter, Finset.card_filter]
  exact Measurable.eval_index
    (g := fun (T : LocallyFiniteTree) k ↦ ∑ j ∈ Finset.Icc 1 k, if T.child j ∈ A then 1 else 0)
    (Measurable.of_eval fun k ↦ Finset.measurable_fun_sum _ fun j _ ↦
      measurable_const.ite (measurable_child j hA) measurable_const) measurable_rootDegree

end TauCeti.LocallyFiniteTree
