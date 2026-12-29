/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.Combinatorics.Tree.ChildCount
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# `d`-ary subtrees at the root of a locally finite plane tree

A locally finite plane tree has a *`d`-ary subtree at the root* when some set of its vertices
contains the root and at least `d` children of each of its elements. For `d = 1` this says that the
tree is infinite, and for `d ≥ 1` it implies that the tree is infinite. For `d = 0` it holds for
every tree, with the root alone as the set.

The condition is the conjunction of its approximations of finite height. The tree has a `d`-ary
subtree *of height `n`* at the root when `n = 0`, or when at least `d` children of the root have in
their subtree a `d`-ary subtree of height `n - 1`. By local finiteness, for every `d`, a tree with
`d`-ary subtrees of every height at the root has a `d`-ary subtree at the root, and hence the
property is itself recursive over the children of the root.

## Main definitions

* `TauCeti.LocallyFiniteTree.HasRootedArySubtree T d`: some set of vertices of `T` contains the
  root and at least `d` children of each of its elements.
* `TauCeti.LocallyFiniteTree.HasRootedArySubtreeOfHeight T d n`: the same up to height `n`, defined
  by recursion over the children of the root.

## Main statements

* `TauCeti.LocallyFiniteTree.hasRootedArySubtree_iff_forall_height`: a tree has a `d`-ary subtree at
  the root exactly when it has one of every height.
* `TauCeti.LocallyFiniteTree.hasRootedArySubtree_iff_le_childCount`: a tree has a `d`-ary subtree at
  the root exactly when the subtrees at at least `d` children of the root have one.
* `TauCeti.LocallyFiniteTree.hasRootedArySubtree_one_iff`: for `d = 1` the property is that the tree
  is infinite.
* `TauCeti.LocallyFiniteTree.measurableSet_setOf_hasRootedArySubtree`: the set of trees with a
  `d`-ary subtree at the root is measurable.
* `MeasureTheory.Measure.tendsto_measureReal_hasRootedArySubtreeOfHeight`: under a finite measure on
  trees, the masses of the trees with a `d`-ary subtree of height `n` converge to that of the trees
  with a `d`-ary subtree.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  Theorem 5.29 and its proof, pp. 158–159.
-/

public section

namespace TauCeti.LocallyFiniteTree

variable {T : LocallyFiniteTree} {d e : ℕ}

/-- `T` has a *`d`-ary subtree at the root*: some set of vertices of `T` contains the root, and each
of its elements has at least `d` children in the set. -/
def HasRootedArySubtree (T : LocallyFiniteTree) (d : ℕ) : Prop :=
  ∃ S : Set (List ℕ), [] ∈ S ∧ ∀ x ∈ S, T.IsVertex x ∧
    d ≤ {j | j ∈ Finset.Icc 1 (T.val x) ∧ x ++ [j] ∈ S}.ncard

/-- Unfolding `TauCeti.LocallyFiniteTree.HasRootedArySubtree`. -/
theorem hasRootedArySubtree_iff : T.HasRootedArySubtree d ↔
    ∃ S : Set (List ℕ), [] ∈ S ∧ ∀ x ∈ S, T.IsVertex x ∧
      d ≤ {j | j ∈ Finset.Icc 1 (T.val x) ∧ x ++ [j] ∈ S}.ncard :=
  Iff.rfl

/-- `T` has a *`d`-ary subtree of height `n` at the root*: this always holds for `n = 0`, and for
`n + 1` it means that at least `d` children of the root have in their subtree a `d`-ary subtree of
height `n` at the root. -/
def HasRootedArySubtreeOfHeight : LocallyFiniteTree → ℕ → ℕ → Prop
  | _, _, 0 => True
  | T, d, n + 1 => d ≤ T.childCount {S | HasRootedArySubtreeOfHeight S d n}

/-- Every tree has a `d`-ary subtree of height `0`. -/
@[simp] theorem hasRootedArySubtreeOfHeight_zero (T : LocallyFiniteTree) (d : ℕ) :
    T.HasRootedArySubtreeOfHeight d 0 := by
  rw [HasRootedArySubtreeOfHeight]
  trivial

/-- `T` has a `d`-ary subtree of height `n + 1` at the root exactly when the subtrees at at least
`d` children of the root have one of height `n`. -/
theorem hasRootedArySubtreeOfHeight_succ {n : ℕ} : T.HasRootedArySubtreeOfHeight d (n + 1) ↔
    d ≤ T.childCount {S | S.HasRootedArySubtreeOfHeight d n} := by
  rw [HasRootedArySubtreeOfHeight]

/-- The trees with a `d`-ary subtree of height `n` at the root decrease with `n`. -/
theorem antitone_setOf_hasRootedArySubtreeOfHeight (d : ℕ) :
    Antitone fun n ↦ {T : LocallyFiniteTree | T.HasRootedArySubtreeOfHeight d n} := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero => exact fun T _ ↦ T.hasRootedArySubtreeOfHeight_zero d
  | succ n ih =>
    intro T hT
    exact hasRootedArySubtreeOfHeight_succ.2
      ((hasRootedArySubtreeOfHeight_succ.1 hT).trans (T.childCount_mono ih))

/-- **Compactness for `d`-ary subtrees.** A locally finite tree has a `d`-ary subtree at the root
exactly when it has one of every finite height. -/
theorem hasRootedArySubtree_iff_forall_height :
    T.HasRootedArySubtree d ↔ ∀ n, T.HasRootedArySubtreeOfHeight d n := by
  constructor
  · rintro ⟨S, hroot, hS⟩ n
    -- the subtree at every element of `S` has a `d`-ary subtree of height `n`
    suffices h : ∀ x ∈ S, (x.foldl child T).HasRootedArySubtreeOfHeight d n from h [] hroot
    induction n with
    | zero => exact fun x _ ↦ hasRootedArySubtreeOfHeight_zero _ d
    | succ n ih =>
      intro x hx
      rw [hasRootedArySubtreeOfHeight_succ, childCount_foldl_child]
      exact (hS x hx).2.trans (Set.ncard_le_ncard (fun j hj ↦ ⟨hj.1, ih _ hj.2⟩)
        ((Finset.Icc 1 (T.val x)).finite_toSet.subset fun _ hj ↦ hj.1))
  · intro h
    -- take the vertices whose subtree has a `d`-ary subtree of every height
    refine ⟨{x | T.IsVertex x ∧ ∀ n, (x.foldl child T).HasRootedArySubtreeOfHeight d n},
      ⟨T.isVertex_nil, h⟩, fun x hx ↦ ⟨hx.1, ?_⟩⟩
    have hd := ((x.foldl child T).le_childCount_iInter_iff
      (antitone_setOf_hasRootedArySubtreeOfHeight d)).2
      fun n ↦ hasRootedArySubtreeOfHeight_succ.1 (hx.2 (n + 1))
    rw [childCount_foldl_child] at hd
    refine hd.trans (Set.ncard_le_ncard (fun j hj ↦ ⟨hj.1, ?_, Set.mem_iInter.1 hj.2⟩)
      ((Finset.Icc 1 (T.val x)).finite_toSet.subset fun _ hj ↦ hj.1))
    exact isVertex_append_singleton.2 ⟨hx.1, Finset.mem_Icc.1 hj.1⟩

/-- The set of trees with a `d`-ary subtree at the root is the intersection over `n` of the sets of
trees with one of height `n`. -/
theorem setOf_hasRootedArySubtree_eq_iInter (d : ℕ) :
    {T : LocallyFiniteTree | T.HasRootedArySubtree d} =
      ⋂ n, {T : LocallyFiniteTree | T.HasRootedArySubtreeOfHeight d n} := by
  ext T
  simp [hasRootedArySubtree_iff_forall_height]

/-- **Recursion over the children of the root.** A tree has a `d`-ary subtree at the root exactly
when the subtrees at at least `d` children of the root have one. -/
theorem hasRootedArySubtree_iff_le_childCount :
    T.HasRootedArySubtree d ↔ d ≤ T.childCount {S | S.HasRootedArySubtree d} := by
  rw [setOf_hasRootedArySubtree_eq_iInter,
    T.le_childCount_iInter_iff (antitone_setOf_hasRootedArySubtreeOfHeight d),
    hasRootedArySubtree_iff_forall_height]
  simp only [← hasRootedArySubtreeOfHeight_succ]
  refine ⟨fun h n ↦ h (n + 1), fun h n ↦ ?_⟩
  cases n with
  | zero => exact T.hasRootedArySubtreeOfHeight_zero d
  | succ n => exact h n

/-- Every tree has a `0`-ary subtree at the root, the root alone. -/
@[simp] theorem hasRootedArySubtree_zero (T : LocallyFiniteTree) : T.HasRootedArySubtree 0 :=
  hasRootedArySubtree_iff_le_childCount.2 (Nat.zero_le _)

/-- A `d`-ary subtree at the root is also an `e`-ary one for `e ≤ d`. -/
theorem HasRootedArySubtree.mono (h : T.HasRootedArySubtree d) (hed : e ≤ d) :
    T.HasRootedArySubtree e := by
  obtain ⟨S, hroot, hS⟩ := h
  exact ⟨S, hroot, fun x hx ↦ ⟨(hS x hx).1, hed.trans (hS x hx).2⟩⟩

/-- A tree with a `d`-ary subtree at the root has at least `d` children of the root. -/
theorem HasRootedArySubtree.le_rootDegree (h : T.HasRootedArySubtree d) : d ≤ T.rootDegree :=
  (hasRootedArySubtree_iff_le_childCount.1 h).trans (T.childCount_le_rootDegree _)

/-- A tree has a `1`-ary subtree of height `n` at the root exactly when it reaches
generation `n`. -/
theorem hasRootedArySubtreeOfHeight_one_iff {n : ℕ} :
    T.HasRootedArySubtreeOfHeight 1 n ↔ T.generationSize n ≠ 0 := by
  induction n generalizing T with
  | zero => simp
  | succ n ih =>
    simp only [hasRootedArySubtreeOfHeight_succ, ih, Nat.one_le_iff_ne_zero,
      childCount_ne_zero_iff, generationSize_succ, Set.mem_ofPred_eq, ne_eq,
      Finset.sum_eq_zero_iff, not_forall, exists_prop]

/-- A tree has a `1`-ary subtree at the root, that is, an infinite line of descent of the root,
exactly when it is infinite. -/
@[simp] theorem hasRootedArySubtree_one_iff : T.HasRootedArySubtree 1 ↔ ¬T.IsFinite := by
  simp [hasRootedArySubtree_iff_forall_height, hasRootedArySubtreeOfHeight_one_iff,
    isFinite_iff_exists_generationSize_eq_zero]

/-- The complete `b`-ary tree has a `d`-ary subtree at the root exactly when `d ≤ b`. -/
@[simp] theorem hasRootedArySubtree_prune_const {b : ℕ} :
    (prune fun _ ↦ b).HasRootedArySubtree d ↔ d ≤ b := by
  refine ⟨fun h ↦ by simpa using h.le_rootDegree, fun h ↦ ?_⟩
  refine ⟨{x | (prune fun _ ↦ b).IsVertex x}, isVertex_nil, fun x hx ↦ ⟨hx, ?_⟩⟩
  have hval : (prune fun _ ↦ b).val x = b := by
    rw [val_prune_apply, ite_eq_left (isVertex_prune.1 hx)]
  have hset : {j | j ∈ Finset.Icc 1 ((prune fun _ ↦ b).val x) ∧
      x ++ [j] ∈ {x | (prune fun _ ↦ b).IsVertex x}} = Finset.Icc 1 b := by
    ext j
    simp only [Set.mem_ofPred_eq, isVertex_append_singleton, hval, Finset.mem_Icc,
      Finset.coe_Icc, Set.mem_Icc]
    exact ⟨fun hj ↦ hj.1, fun hj ↦ ⟨hj, hx, hj⟩⟩
  rw [hset, Set.ncard_coe_finset, Nat.card_Icc]
  exact h

/-! ### Measurability -/

/-- The set of trees with a `d`-ary subtree of height `n` at the root is measurable. -/
theorem measurableSet_setOf_hasRootedArySubtreeOfHeight (d n : ℕ) :
    MeasurableSet {T : LocallyFiniteTree | T.HasRootedArySubtreeOfHeight d n} := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [hasRootedArySubtreeOfHeight_succ]
    exact measurableSet_le measurable_const (measurable_childCount ih)

/-- The set of trees with a `d`-ary subtree at the root is measurable. -/
theorem measurableSet_setOf_hasRootedArySubtree (d : ℕ) :
    MeasurableSet {T : LocallyFiniteTree | T.HasRootedArySubtree d} := by
  rw [setOf_hasRootedArySubtree_eq_iInter]
  exact .iInter (measurableSet_setOf_hasRootedArySubtreeOfHeight d)

end TauCeti.LocallyFiniteTree

namespace MeasureTheory.Measure

open Filter TauCeti TauCeti.LocallyFiniteTree

/-- For a finite measure on locally finite plane trees, the masses of the trees with a `d`-ary
subtree of height `n` at the root converge to the mass of the trees with a `d`-ary subtree at the
root. -/
theorem tendsto_measureReal_hasRootedArySubtreeOfHeight (μ : Measure LocallyFiniteTree)
    [IsFiniteMeasure μ] (d : ℕ) :
    Tendsto (fun n ↦ μ.real {T | T.HasRootedArySubtreeOfHeight d n}) atTop
      (nhds (μ.real {T | T.HasRootedArySubtree d})) := by
  rw [setOf_hasRootedArySubtree_eq_iInter]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iInter_atTop
    (fun n ↦ (measurableSet_setOf_hasRootedArySubtreeOfHeight d n).nullMeasurableSet)
    (antitone_setOf_hasRootedArySubtreeOfHeight d) ⟨0, measure_ne_top _ _⟩)

end MeasureTheory.Measure
