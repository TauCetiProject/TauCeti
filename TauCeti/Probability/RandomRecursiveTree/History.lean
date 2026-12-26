/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Arborescence
public import Mathlib.Logic.Function.DependsOn
public import TauCeti.MeasureTheory.Constructions.Cylinder.Events

/-!
# Histories of growing recursive trees

A recursive tree grows from its root `0` by attaching one new vertex at each step, the vertices
being labelled in order of birth. Such a growth is recorded by a *history*
`h : TauCeti.RandomRecursiveTree.History`, the sequence whose entry `h n ∈ {0, …, n}` is the
parent of the vertex `n + 1`. Every model of random recursive trees and preferential attachment
on birth labels is a probability measure on histories, so this file provides the deterministic
combinatorics shared by all of them.

The undirected tree `h.tree n` on the labels `0, …, n` joins every positive label to its parent.
Since parents have smaller labels, iterating the parent map leads every label to the root. We
prove that `h.tree n` is a tree, that the distance from the root to `i` is the number
`h.depth i` of positive labels on the ancestral line of `i`, and that the degree of `i` is its
number of children `h.children n i`, plus one for the edge to its parent when `i ≠ 0`.

Each positive vertex has a unique smaller neighbour, its parent, so the tree at time `n`
determines the first `n` entries of the history; conversely the tree, the child counts at time
`n` and the depth of `i` depend only on the entries before `n`, respectively `i`. In particular
the depths and child counts are measurable for the product σ-algebra on histories, the setting
in which the growth laws are probability measures.

## Main definitions

* `TauCeti.RandomRecursiveTree.History`: sequences of parents, entry `n` in `Fin (n + 1)`.
* `TauCeti.RandomRecursiveTree.History.parent`: the parent of a label, the root being fixed.
* `TauCeti.RandomRecursiveTree.History.depth`: the number of positive labels among the first `i`
  iterates of the parent map at `i`.
* `TauCeti.RandomRecursiveTree.History.children`: the number of children of `i` at time `n`.
* `TauCeti.RandomRecursiveTree.History.tree`: the tree on the labels `0, …, n`.

## Main results

* `TauCeti.RandomRecursiveTree.History.isTree_tree`: `h.tree n` is a tree.
* `TauCeti.RandomRecursiveTree.History.dist_tree_zero`: graph distance to the root is the depth.
* `TauCeti.RandomRecursiveTree.History.degree_tree`: the degree of a label is its number of
  children, plus one away from the root.
* `TauCeti.RandomRecursiveTree.History.tree_eq_tree_iff`: two histories give the same tree at
  time `n` exactly when their first `n` entries agree.
* `TauCeti.RandomRecursiveTree.History.sum_children`: the child counts at time `n` add up to `n`.
* `TauCeti.RandomRecursiveTree.History.measurable_depth`,
  `TauCeti.RandomRecursiveTree.History.measurable_children`: measurability in the history.

## References

* N. Curien, *A random walk among random graphs*, version 1 (2024), Chapter X.
* M. Drmota, *Random Trees. An Interplay between Combinatorics and Probability*, Springer, 2009,
  §1.3.
-/

public section

open Finset Function

namespace TauCeti.RandomRecursiveTree

/-- A history of a growing recursive tree: entry `n` is the parent, among the labels
`0, …, n`, of the vertex `n + 1`. -/
abbrev History := (n : ℕ) → Fin (n + 1)

namespace History

variable {g h : History} {n i : ℕ}

/-- The parent of a label: the label `i + 1` has parent `h i`, and the root `0` is its own
parent. -/
def parent (h : History) : ℕ → ℕ
  | 0 => 0
  | i + 1 => h i

/-- The root is its own parent. -/
@[simp]
theorem parent_zero (h : History) : h.parent 0 = 0 := (rfl)

/-- The parent of `i + 1` is the entry `h i` of the history. -/
@[simp]
theorem parent_succ (h : History) (i : ℕ) : h.parent (i + 1) = h i := (rfl)

/-- Every positive label has a smaller parent. -/
theorem parent_lt (h : History) (hi : i ≠ 0) : h.parent i < i := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  simpa using (h i).isLt

/-- No label has a larger parent. -/
theorem parent_le (h : History) (i : ℕ) : h.parent i ≤ i := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp
  · exact (h.parent_lt hi).le

/-- After `j` parent steps from `i` the label is at most `i - j`. -/
theorem iterate_parent_le (h : History) (i j : ℕ) : h.parent^[j] i ≤ i - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iterate_succ_apply']
    rcases eq_or_ne (h.parent^[j] i) 0 with h0 | h0
    · simp [h0]
    · have := h.parent_lt h0
      omega

/-- The depth of `i`: the number of positive labels among the iterates
`i, parent i, …, parent^[i - 1] i` of the parent map. These are the vertices other than the
root on the ancestral line of `i`. -/
def depth (h : History) (i : ℕ) : ℕ :=
  #{j ∈ range i | h.parent^[j] i ≠ 0}

/-- Counting the positive iterates over any range containing `range i` gives the depth. -/
private theorem depth_eq_card_filter (h : History) {i m : ℕ} (him : i ≤ m) :
    h.depth i = #{j ∈ range m | h.parent^[j] i ≠ 0} := by
  rw [depth]
  congr 1
  ext j
  simp only [mem_filter, mem_range]
  have := h.iterate_parent_le i j
  constructor
  · rintro ⟨hj, hne⟩
    exact ⟨by omega, hne⟩
  · rintro ⟨_, hne⟩
    exact ⟨by omega, hne⟩

/-- The root has depth zero. -/
@[simp]
theorem depth_zero (h : History) : h.depth 0 = 0 := by
  simp [depth]

/-- A positive label lies one level below its parent. -/
theorem depth_of_ne_zero (h : History) (hi : i ≠ 0) :
    h.depth i = h.depth (h.parent i) + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
  rw [depth, card_filter, sum_range_succ', h.depth_eq_card_filter
    (show h.parent (k + 1) ≤ k from Nat.lt_succ_iff.mp (h.parent_lt hi)), card_filter]
  simp [iterate_succ_apply]

/-- The label `i + 1` lies one level below its parent `h i`. -/
@[simp]
theorem depth_succ (h : History) (i : ℕ) : h.depth (i + 1) = h.depth (h i) + 1 :=
  h.depth_of_ne_zero i.succ_ne_zero

/-- The depth of `i` is at most `i`, since labels decrease along ancestral lines. -/
theorem depth_le (h : History) (i : ℕ) : h.depth i ≤ i := by
  simpa [depth] using card_filter_le (range i) _

/-- Only the root has depth zero. -/
@[simp]
theorem depth_eq_zero_iff (h : History) : h.depth i = 0 ↔ i = 0 := by
  refine ⟨fun hd ↦ ?_, fun hi ↦ hi ▸ h.depth_zero⟩
  by_contra hi
  rw [h.depth_of_ne_zero hi] at hd
  omega

/-- The depth of `i` depends only on the entries of the history before `i`. -/
theorem dependsOn_depth (i : ℕ) : DependsOn (fun h : History ↦ h.depth i) (Set.Iio i) := by
  intro g h hgh
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases i with _ | k
    · simp
    · have hk : g k = h k := hgh k (Set.mem_Iio.mpr k.lt_succ_self)
      simp only [depth_succ, hk]
      congr 1
      exact ih _ (Nat.lt_succ_of_le (Nat.lt_succ_iff.mp (h k).isLt))
        fun j hj ↦ hgh j (Set.mem_Iio.mpr (lt_trans (Set.mem_Iio.mp hj) (h k).isLt))

/-- The depth of a fixed label is a measurable function of the history. -/
theorem measurable_depth (i : ℕ) : Measurable fun h : History ↦ h.depth i :=
  (dependsOn_depth i).measurable (Set.finite_Iio i)

/-- The number of children of the label `i` among the labels `1, …, n`, that is, in the tree
at time `n`. It vanishes when `i` is not yet born or has no children. -/
def children (h : History) (n i : ℕ) : ℕ :=
  #{k ∈ range n | (h k : ℕ) = i}

/-- Before the first step there are no children. -/
@[simp]
theorem children_zero (h : History) (i : ℕ) : h.children 0 i = 0 := by
  simp [children]

/-- Step `n + 1` gives one more child to the parent `h n` of the new label. -/
theorem children_succ (h : History) (n i : ℕ) :
    h.children (n + 1) i = h.children n i + if (h n : ℕ) = i then 1 else 0 := by
  rw [children, children, range_add_one, filter_insert]
  split_ifs with hn
  · rw [card_insert_of_notMem (by simp)]
  · rfl

/-- Up to the time `i` of its birth, and before it, the label `i` has no children. -/
theorem children_eq_zero_of_le (h : History) (hni : n ≤ i) : h.children n i = 0 := by
  rw [children, card_eq_zero, filter_eq_empty_iff]
  intro k hk
  have := (h k).isLt
  simp only [mem_range] at hk
  omega

/-- No label has more than `n` children at time `n`. -/
theorem children_le (h : History) (n i : ℕ) : h.children n i ≤ n := by
  simpa [children] using card_filter_le (range n) _

/-- From the first step on, the root has at least one child: the first edge is forced. -/
theorem one_le_children_zero_right (h : History) (hn : n ≠ 0) : 1 ≤ h.children n 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [children_succ]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [children_succ]
    omega

/-- The tree at time `n` has `n` edges: the child counts of the labels `0, …, n` add up to
`n`. -/
theorem sum_children (h : History) (n : ℕ) : ∑ i ∈ range (n + 1), h.children n i = n := by
  have hmaps : ∀ k ∈ range n, (h k : ℕ) ∈ range (n + 1) := fun k hk ↦ by
    have := (h k).isLt
    rw [mem_range] at hk ⊢
    omega
  simpa [children] using (card_eq_sum_card_fiberwise hmaps).symm

/-- The child counts at time `n` depend only on the first `n` entries of the history. -/
theorem dependsOn_children (n i : ℕ) :
    DependsOn (fun h : History ↦ h.children n i) (Set.Iio n) := by
  intro g h hgh
  simp only [children]
  congr 1
  refine filter_congr fun k hk ↦ ?_
  rw [hgh k (Set.mem_Iio.mpr (mem_range.mp hk))]

/-- The number of children of a fixed label at a fixed time is a measurable function of the
history. -/
theorem measurable_children (n i : ℕ) : Measurable fun h : History ↦ h.children n i :=
  (dependsOn_children n i).measurable (Set.finite_Iio n)

/-- The parent map restricted to the labels `0, …, n`. -/
def parentFin (h : History) (n : ℕ) (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨h.parent i, (h.parent_le i).trans_lt i.isLt⟩

/-- The restricted parent map agrees with the parent map on labels. -/
@[simp]
theorem coe_parentFin (h : History) (n : ℕ) (i : Fin (n + 1)) :
    (h.parentFin n i : ℕ) = h.parent i := (rfl)

/-- The restricted parent map is an arborescence converging to the root. -/
theorem isArborescence_parentFin (h : History) (n : ℕ) : IsArborescence 0 (h.parentFin n) := by
  refine isArborescence_def.mpr ⟨Fin.ext (by simp), fun i ↦ ⟨i, Fin.ext ?_⟩⟩
  have hit : ∀ j, ((h.parentFin n)^[j] i : ℕ) = h.parent^[j] i := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [iterate_succ_apply', iterate_succ_apply', coe_parentFin, ih]
  have := h.iterate_parent_le i i
  rw [hit]
  simp only [Fin.val_zero]
  omega

/-- The tree at time `n`: the labels `0, …, n`, with every positive label joined to its
parent. -/
def tree (h : History) (n : ℕ) : SimpleGraph (Fin (n + 1)) :=
  parentGraph 0 (h.parentFin n)

/-- The tree at time `n` is the parent graph of the restricted parent map. -/
theorem tree_def (h : History) (n : ℕ) : h.tree n = parentGraph 0 (h.parentFin n) := (rfl)

/-- Two labels are adjacent in the tree exactly when one of them is positive and has the other
as its parent. -/
@[simp]
theorem tree_adj {i j : Fin (n + 1)} :
    (h.tree n).Adj i j ↔ (j ≠ 0 ∧ h.parent j = i) ∨ (i ≠ 0 ∧ h.parent i = j) := by
  rw [tree_def, parentGraph_adj]
  simp only [ne_eq, Fin.ext_iff, coe_parentFin, Fin.val_zero]
  constructor
  · rintro ⟨_, h1 | h2⟩
    · exact .inr h1
    · exact .inl h2
  · rintro (⟨hj, hji⟩ | ⟨hi, hij⟩)
    · exact ⟨fun hij ↦ (h.parent_lt hj).ne (hji.trans hij), .inr ⟨hj, hji⟩⟩
    · exact ⟨fun hij' ↦ (h.parent_lt hi).ne (hij.trans hij'.symm), .inl ⟨hi, hij⟩⟩

/-- Adjacency in the tree is decided by comparing parents. -/
instance (h : History) (n : ℕ) : DecidableRel (h.tree n).Adj :=
  fun _ _ ↦ decidable_of_iff _ tree_adj.symm

/-- **The tree property.** The graph of a history at time `n` is a tree. -/
theorem isTree_tree (h : History) (n : ℕ) : (h.tree n).IsTree :=
  (h.isArborescence_parentFin n).isTree_parentGraph

/-- **Depth is distance to the root.** In the tree at time `n`, the graph distance from the
root to `i` is the depth of `i`. -/
@[simp]
theorem dist_tree_zero (h : History) (n : ℕ) (i : Fin (n + 1)) :
    (h.tree n).dist 0 i = h.depth i := by
  rw [tree_def]
  exact dist_parentGraph_root (r := 0) (p := h.parentFin n) (d := fun j ↦ h.depth j) (by simp)
    (fun j hj ↦ by simpa using h.depth_of_ne_zero (Fin.val_ne_zero_iff.mpr hj)) i

/-- The children of `i` at time `n` are the positive labels `u ≤ n` whose parent is `i`. -/
private theorem card_filter_parentFin (h : History) (n : ℕ) (i : Fin (n + 1)) :
    #{u : Fin (n + 1) | u ≠ 0 ∧ h.parentFin n u = i} = h.children n i := by
  rw [children]
  symm
  refine card_bij' (fun k hk ↦ ⟨k + 1, by simp only [mem_filter, mem_range] at hk; omega⟩)
    (fun u _ ↦ u.val - 1) (fun k hk ↦ ?_) (fun u hu ↦ ?_) (fun k _ ↦ by simp) (fun u hu ↦ ?_)
  · simp only [mem_filter, mem_range] at hk
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h0 ↦ by simpa using congrArg Fin.val h0, Fin.ext ?_⟩
    simpa using hk.2
  · simp only [mem_filter, mem_univ, true_and, ← Fin.val_ne_zero_iff, Fin.ext_iff,
      coe_parentFin] at hu
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hu.1
    have := u.isLt
    rw [hk, parent_succ] at hu
    simp only [mem_filter, mem_range, hk]
    exact ⟨by omega, hu.2⟩
  · simp only [mem_filter, mem_univ, true_and, ← Fin.val_ne_zero_iff] at hu
    exact Fin.ext (by simp only; omega)

/-- **Degrees.** In the tree at time `n`, the degree of `i` is its number of children, plus one
for the edge to its parent when `i` is not the root. -/
@[simp]
theorem degree_tree (h : History) (n : ℕ) (i : Fin (n + 1)) :
    (h.tree n).degree i = h.children n i + if i = 0 then 0 else 1 := by
  -- `rw [tree_def]` would also have to rewrite the `Fintype` instance on the neighbour set, so
  -- we transport that instance to the parent graph instead.
  let : Fintype ((parentGraph 0 (h.parentFin n)).neighborSet i) :=
    inferInstanceAs (Fintype ((h.tree n).neighborSet i))
  rw [← h.card_filter_parentFin]
  exact (h.isArborescence_parentFin n).degree_parentGraph i

/-- **Recovering the history from the tree.** Two histories give the same tree at time `n`
exactly when their first `n` entries agree. Indeed `i + 1` has a unique smaller neighbour, its
parent. -/
theorem tree_eq_tree_iff : g.tree n = h.tree n ↔ ∀ k < n, g k = h k := by
  constructor
  · intro hgh k hk
    have := congrFun ((g.isArborescence_parentFin n).eq_of_parentGraph_le
      (h.isArborescence_parentFin n).apply_root hgh.le) ⟨k + 1, by omega⟩
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  · intro hgh
    rw [tree_def, tree_def]
    congr 1
    funext i
    refine Fin.ext ?_
    rcases i with ⟨_ | k, hk⟩
    · simp
    · simp [hgh k (by omega)]

/-- The tree at time `n` depends only on the first `n` entries of the history. -/
theorem dependsOn_tree (n : ℕ) : DependsOn (fun h : History ↦ h.tree n) (Set.Iio n) :=
  fun _ _ hgh ↦ tree_eq_tree_iff.mpr fun k hk ↦ hgh k hk

end History

end TauCeti.RandomRecursiveTree
