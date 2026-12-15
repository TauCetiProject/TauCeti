/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Basic

/-!
# Leaf count and truncation of rooted trees

A leaf of a rooted tree is a vertex with no children. This file counts the leaves of a Butcher
tree and defines the truncation of a tree at a radius `r`: the tree of the vertices at depth at
most `r`, in which each vertex at depth `r` becomes a leaf.

## Main declarations

* `TauCeti.OrderedTree.orderedLeaves`: the number of leaves of an ordered tree.
* `TauCeti.ButcherTree.leafCount`: the number of leaves of a rooted tree.
* `TauCeti.ButcherTree.trunc r t`: the truncation of `t` at depth `r`.

## Main results

* `TauCeti.ButcherTree.leafCount_mk`: the leaf count does not depend on the representative.
* `TauCeti.ButcherTree.leafCount_node_zero`, `TauCeti.ButcherTree.leafCount_node_of_ne_zero`:
  the single vertex has one leaf, and for `s ≠ 0` the leaves of `[t₁, ..., t_m]` are the leaves of
  `t₁, ..., t_m`.
* `TauCeti.ButcherTree.one_le_leafCount`, `TauCeti.ButcherTree.leafCount_le_order`:
  `1 ≤ L(t) ≤ |t|` for the leaf count `L(t)` and the order `|t|`.
* `TauCeti.ButcherTree.trunc_trunc`: the truncation at `r` of the truncation at `s` is the
  truncation at `min r s`.

## References

* [HM] B. Haas and G. Miermont, [*Scaling limits of Markov branching trees with applications to
  Galton-Watson and random unordered trees*](https://arxiv.org/pdf/1003.3632v3),
  arXiv:1003.3632v3, §1.1.
* [P] C. Pagnard,
  [*Local limits of Markov Branching trees and their volume growth*](https://arxiv.org/pdf/1608.06968v1),
  arXiv:1608.06968v1, §2.1.
-/

public section

open Finset Function

namespace TauCeti

namespace OrderedTree

/-- The number of leaves of an ordered tree: one for a root with no children, and the sum over
the children otherwise. -/
def orderedLeaves : OrderedTree → ℕ
  | .node m c => if m = 0 then 1 else ∑ i, orderedLeaves (c i)

/-- The defining equation of `TauCeti.OrderedTree.orderedLeaves`. -/
@[simp] theorem orderedLeaves_node (m : ℕ) (ch : Fin m → OrderedTree) :
    (node m ch).orderedLeaves = if m = 0 then 1 else ∑ i, (ch i).orderedLeaves := (rfl)

/-- An ordered tree has at least one leaf. -/
theorem one_le_orderedLeaves (τ : OrderedTree) : 1 ≤ τ.orderedLeaves := by
  induction τ with
  | node m ch ih =>
    rw [orderedLeaves_node]
    split_ifs with hm
    · exact le_rfl
    · have i : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      exact (ih i).trans (Finset.single_le_sum (f := fun k ↦ (ch k).orderedLeaves)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

/-- An ordered tree has at most as many leaves as vertices. -/
theorem orderedLeaves_le_order (τ : OrderedTree) : τ.orderedLeaves ≤ τ.order := by
  induction τ with
  | node m ch ih =>
    rw [orderedLeaves_node, order_node]
    split_ifs
    · omega
    · exact (Finset.sum_le_sum fun i _ ↦ ih i).trans (Nat.le_add_left _ _)

/-- A reordering step does not change the number of leaves. -/
theorem Swap.orderedLeaves_eq {τ τ' : OrderedTree} (h : Swap τ τ') :
    τ.orderedLeaves = τ'.orderedLeaves := by
  induction h with
  | perm ch e => simp [Equiv.sum_comp e fun i ↦ (ch i).orderedLeaves]
  | child ch i _ ih =>
    simp only [orderedLeaves_node, apply_update (fun _ ↦ orderedLeaves), ← ih, update_eq_self]

end OrderedTree

namespace ButcherTree

open OrderedTree

/-- The number of leaves of a rooted tree. -/
noncomputable def leafCount (t : ButcherTree) : ℕ := orderedLeaves t.out

/-- The leaf count of a representative is the leaf count of its rooted tree. -/
@[simp] theorem orderedLeaves_out (t : ButcherTree) : t.out.orderedLeaves = t.leafCount := (rfl)

/-- The leaf count of the rooted tree of `t` is the leaf count of `t`. -/
@[simp] theorem leafCount_mk (t : OrderedTree) : leafCount (ButcherTree.mk t) = orderedLeaves t :=
  apply_out_mk_of_swap _ (fun _ _ ↦ Swap.orderedLeaves_eq) t

/-- The leaf count of `[t₁, ..., t_m]` is one for `m = 0` and `L(t₁) + ⋯ + L(t_m)` otherwise. -/
@[simp] theorem leafCount_node (s : Multiset ButcherTree) :
    (node s).leafCount = if s = 0 then 1 else (s.map leafCount).sum := by
  obtain ⟨⟨m, ch⟩, h⟩ := mk_surjective (node s)
  obtain rfl : s = (List.ofFn fun i ↦ mk (ch i) : Multiset ButcherTree) := by
    rw [← children_node s, ← h, children_mk, childMultiset_node]
  rw [← h, leafCount_mk]
  simp [Finset.sum_eq_multiset_sum, comp_def]

/-- The single vertex has one leaf. -/
theorem leafCount_node_zero : (node 0).leafCount = 1 := by
  simp [leafCount_node]

/-- For `s ≠ 0`, the leaf count of `[t₁, ..., t_m]` is `L(t₁) + ⋯ + L(t_m)`. -/
theorem leafCount_node_of_ne_zero {s : Multiset ButcherTree} (hs : s ≠ 0) :
    (node s).leafCount = (s.map leafCount).sum := by
  simp [leafCount_node, hs]

/-- A rooted tree has at least one leaf. -/
theorem one_le_leafCount (t : ButcherTree) : 1 ≤ t.leafCount := t.out.one_le_orderedLeaves

/-- A rooted tree has at most as many leaves as vertices. -/
theorem leafCount_le_order (t : ButcherTree) : t.leafCount ≤ t.order := by
  simpa only [orderedLeaves_out, order_out] using t.out.orderedLeaves_le_order

/-- The truncation of a rooted tree at depth `r`: keep the vertices at depth at most `r`. -/
noncomputable def trunc : ℕ → ButcherTree → ButcherTree
  | 0, _ => node 0
  | r + 1, t => node (t.children.map (trunc r))

/-- The truncation at depth zero is the single vertex. -/
@[simp] theorem trunc_zero (t : ButcherTree) : trunc 0 t = node 0 := (rfl)

/-- The truncation at depth `r + 1` of `t` grafts the truncations at depth `r` of the children
of `t`. -/
theorem trunc_succ (r : ℕ) (t : ButcherTree) :
    trunc (r + 1) t = node (t.children.map (trunc r)) := (rfl)

/-- The truncation at depth `r + 1` of `[t₁, ..., t_m]` is `[trunc r t₁, ..., trunc r t_m]`. -/
@[simp] theorem trunc_succ_node (r : ℕ) (s : Multiset ButcherTree) :
    trunc (r + 1) (node s) = node (s.map (trunc r)) := by
  rw [trunc_succ, children_node]

/-- Each truncation of the single vertex is the single vertex. -/
@[simp] theorem trunc_node_zero (r : ℕ) : trunc r (node 0) = node 0 := by
  cases r <;> simp

/-- The truncation at `r` of the truncation at `s` is the truncation at `min r s`. -/
@[simp] theorem trunc_trunc (r s : ℕ) (t : ButcherTree) :
    trunc r (trunc s t) = trunc (min r s) t := by
  induction r generalizing s t with
  | zero => simp
  | succ r ih =>
    cases s with
    | zero => simp
    | succ s => simp [trunc_succ, Multiset.map_map, ih, Nat.add_min_add_right]

end ButcherTree

end TauCeti
