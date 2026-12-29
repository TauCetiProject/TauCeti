/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import Mathlib.Combinatorics.SimpleGraph.Hasse
/-! # Hasse graphs of preorders, successor orders and the natural numbers

In the Hasse graph of a preorder, the neighbours of an element are its lower covers and its upper
covers (`SimpleGraph.neighborSet_hasse`), so there are finitely many of them if there are finitely
many covers of each kind (`SimpleGraph.finite_neighborSet_hasse`).

In a partial order with a successor given by `+ 1` and no maximal element, such as `ℕ` or `ℤ`,
adjacency in the Hasse graph is adjacency of consecutive elements
(`SimpleGraph.hasse_adj_iff_add_one_eq`). On `ℕ` this gives `DecidableRel` and `LocallyFinite`
instances and `neighborFinset` formulas for `hasse ℕ`. -/
public section
namespace SimpleGraph
/-- The neighbours of `t` in the Hasse graph are its lower covers and its upper covers. -/
theorem neighborSet_hasse {α : Type*} [Preorder α] (t : α) :
    (hasse α).neighborSet t = {s | s ⋖ t} ∪ {u | t ⋖ u} := by
  ext u
  rw [mem_neighborSet, hasse_adj, or_comm, Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq]
/-- An element with finitely many lower covers and finitely many upper covers has finitely many
neighbours in the Hasse graph. -/
theorem finite_neighborSet_hasse {α : Type*} [Preorder α] {t : α} (h₁ : {s | s ⋖ t}.Finite)
    (h₂ : {u | t ⋖ u}.Finite) : ((hasse α).neighborSet t).Finite :=
  neighborSet_hasse t ▸ h₁.union h₂
/-- In a partial order whose successor is `+ 1` and which has no maximal element, two elements are
adjacent in the Hasse graph iff one is the other plus `1`. -/
theorem hasse_adj_iff_add_one_eq {α : Type*} [PartialOrder α] [Add α] [One α] [SuccAddOrder α]
    [NoMaxOrder α] {u v : α} : (hasse α).Adj u v ↔ u + 1 = v ∨ v + 1 = u := by
  simp only [hasse_adj, Order.covBy_iff_add_one_eq]
instance instDecidableRelHasseNat : DecidableRel (hasse ℕ).Adj :=
  fun _ _ ↦ decidable_of_iff' _ hasse_adj_iff_add_one_eq
instance instLocallyFiniteHasseNat : LocallyFinite (hasse ℕ)
  | 0 => Fintype.ofFinset {1} fun _ ↦ by
      simp only [Finset.mem_singleton, mem_neighborSet, hasse_adj_iff_add_one_eq]; omega
  | v + 1 => Fintype.ofFinset {v, v + 2} fun _ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_neighborSet,
        hasse_adj_iff_add_one_eq]
      omega
/-- In `hasse ℕ`, the unique neighbour of `0` is `1`. -/
@[simp] theorem neighborFinset_hasse_nat_zero : (hasse ℕ).neighborFinset 0 = {1} := by
  ext; simp only [mem_neighborFinset, hasse_adj_iff_add_one_eq, Finset.mem_singleton]; omega
/-- In `hasse ℕ`, the neighbours of `v + 1` are `v` and `v + 2`. -/
@[simp] theorem neighborFinset_hasse_nat_succ (v : ℕ) : (hasse ℕ).neighborFinset (v + 1) =
    {v, v + 2} := by
  ext
  simp only [mem_neighborFinset, hasse_adj_iff_add_one_eq, Finset.mem_insert,
    Finset.mem_singleton]
  omega
end SimpleGraph
