/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.ButcherTree.Basic

/-!
# Subtrees of an ordered tree

The subtrees of an ordered tree `τ` are `τ` itself and, recursively, the subtrees of its
children: the trees hanging from the vertices of `τ`.

## Main declarations

* `TauCeti.OrderedTree.subtrees`: the finite set of the subtrees of an ordered tree.

## Main results

* `TauCeti.OrderedTree.mem_subtrees_node`: the subtrees of `[τ₁, …, τ_m]` are the tree itself
  and the subtrees of the `τ_k`.
* `TauCeti.OrderedTree.mem_subtrees_self`, `TauCeti.OrderedTree.subtrees_subset_of_mem`,
  `TauCeti.OrderedTree.child_mem_subtrees`: a tree is one of its subtrees, a subtree of a subtree
  is a subtree, and the children of a subtree are subtrees.
* `TauCeti.OrderedTree.order_le_of_mem_subtrees`: a subtree has at most as many vertices as the
  tree.

The definition and its lemmas are adapted from B. Braams, `lean-NASC`, file
`NASC/InitialValueProblems/Order.lean`, <https://github.com/bjbraams/lean-NASC>.
-/

public section

open Finset

namespace TauCeti

namespace OrderedTree

open scoped Classical in
/-- The finite set of the subtrees of an ordered tree: the tree itself and, recursively, the
subtrees of its children. -/
noncomputable def subtrees : OrderedTree → Finset OrderedTree
  | node m ch => insert (node m ch) (univ.biUnion fun k : Fin m ↦ subtrees (ch k))

/-- The subtrees of `[τ₁, …, τ_m]` are the tree itself and the subtrees of the `τ_k`. -/
@[simp]
theorem mem_subtrees_node {m : ℕ} {ch : Fin m → OrderedTree} {σ : OrderedTree} :
    σ ∈ subtrees (node m ch) ↔ σ = node m ch ∨ ∃ k, σ ∈ subtrees (ch k) := by
  rw [subtrees]
  simp

/-- A tree is one of its own subtrees. -/
@[simp]
theorem mem_subtrees_self (τ : OrderedTree) : τ ∈ subtrees τ := by
  cases τ
  exact mem_subtrees_node.2 (Or.inl rfl)

/-- A subtree of a subtree is a subtree. -/
theorem subtrees_subset_of_mem {σ τ : OrderedTree} (h : σ ∈ subtrees τ) :
    subtrees σ ⊆ subtrees τ := by
  induction τ with
  | node m ch ih =>
    rcases mem_subtrees_node.1 h with rfl | ⟨k, hk⟩
    · exact subset_rfl
    · exact fun ρ hρ ↦ mem_subtrees_node.2 (Or.inr ⟨k, ih k hk hρ⟩)

/-- The children of a subtree are subtrees. -/
theorem child_mem_subtrees {τ : OrderedTree} {m : ℕ} {ch : Fin m → OrderedTree}
    (h : node m ch ∈ subtrees τ) (k : Fin m) : ch k ∈ subtrees τ :=
  subtrees_subset_of_mem h (mem_subtrees_node.2 (Or.inr ⟨k, mem_subtrees_self _⟩))

/-- A subtree has at most as many vertices as the tree. -/
theorem order_le_of_mem_subtrees {τ σ : OrderedTree} (h : σ ∈ subtrees τ) :
    σ.order ≤ τ.order := by
  induction τ with
  | node m ch ih =>
    rcases mem_subtrees_node.1 h with rfl | ⟨k, hk⟩
    · rfl
    · exact (ih k hk).trans (order_child_lt_order_node m ch k).le

end OrderedTree

end TauCeti
