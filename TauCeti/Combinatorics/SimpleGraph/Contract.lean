/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# Contraction of a simple graph

For vertices `u`, `v` of a simple graph `G`, the contraction `G.contract u v` is the graph on
`{x // x ≠ v}` in which `v` is merged into `u`: `x` and `y` are adjacent when they are distinct
and either adjacent in `G`, or one of them is `u` and the other is adjacent to `v` in `G`. The
loop that arises when `u` and `v` are adjacent is discarded and parallel edges are merged.

## Main definitions

* `SimpleGraph.contract`: the contraction of the pair `u`, `v`.

## Main statements

* `SimpleGraph.contract_adj`: adjacency in the contraction.
* `SimpleGraph.contract_adj_left`: adjacency at the merged vertex.
* `SimpleGraph.contract_adj_of_ne`: adjacencies between vertices other than `u` are those of `G`.

The definition is adapted from `contract` of B. Braams, `lean-ASGT`, file
`ASGT/GraphPolynomials/Chromatic.lean` (<https://github.com/bjbraams/lean-ASGT>).
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) {u v : V}

/-- The **contraction** of the pair `u`, `v` of a simple graph, on `{x // x ≠ v}`: `v` is merged
into `u`, a loop is discarded and parallel edges are merged. For `u = v` it is the graph induced
on the complement of `v`. -/
def contract (u v : V) : SimpleGraph {x // x ≠ v} :=
  fromRel fun x y ↦ G.Adj x y ∨ ((x : V) = u ∧ G.Adj v y)

/-- The contraction is the graph of the relation `x ∼ y` in `G`, or `x = u` and `v ∼ y` in
`G`. -/
theorem contract_def (u v : V) :
    G.contract u v = fromRel fun x y : {x // x ≠ v} ↦ G.Adj x y ∨ ((x : V) = u ∧ G.Adj v y) :=
  (rfl)

/-- Adjacency is decidable in a contraction. -/
instance [DecidableEq V] [DecidableRel G.Adj] (u v : V) : DecidableRel (G.contract u v).Adj :=
  fun x y ↦ by
    rw [contract_def]
    infer_instance

variable {G}

/-- **Adjacency in a contraction.** Two vertices are adjacent when they are distinct and either
adjacent in `G`, or one of them is `u` and the other is adjacent to `v` in `G`. -/
@[simp low] theorem contract_adj {x y : {x // x ≠ v}} :
    (G.contract u v).Adj x y ↔
      x ≠ y ∧ (G.Adj x y ∨ (x : V) = u ∧ G.Adj v y ∨ (y : V) = u ∧ G.Adj v x) := by
  rw [contract_def, fromRel_adj, G.adj_comm y x]
  tauto

/-- For `u ≠ v`, the merged vertex `u` of the contraction is adjacent to `y` exactly when
`y ≠ u` and `y` is a neighbour of `u` or of `v` in `G`. -/
@[simp] theorem contract_adj_left (huv : u ≠ v) (y : {x // x ≠ v}) :
    (G.contract u v).Adj ⟨u, huv⟩ y ↔ (y : V) ≠ u ∧ (G.Adj u y ∨ G.Adj v y) := by
  rw [contract_adj, ne_eq, ← Subtype.coe_inj, eq_comm]
  constructor
  · rintro ⟨hne, h | ⟨-, h⟩ | ⟨h, -⟩⟩
    exacts [⟨hne, Or.inl h⟩, ⟨hne, Or.inr h⟩, absurd h hne]
  · rintro ⟨hne, h | h⟩
    exacts [⟨hne, Or.inl h⟩, ⟨hne, Or.inr (Or.inl ⟨rfl, h⟩)⟩]

/-- Adjacencies in the contraction between vertices other than `u` are those of `G`. -/
@[simp] theorem contract_adj_of_ne {x y : {x // x ≠ v}} (hx : (x : V) ≠ u) (hy : (y : V) ≠ u) :
    (G.contract u v).Adj x y ↔ G.Adj x y := by
  rw [contract_adj]
  refine ⟨?_, fun h ↦ ⟨fun e ↦ h.ne (congrArg Subtype.val e), Or.inl h⟩⟩
  rintro ⟨-, h | ⟨h, -⟩ | ⟨h, -⟩⟩
  exacts [h, absurd h hx, absurd h hy]

end SimpleGraph
