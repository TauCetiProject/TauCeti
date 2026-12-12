/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Contraction of a simple graph

For vertices `u`, `v` of a simple graph `G`, the contraction `G.contract u v` is the graph on
`{x // x ≠ v}` in which `v` is merged into `u`: `x` and `y` are adjacent when they are distinct
and either adjacent in `G`, or one of them is `u` and the other is adjacent to `v` in `G`. The
loop that arises when `u` and `v` are adjacent is discarded and parallel edges are merged.

## Main definitions

* `SimpleGraph.contract`: the contraction of the pair `u`, `v`.
* `SimpleGraph.collapse`: the vertex map sending `v` to `u` and fixing the other vertices.
* `SimpleGraph.contractHom`: the canonical homomorphism from `G - uv` to `G / uv`.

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

open Classical in
/-- The map `V → {x // x ≠ v}` sending `v` to `u` and fixing the other vertices. -/
noncomputable def collapse (huv : u ≠ v) (x : V) : {w // w ≠ v} :=
  if h : x = v then ⟨u, huv⟩ else ⟨x, h⟩

/-- The vertex removed by contraction is sent to the merged vertex. -/
@[simp] theorem collapse_self (huv : u ≠ v) : collapse huv v = ⟨u, huv⟩ :=
  dite_eq_left rfl

/-- Contraction fixes every vertex other than the removed vertex. -/
@[simp] theorem collapse_of_ne (huv : u ≠ v) {x : V} (hx : x ≠ v) : collapse huv x = ⟨x, hx⟩ :=
  dite_eq_right hx

variable (G) in
/-- The canonical homomorphism from `G - uv` to `G / uv`, sending `v` to `u`. -/
noncomputable def contractHom (huv : u ≠ v) : G.deleteEdges {s(u, v)} →g G.contract u v where
  toFun := collapse huv
  map_rel' := by
    intro x y h
    rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h
    obtain ⟨hxy, hne⟩ := h
    -- an edge `vy` of `G - uv` has `y ≠ u`, and gives the edge `uy` of the contraction
    have key {y : V} (hy : G.Adj v y) (hyu : y ≠ u) :
        (G.contract u v).Adj (collapse huv v) (collapse huv y) := by
      rw [collapse_self, collapse_of_ne huv hy.ne', contract_adj_left]
      exact ⟨hyu, Or.inr hy⟩
    rcases eq_or_ne x v with rfl | hx
    · exact key hxy fun e ↦ hne (Or.inr ⟨rfl, e⟩)
    rcases eq_or_ne y v with rfl | hy
    · exact (key hxy.symm fun e ↦ hne (Or.inl ⟨e, rfl⟩)).symm
    rw [collapse_of_ne huv hx, collapse_of_ne huv hy, contract_adj]
    exact ⟨fun e ↦ hxy.ne (congrArg Subtype.val e), Or.inl hxy⟩

/-- The contraction homomorphism acts on vertices by collapsing `v` to `u`. -/
@[simp] theorem contractHom_apply (huv : u ≠ v) (x : V) :
    G.contractHom huv x = collapse huv x := (rfl)

end SimpleGraph
