/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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
* `SimpleGraph.collapse_eq_iff`, `SimpleGraph.collapse_eq_collapse_iff`: the fibres of the
  collapsing map are `{u, v}` and singletons.
* `SimpleGraph.Adj.contract_collapse`: the collapsing map sends every edge of `G`, other than an
  edge joining `u` and `v`, to an edge of the contraction.
* `SimpleGraph.natCard_connectedComponent_contract`: contracting two distinct vertices joined by
  a walk keeps the number of connected components.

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

/-- A vertex `y` is sent to `x` exactly when it is `x`, or `x` is the merged vertex `u` and `y` is
the removed vertex `v`. -/
theorem collapse_eq_iff (huv : u ≠ v) {y : V} {x : {x // x ≠ v}} :
    collapse huv y = x ↔ y = x ∨ (x : V) = u ∧ y = v := by
  rcases eq_or_ne y v with rfl | hy
  · simp [Subtype.ext_iff, x.property.symm, eq_comm]
  · simp [Subtype.ext_iff, hy]

/-- Two vertices are sent to the same vertex exactly when they are equal or are `u` and `v`. -/
theorem collapse_eq_collapse_iff (huv : u ≠ v) {x y : V} :
    collapse huv x = collapse huv y ↔ x = y ∨ s(x, y) = s(u, v) := by
  rcases eq_or_ne y v with rfl | hy
  · simp [collapse_eq_iff, huv.symm, or_comm]
  · rw [collapse_of_ne huv hy, collapse_eq_iff, Sym2.eq_iff]
    simp [hy, and_comm]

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

/-- The collapsing map sends the ends of an edge of `G`, other than an edge joining `u` and `v`,
to adjacent vertices of the contraction. -/
theorem Adj.contract_collapse (huv : u ≠ v) {x y : V} (h : G.Adj x y) (hne : s(x, y) ≠ s(u, v)) :
    (G.contract u v).Adj (collapse huv x) (collapse huv y) := by
  simpa only [contractHom_apply] using (G.contractHom huv).map_adj ((deleteEdges_adj ..).2 ⟨h, hne⟩)

/-- Contracting two distinct vertices `u`, `v` that are joined by a walk keeps the number of
connected components. -/
theorem natCard_connectedComponent_contract (huv : u ≠ v) (h : G.Reachable u v) :
    Nat.card (G.contract u v).ConnectedComponent = Nat.card G.ConnectedComponent := by
  have hfwd {x y : V} (hxy : G.Reachable x y) :
      (G.contract u v).Reachable (collapse huv x) (collapse huv y) := by
    rw [reachable_iff_reflTransGen] at hxy ⊢
    refine hxy.lift' _ fun a b hab ↦ ?_
    rw [Function.onFun, ← reachable_iff_reflTransGen]
    by_cases he : s(a, b) = s(u, v)
    · -- both ends of the contracted edge go to the merged vertex
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [collapse_self, collapse_of_ne huv huv, Reachable.refl]
    · exact (hab.contract_collapse huv he).reachable
  have hbwd {x y : {x // x ≠ v}} (hxy : (G.contract u v).Reachable x y) :
      G.Reachable x y := by
    rw [reachable_iff_reflTransGen] at hxy ⊢
    refine hxy.lift' Subtype.val fun a b hab ↦ ?_
    rw [Function.onFun, ← reachable_iff_reflTransGen]
    rcases contract_adj.1 hab with ⟨-, h' | ⟨ha, h'⟩ | ⟨hb, h'⟩⟩
    · exact h'.reachable
    · exact ha ▸ h.trans h'.reachable
    · exact hb ▸ (h.trans h'.reachable).symm
  have hcol (x : V) : G.Reachable (collapse huv x) x := by
    rcases eq_or_ne x v with rfl | hx
    · rwa [collapse_self]
    · rw [collapse_of_ne huv hx]
  exact Nat.card_congr
    { toFun := ConnectedComponent.lift (fun x ↦ G.connectedComponentMk x)
        fun _ _ p _ ↦ ConnectedComponent.sound (hbwd p.reachable)
      invFun := ConnectedComponent.lift
        (fun x ↦ (G.contract u v).connectedComponentMk (collapse huv x))
        fun _ _ p _ ↦ ConnectedComponent.sound (hfwd p.reachable)
      left_inv := fun c ↦ c.ind fun x ↦ by
        simp only [ConnectedComponent.lift_mk, collapse_of_ne huv x.property]
      right_inv := fun c ↦ c.ind fun x ↦ by
        simp only [ConnectedComponent.lift_mk]
        exact ConnectedComponent.sound (hcol x) }

end SimpleGraph
