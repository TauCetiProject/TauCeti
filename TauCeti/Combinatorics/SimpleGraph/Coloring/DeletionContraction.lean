/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial

import Mathlib.Algebra.Polynomial.Roots

/-!
# Contraction and the deletion–contraction recurrence

For vertices `u`, `v` of a simple graph `G`, the contraction `G.contract u v` is the graph on
`{x // x ≠ v}` in which `v` is merged into `u`: `x` and `y` are adjacent when they are distinct
and either adjacent in `G`, or one of them is `u` and the other is adjacent to `v` in `G`. The
loop that arises when `u` and `v` are adjacent is discarded and parallel edges are merged.

For an edge `uv` of a graph on a finite vertex type, the chromatic polynomial satisfies the
deletion–contraction recurrence `P_G = P_{G - uv} - P_{G / uv}`: a proper colouring of `G - uv`
either gives `u` and `v` different colours, and is then a proper colouring of `G`, or gives them
the same colour, and is then a proper colouring of `G / uv`.

## Main definitions

* `SimpleGraph.contract`: the contraction of the pair `u`, `v`.

## Main statements

* `SimpleGraph.contract_adj`: adjacency in the contraction.
* `SimpleGraph.contract_adj_left`: for `u ≠ v`, the merged vertex `u` is adjacent to `y` exactly
  when `y ≠ u` and `y` is a neighbour of `u` or of `v`.
* `SimpleGraph.contract_adj_of_ne`: adjacencies between vertices other than `u` are those of `G`.
* `SimpleGraph.chromaticPolynomial_eq_sub`: deletion–contraction for the chromatic polynomial.

## References

* N. Biggs, *Algebraic Graph Theory*, 2nd ed., Cambridge Mathematical Library, Cambridge
  University Press, 1993, Proposition 9.3, p. 65.

The definition and the proof of the recurrence are adapted from `contract`, `contract_adj_iff`
and `chromaticPolynomial_eq_sub` of B. Braams, `lean-ASGT`, file
`ASGT/GraphPolynomials/Chromatic.lean` (<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Polynomial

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
theorem contract_adj {x y : {x // x ≠ v}} :
    (G.contract u v).Adj x y ↔
      x ≠ y ∧ (G.Adj x y ∨ (x : V) = u ∧ G.Adj v y ∨ (y : V) = u ∧ G.Adj v x) := by
  rw [contract_def, fromRel_adj, G.adj_comm y x]
  tauto

/-- For `u ≠ v`, the merged vertex `u` of the contraction is adjacent to `y` exactly when
`y ≠ u` and `y` is a neighbour of `u` or of `v` in `G`. -/
theorem contract_adj_left (huv : u ≠ v) (y : {x // x ≠ v}) :
    (G.contract u v).Adj ⟨u, huv⟩ y ↔ (y : V) ≠ u ∧ (G.Adj u y ∨ G.Adj v y) := by
  rw [contract_adj, ne_eq, ← Subtype.coe_inj, eq_comm]
  constructor
  · rintro ⟨hne, h | ⟨-, h⟩ | ⟨h, -⟩⟩
    exacts [⟨hne, Or.inl h⟩, ⟨hne, Or.inr h⟩, absurd h hne]
  · rintro ⟨hne, h | h⟩
    exacts [⟨hne, Or.inl h⟩, ⟨hne, Or.inr (Or.inl ⟨rfl, h⟩)⟩]

/-- Adjacencies in the contraction between vertices other than `u` are those of `G`. -/
theorem contract_adj_of_ne {x y : {x // x ≠ v}} (hx : (x : V) ≠ u) (hy : (y : V) ≠ u) :
    (G.contract u v).Adj x y ↔ G.Adj x y := by
  rw [contract_adj]
  refine ⟨?_, fun h ↦ ⟨fun e ↦ h.ne (congrArg Subtype.val e), Or.inl h⟩⟩
  rintro ⟨-, h | ⟨h, -⟩ | ⟨h, -⟩⟩
  exacts [h, absurd h hx, absurd h hy]

/-! ### Deletion–contraction -/

open Classical in
/-- The map `V → {x // x ≠ v}` sending `v` to `u` and fixing the other vertices. -/
private noncomputable def collapse (huv : u ≠ v) (x : V) : {w // w ≠ v} :=
  if h : x = v then ⟨u, huv⟩ else ⟨x, h⟩

private theorem collapse_self (huv : u ≠ v) : collapse huv v = ⟨u, huv⟩ :=
  dite_eq_left rfl

private theorem collapse_of_ne (huv : u ≠ v) {x : V} (hx : x ≠ v) : collapse huv x = ⟨x, hx⟩ :=
  dite_eq_right hx

/-- The collapsing map is a homomorphism from `G - uv` to the contraction `G / uv`. -/
private theorem contract_adj_collapse (huv : u ≠ v) {x y : V}
    (h : (G.deleteEdges {s(u, v)}).Adj x y) :
    (G.contract u v).Adj (collapse huv x) (collapse huv y) := by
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

/-- A proper colouring of `G - uv` that gives `u` and `v` the same colour is proper for the
contraction `G / uv`. -/
private theorem ne_of_contract_adj {α : Type*} (c : (G.deleteEdges {s(u, v)}).Coloring α)
    (hc : c u = c v) {x y : {x // x ≠ v}} (h : (G.contract u v).Adj x y) :
    c (x : V) ≠ c (y : V) := by
  -- an edge of `G` without the end `v` is an edge of `G - uv`
  have hD {a b : V} (hab : G.Adj a b) (ha : a ≠ v ∨ b ≠ u) (hb : b ≠ v ∨ a ≠ u) :
      c a ≠ c b :=
    c.valid <| deleteEdges_adj.2 ⟨hab, by
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      tauto⟩
  obtain ⟨hne, hG | ⟨rfl, hG⟩ | ⟨rfl, hG⟩⟩ := contract_adj.1 h
  · exact hD hG (Or.inl x.property) (Or.inl y.property)
  · rw [hc]
    exact hD hG (Or.inr fun e ↦ hne (Subtype.ext e.symm)) (Or.inl y.property)
  · rw [hc]
    exact (hD hG (Or.inr fun e ↦ hne (Subtype.ext e)) (Or.inl x.property)).symm

/-- For an edge `uv`, the proper colourings of `G - uv` that give `u` and `v` different colours
are the proper colourings of `G`. -/
theorem natCard_coloring_deleteEdges_ne (huv : G.Adj u v) (α : Type*) :
    Nat.card {c : (G.deleteEdges {s(u, v)}).Coloring α // c u ≠ c v} =
      Nat.card (G.Coloring α) := by
  refine Nat.card_congr
    { toFun c := Coloring.mk c.val fun {x y} hxy ↦ ?_
      invFun c := ⟨Coloring.mk c fun h ↦ c.valid (deleteEdges_adj.1 h).1, c.valid huv⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  by_cases h : s(x, y) = s(u, v)
  · rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [c.property, c.property.symm]
  · exact c.val.valid (deleteEdges_adj.2 ⟨hxy, h⟩)

/-- For `u ≠ v`, the proper colourings of `G - uv` that give `u` and `v` the same colour
correspond to the proper colourings of the contraction `G / uv`, by restriction. -/
theorem natCard_coloring_deleteEdges_eq (huv : u ≠ v) (α : Type*) :
    Nat.card {c : (G.deleteEdges {s(u, v)}).Coloring α // c u = c v} =
      Nat.card ((G.contract u v).Coloring α) := by
  refine Nat.card_congr
    { toFun c := Coloring.mk (fun x ↦ c.val x) fun h ↦ ne_of_contract_adj c.val c.property h
      invFun c := ⟨Coloring.mk (fun x ↦ c (collapse huv x)) fun h ↦
        c.valid (contract_adj_collapse huv h),
        (congrArg c (collapse_of_ne huv huv)).trans (congrArg c (collapse_self huv)).symm⟩
      left_inv c := Subtype.ext <| DFunLike.ext _ _ fun x ↦ ?_
      right_inv c := DFunLike.ext _ _ fun x ↦ congrArg c (collapse_of_ne huv x.property) }
  rcases eq_or_ne x v with rfl | hx
  · exact (congrArg (fun w : {w // w ≠ x} ↦ c.val w.val) (collapse_self huv)).trans c.property
  · exact congrArg (fun w : {w // w ≠ v} ↦ c.val w.val) (collapse_of_ne huv hx)

variable (G) in
/-- **Deletion–contraction** (Biggs, Proposition 9.3). For an edge `uv` of a graph on a finite
vertex type, `P_G = P_{G - uv} - P_{G / uv}`. -/
theorem chromaticPolynomial_eq_sub [Finite V] (huv : G.Adj u v) [Fintype G.edgeSet]
    [Fintype (G.deleteEdges {s(u, v)}).edgeSet] [Fintype (G.contract u v).edgeSet] :
    G.chromaticPolynomial =
      (G.deleteEdges {s(u, v)}).chromaticPolynomial - (G.contract u v).chromaticPolynomial := by
  refine eq_of_infinite_eval_eq _ _ <| Set.infinite_of_injective_forall_mem Nat.cast_injective
    fun k ↦ ?_
  have : Finite ((G.deleteEdges {s(u, v)}).Coloring (Fin k)) :=
    Finite.of_injective _ DFunLike.coe_injective
  rw [Set.mem_ofPred_eq, eval_sub, eval_chromaticPolynomial, eval_chromaticPolynomial,
    eval_chromaticPolynomial, ← natCard_coloring_deleteEdges_ne huv,
    ← natCard_coloring_deleteEdges_eq huv.ne, eq_sub_iff_add_eq, ← Nat.cast_add, Nat.cast_inj,
    add_comm, ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl _)

end SimpleGraph
