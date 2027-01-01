/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Finite multidigraphs, degrees and regularity

A multidigraph `G : TauCeti.MultiDigraph V E` has a vertex type `V` and an explicit edge type `E`;
each edge `e` is an arc from its source `G.src e` to its target `G.tgt e`. Several edges may have
the same endpoints, so parallel arcs keep distinct identities, and an edge with equal source and
target is a loop. Keeping the edges as a type, rather than as the counts of an adjacency matrix,
lets random models be built from explicit finite data (for instance a function tuple or a
matching of half-edges) whose elements are themselves the edges, so that counting arguments can be
carried out over edge identities.

Finiteness of the vertex and edge types is imposed by the individual declarations. The out-edges
and in-edges of a vertex are the edges with that vertex as source, respectively target, and the
out-degree and in-degree count them with multiplicity; a loop counts once towards each. Summing
either degree over all vertices counts every edge once (`TauCeti.MultiDigraph.sum_outDegree`,
`TauCeti.MultiDigraph.sum_inDegree`).

A multidigraph is regular of degree `r` when every vertex has out-degree `r` and in-degree `r`.
A regular multidigraph of degree `r` on `n` vertices has `n * r` edges
(`TauCeti.MultiDigraph.IsRegularOfDegree.card_edges`), and on a nonempty vertex type its degree
is determined by the multidigraph (`TauCeti.MultiDigraph.IsRegularOfDegree.unique`).

## Main definitions

* `TauCeti.MultiDigraph`: a multidigraph with explicit vertex and edge types.
* `TauCeti.MultiDigraph.outEdges`, `TauCeti.MultiDigraph.inEdges`: the edges leaving, respectively
  entering, a vertex.
* `TauCeti.MultiDigraph.outDegree`, `TauCeti.MultiDigraph.inDegree`: their numbers.
* `TauCeti.MultiDigraph.IsRegularOfDegree`, `TauCeti.MultiDigraph.IsRegular`: regularity.

## References

* S. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7 (2012),
  Chapters 2 and 4 (regular directed multigraphs, with in-degree and out-degree `D`).
-/

public section

open Finset

namespace TauCeti

/-- A multidigraph with vertex type `V` and edge type `E`: every edge `e : E` is an arc from its
source `G.src e` to its target `G.tgt e`. Distinct edges with the same endpoints are distinct
parallel arcs, and an edge whose source and target agree is a loop. -/
@[ext]
structure MultiDigraph (V : Type*) (E : Type*) where
  /-- The source of each edge. -/
  src : E → V
  /-- The target of each edge. -/
  tgt : E → V

namespace MultiDigraph

variable {V E : Type*} (G : MultiDigraph V E)

section Degree

variable [Fintype E] [DecidableEq V]

/-- The edges leaving `v`, that is, the edges with source `v`. -/
def outEdges (v : V) : Finset E := {e | G.src e = v}

/-- The edges entering `v`, that is, the edges with target `v`. -/
def inEdges (v : V) : Finset E := {e | G.tgt e = v}

@[simp]
theorem mem_outEdges {v : V} {e : E} : e ∈ G.outEdges v ↔ G.src e = v := by
  simp [outEdges]

@[simp]
theorem mem_inEdges {v : V} {e : E} : e ∈ G.inEdges v ↔ G.tgt e = v := by
  simp [inEdges]

/-- The out-degree of `v` is the number of edges leaving `v`, counting parallel edges separately;
a loop at `v` counts once. -/
def outDegree (v : V) : ℕ := #(G.outEdges v)

/-- The in-degree of `v` is the number of edges entering `v`, counting parallel edges separately;
a loop at `v` counts once. -/
def inDegree (v : V) : ℕ := #(G.inEdges v)

@[simp]
theorem card_outEdges (v : V) : #(G.outEdges v) = G.outDegree v := (rfl)

@[simp]
theorem card_inEdges (v : V) : #(G.inEdges v) = G.inDegree v := (rfl)

/-- A vertex has positive out-degree exactly when it is the source of some edge. -/
theorem outDegree_pos_iff {v : V} : 0 < G.outDegree v ↔ ∃ e, G.src e = v := by
  simp [← card_outEdges, card_pos, Finset.Nonempty]

/-- A vertex has positive in-degree exactly when it is the target of some edge. -/
theorem inDegree_pos_iff {v : V} : 0 < G.inDegree v ↔ ∃ e, G.tgt e = v := by
  simp [← card_inEdges, card_pos, Finset.Nonempty]

/-- A vertex has out-degree zero exactly when it is the source of no edge. -/
theorem outDegree_eq_zero_iff {v : V} : G.outDegree v = 0 ↔ ∀ e, G.src e ≠ v := by
  simp [← card_outEdges, eq_empty_iff_forall_notMem]

/-- A vertex has in-degree zero exactly when it is the target of no edge. -/
theorem inDegree_eq_zero_iff {v : V} : G.inDegree v = 0 ↔ ∀ e, G.tgt e ≠ v := by
  simp [← card_inEdges, eq_empty_iff_forall_notMem]

/-- A vertex has out-degree one exactly when it is the source of exactly one edge. -/
theorem outDegree_eq_one_iff {v : V} : G.outDegree v = 1 ↔ ∃! e, G.src e = v := by
  rw [← card_outEdges, card_eq_one_iff_existsUnique]
  simp only [mem_outEdges]

/-- A vertex has in-degree one exactly when it is the target of exactly one edge. -/
theorem inDegree_eq_one_iff {v : V} : G.inDegree v = 1 ↔ ∃! e, G.tgt e = v := by
  rw [← card_inEdges, card_eq_one_iff_existsUnique]
  simp only [mem_inEdges]

/-- Every vertex has out-degree one exactly when the source map is bijective, that is, when every
vertex is the source of exactly one edge. -/
theorem forall_outDegree_eq_one_iff : (∀ v, G.outDegree v = 1) ↔ Function.Bijective G.src := by
  simp only [outDegree_eq_one_iff, Function.bijective_iff_existsUnique]

/-- Every vertex has in-degree one exactly when the target map is bijective, that is, when every
vertex is the target of exactly one edge. -/
theorem forall_inDegree_eq_one_iff : (∀ v, G.inDegree v = 1) ↔ Function.Bijective G.tgt := by
  simp only [inDegree_eq_one_iff, Function.bijective_iff_existsUnique]

variable [Fintype V]

/-- Summing the out-degrees counts every edge once. -/
theorem sum_outDegree : ∑ v, G.outDegree v = Fintype.card E := by
  simp only [← card_outEdges, outEdges]
  exact (card_eq_sum_card_fiberwise (f := G.src) fun _ _ ↦ mem_univ _).symm

/-- Summing the in-degrees counts every edge once. -/
theorem sum_inDegree : ∑ v, G.inDegree v = Fintype.card E := by
  simp only [← card_inEdges, inEdges]
  exact (card_eq_sum_card_fiberwise (f := G.tgt) fun _ _ ↦ mem_univ _).symm

/-- The out-degrees and the in-degrees have the same sum, the number of edges. -/
theorem sum_outDegree_eq_sum_inDegree : ∑ v, G.outDegree v = ∑ v, G.inDegree v := by
  rw [sum_outDegree, sum_inDegree]

end Degree

section Regular

variable [Fintype E] [DecidableEq V]

/-- A multidigraph is regular of degree `r` if every vertex has out-degree `r` and in-degree
`r`. -/
def IsRegularOfDegree (r : ℕ) : Prop :=
  ∀ v, G.outDegree v = r ∧ G.inDegree v = r

/-- A multidigraph is regular if it is regular of some degree. -/
def IsRegular : Prop :=
  ∃ r, G.IsRegularOfDegree r

variable {G} {r s : ℕ}

theorem isRegularOfDegree_iff :
    G.IsRegularOfDegree r ↔ (∀ v, G.outDegree v = r) ∧ ∀ v, G.inDegree v = r :=
  forall_and

theorem IsRegularOfDegree.outDegree_eq (h : G.IsRegularOfDegree r) (v : V) :
    G.outDegree v = r :=
  (h v).1

theorem IsRegularOfDegree.inDegree_eq (h : G.IsRegularOfDegree r) (v : V) :
    G.inDegree v = r :=
  (h v).2

theorem IsRegularOfDegree.isRegular (h : G.IsRegularOfDegree r) : G.IsRegular :=
  ⟨r, h⟩

theorem isRegular_iff : G.IsRegular ↔ ∃ r, G.IsRegularOfDegree r :=
  Iff.rfl

/-- A multidigraph that is regular of degree `r` has `r` edges per vertex. -/
theorem IsRegularOfDegree.card_edges [Fintype V] (h : G.IsRegularOfDegree r) :
    Fintype.card E = Fintype.card V * r := by
  simp [← G.sum_outDegree, h.outDegree_eq]

/-- On a nonempty vertex type, the degree of a regular multidigraph is unique. -/
theorem IsRegularOfDegree.unique [Nonempty V] (hr : G.IsRegularOfDegree r)
    (hs : G.IsRegularOfDegree s) : r = s := by
  inhabit V
  rw [← hr.outDegree_eq default, hs.outDegree_eq default]

end Regular

end MultiDigraph

end TauCeti
