/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
public import Mathlib.Data.ZMod.Defs
public import TauCeti.Combinatorics.SimpleGraph.Kneser

/-!
# The pentagon, the Petersen graph and the Hoffman–Singleton graph

The pentagon `C₅` (Mathlib's `SimpleGraph.cycleGraph 5`), the Petersen graph `KG(5, 2)`
(`TauCeti.petersenGraph`) and the Hoffman–Singleton graph are strongly regular with parameters
`(k² + 1, k, 0, 1)` for `k = 2`, `3` and `7`: they have no triangle, and two distinct
nonadjacent vertices have exactly one common neighbour. This file defines the Hoffman–Singleton
graph and proves the three graphs strongly regular.

The Hoffman–Singleton graph is given by Robertson's construction [BH, §9.1.7 (iv)] on
`Bool × ZMod 5 × ZMod 5`. The vertices `(false, i, k)` form five pentagons `P_i`, with
`(false, i, k) ∼ (false, i, k + 1)`, the vertices `(true, j, m)` form five pentagrams `Q_j`, with
`(true, j, m) ∼ (true, j, m + 2)`, and `(false, i, k) ∼ (true, j, i j + k)` for all `i`, `j`,
`k`, so that every pentagon `P_i` is joined to every pentagram `Q_j` by a perfect matching.

## Main definitions

* `TauCeti.hoffmanSingletonGraph`: the Hoffman–Singleton graph.

## Main results

* `TauCeti.hoffmanSingletonGraph_adj`: adjacency in the Hoffman–Singleton graph.
* `TauCeti.hoffmanSingletonGraph_adj_false_false`, `TauCeti.hoffmanSingletonGraph_adj_true_true`,
  `TauCeti.hoffmanSingletonGraph_adj_false_true`, `TauCeti.hoffmanSingletonGraph_adj_true_false`:
  adjacency in the Hoffman–Singleton graph, by the kinds of the two vertices.
* `TauCeti.cycleGraph_five_isSRGWith`: `C₅` has parameters `(5, 2, 0, 1)`.
* `TauCeti.petersenGraph_isSRGWith`: the Petersen graph has parameters `(10, 3, 0, 1)`.
* `TauCeti.hoffmanSingletonGraph_isSRGWith`: the Hoffman–Singleton graph has parameters
  `(50, 7, 0, 1)`.

## Implementation notes

The degrees of `C₅` and of the Petersen graph come from Mathlib's `cycleGraph_degree_three_le`
and from `TauCeti.isRegularOfDegree_kneserGraph`. The remaining conditions, and all of them for the
Hoffman–Singleton graph, are checked by evaluating degrees and counts of common neighbours over
all pairs of vertices; on the `50` vertices of the Hoffman–Singleton graph this evaluation runs in
the kernel (`decide +kernel`). The `DecidableRel` instance of
`hoffmanSingletonGraph` is built from the adjacency lemma `hoffmanSingletonGraph_adj`, so the
definition itself does not need to be exposed.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Sections 9.1.1 and 9.1.7, pp. 115–119.
* A. E. Brouwer, A. M. Cohen and A. Neumaier, *Distance-Regular Graphs*, Springer, 1989,
  Section 13.1, p. 391.
-/

public section

namespace TauCeti

open SimpleGraph

/-- The Hoffman–Singleton graph, by Robertson's construction: five pentagons `(false, i, ·)`
with `(false, i, j) ∼ (false, i, j + 1)`, five pentagrams `(true, i, ·)` with
`(true, i, j) ∼ (true, i, j + 2)`, and `(false, i, k) ∼ (true, j, i j + k)`, all indices in
`ZMod 5`. -/
def hoffmanSingletonGraph : SimpleGraph (Bool × ZMod 5 × ZMod 5) :=
  SimpleGraph.fromRel fun x y ↦
    (x.1 = false ∧ y.1 = false ∧ x.2.1 = y.2.1 ∧ y.2.2 = x.2.2 + 1) ∨
    (x.1 = true ∧ y.1 = true ∧ x.2.1 = y.2.1 ∧ y.2.2 = x.2.2 + 2) ∨
    (x.1 = false ∧ y.1 = true ∧ y.2.2 = x.2.1 * y.2.1 + x.2.2)

/-- Adjacency in the Hoffman–Singleton graph: two distinct vertices are adjacent when one of them
is related to the other by one of the three cases of Robertson's construction. -/
theorem hoffmanSingletonGraph_adj {x y : Bool × ZMod 5 × ZMod 5} :
    hoffmanSingletonGraph.Adj x y ↔ x ≠ y ∧
      (((x.1 = false ∧ y.1 = false ∧ x.2.1 = y.2.1 ∧ y.2.2 = x.2.2 + 1) ∨
        (x.1 = true ∧ y.1 = true ∧ x.2.1 = y.2.1 ∧ y.2.2 = x.2.2 + 2) ∨
        (x.1 = false ∧ y.1 = true ∧ y.2.2 = x.2.1 * y.2.1 + x.2.2)) ∨
      ((y.1 = false ∧ x.1 = false ∧ y.2.1 = x.2.1 ∧ x.2.2 = y.2.2 + 1) ∨
        (y.1 = true ∧ x.1 = true ∧ y.2.1 = x.2.1 ∧ x.2.2 = y.2.2 + 2) ∨
        (y.1 = false ∧ x.1 = true ∧ x.2.2 = y.2.1 * x.2.1 + y.2.2))) :=
  fromRel_adj ..

/-- Adjacency in the Hoffman–Singleton graph is decidable. -/
instance : DecidableRel hoffmanSingletonGraph.Adj :=
  fun _ _ ↦ decidable_of_iff _ hoffmanSingletonGraph_adj.symm

/-- Two vertices of the pentagons are adjacent when they are consecutive in the same pentagon. -/
@[simp]
theorem hoffmanSingletonGraph_adj_false_false {i k i' k' : ZMod 5} :
    hoffmanSingletonGraph.Adj (false, i, k) (false, i', k') ↔
      i = i' ∧ (k' = k + 1 ∨ k = k' + 1) := by
  revert i k i' k'
  decide

/-- Two vertices of the pentagrams are adjacent when they differ by `2` in the same
pentagram. -/
@[simp]
theorem hoffmanSingletonGraph_adj_true_true {j m j' m' : ZMod 5} :
    hoffmanSingletonGraph.Adj (true, j, m) (true, j', m') ↔
      j = j' ∧ (m' = m + 2 ∨ m = m' + 2) := by
  revert j m j' m'
  decide

/-- The vertex `k` of the pentagon `i` is adjacent to the vertex `i j + k` of the pentagram
`j`. -/
@[simp]
theorem hoffmanSingletonGraph_adj_false_true {i k j m : ZMod 5} :
    hoffmanSingletonGraph.Adj (false, i, k) (true, j, m) ↔ m = i * j + k := by
  revert i k j m
  decide

/-- The vertex `m` of the pentagram `j` is adjacent to the vertex `k` of the pentagon `i` when
`m = i j + k`. -/
@[simp]
theorem hoffmanSingletonGraph_adj_true_false {j m i k : ZMod 5} :
    hoffmanSingletonGraph.Adj (true, j, m) (false, i, k) ↔ m = i * j + k := by
  rw [hoffmanSingletonGraph.adj_comm, hoffmanSingletonGraph_adj_false_true]

/-- **The pentagon** `C₅` is strongly regular with parameters `(5, 2, 0, 1)`. -/
theorem cycleGraph_five_isSRGWith : (cycleGraph 5).IsSRGWith 5 2 0 1 where
  card := Fintype.card_fin 5
  regular _ := cycleGraph_degree_three_le
  of_adj := by decide
  of_not_adj := by unfold Pairwise; decide

/-- **The Petersen graph** is strongly regular with parameters `(10, 3, 0, 1)`. -/
theorem petersenGraph_isSRGWith : petersenGraph.IsSRGWith 10 3 0 1 where
  card := by decide
  regular := by simpa using isRegularOfDegree_kneserGraph (α := Fin 5) two_pos
  of_adj := by decide
  of_not_adj := by unfold Pairwise; decide

/-- **The Hoffman–Singleton graph** is strongly regular with parameters `(50, 7, 0, 1)`. -/
theorem hoffmanSingletonGraph_isSRGWith : hoffmanSingletonGraph.IsSRGWith 50 7 0 1 where
  card := by simp
  regular v := by revert v; decide +kernel
  of_adj := by decide +kernel
  of_not_adj := by unfold Pairwise; decide +kernel

end TauCeti
