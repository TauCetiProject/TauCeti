/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
import TauCeti.Combinatorics.SimpleGraph.Dart.Basic

/-!
# Walk-regular graphs

A locally finite graph is *walk-regular* when, for every `h`, the number of closed walks of
length `h` at a vertex does not depend on the vertex. For a finite graph with adjacency matrix
`A` this says that every power `A ^ h` has constant diagonal.

The closed walks of length `2` at `x` go to a neighbour of `x` and back, so a walk-regular graph
is regular. The closed walks of length `3` at `x` are the two orientations of the triangles
through `x`, that is, of the edges joining two neighbours of `x`; so in a finite walk-regular
graph every vertex lies in the same number of triangles.

## Main definitions

* `SimpleGraph.IsWalkRegular G`: the number of closed walks of each length at a vertex of `G` does
  not depend on the vertex.

## Main results

* `SimpleGraph.isWalkRegular_iff_adjMatrix_pow`: a finite graph is walk-regular if and only if
  every power of its adjacency matrix, over a semiring of characteristic zero, has constant
  diagonal.
* `SimpleGraph.card_finsetWalkLength_two_self`: a vertex `x` has `G.degree x` closed walks of
  length `2`.
* `SimpleGraph.IsWalkRegular.exists_isRegularOfDegree`: a walk-regular graph is regular.
* `SimpleGraph.card_finsetWalkLength_three_self`: the number of closed walks of length `3` at `x`
  is twice the number of edges joining two neighbours of `x`.
* `SimpleGraph.IsWalkRegular.card_filter_edgeFinset_adj_eq`: in a finite walk-regular graph the
  number of edges joining two neighbours of a vertex, which is the number of triangles through
  the vertex, does not depend on the vertex.

## References

* D. Cvetković, P. Rowlinson, S. Simić, *Eigenspaces of Graphs*, Encyclopedia of Mathematics and
  its Applications 66, Cambridge University Press, 1997: §4.1, p. 79.
* C. D. Godsil, *Algebraic Combinatorics*, Chapman and Hall, 1993: Chapter 5, §3, p. 81.
* A. E. Brouwer, W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012: §15.1, p. 222.

The definition and the regularity statement are adapted from B. Braams, `lean-ASGT`
(<https://github.com/bjbraams/lean-ASGT>), file
`ASGT/GraphSymmetryAndCayleyGraphs/Automorphisms.lean` (`IsWalkRegular`,
`isWalkRegular_iff_adjMatrix_pow`, `IsWalkRegular.exists_isRegularOfDegree`).
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

section LocallyFinite

variable [G.LocallyFinite]

/-- A locally finite graph is *walk-regular* when, for each length `h`, the number of closed walks
of length `h` at a vertex does not depend on the vertex. -/
def IsWalkRegular : Prop :=
  ∀ (h : ℕ) (x y : V), #(G.finsetWalkLength h x x) = #(G.finsetWalkLength h y y)

/-- A graph is walk-regular exactly when any two vertices have the same number of closed walks of
each length. -/
theorem isWalkRegular_iff :
    G.IsWalkRegular ↔
      ∀ (h : ℕ) (x y : V), #(G.finsetWalkLength h x x) = #(G.finsetWalkLength h y y) :=
  (Iff.rfl)

/-- A vertex `x` has `G.degree x` closed walks of length `2`: such a walk goes to a neighbour of
`x` and back. -/
theorem card_finsetWalkLength_two_self (x : V) : #(G.finsetWalkLength 2 x x) = G.degree x := by
  rw [← card_set_walk_length_eq, ← card_neighborSet_eq_degree]
  -- The set `{p | p.length = 2}`, as a type, is the subtype `{p // p.length = 2}`.
  exact Fintype.card_congr ((G.walkLengthTwoEquivCommonNeighbors x x).trans
    (Equiv.subtypeEquivRight fun v ↦ by rw [commonNeighbors_eq, Set.inter_self]))

variable {G} in
/-- **Walk-regular graphs are regular**: the degree of a vertex is its number of closed walks of
length `2`. On the empty vertex type every degree `k` works. -/
theorem IsWalkRegular.exists_isRegularOfDegree (h : G.IsWalkRegular) :
    ∃ k, G.IsRegularOfDegree k := by
  rcases isEmpty_or_nonempty V with hV | ⟨⟨x⟩⟩
  · exact ⟨0, fun v ↦ (hV.false v).elim⟩
  · refine ⟨G.degree x, fun y ↦ ?_⟩
    rw [← card_finsetWalkLength_two_self, ← card_finsetWalkLength_two_self, h 2 y x]

end LocallyFinite

section Fintype

variable [Fintype V] [DecidableRel G.Adj]

/-- A finite graph is walk-regular if and only if every power of its adjacency matrix, over a
semiring of characteristic zero, has constant diagonal. -/
theorem isWalkRegular_iff_adjMatrix_pow {R : Type*} [Semiring R] [CharZero R] :
    G.IsWalkRegular ↔ ∀ (h : ℕ) (x y : V), (G.adjMatrix R ^ h) x x = (G.adjMatrix R ^ h) y y := by
  simp only [isWalkRegular_iff, adjMatrix_pow_apply_eq_card_walk, card_set_walk_length_eq,
    Nat.cast_inj]

/-- The number of closed walks of length `3` at `x` is twice the number of edges joining two
neighbours of `x`: a closed walk `x, y, z, x` is an orientation of the edge `s(y, z)`. -/
theorem card_finsetWalkLength_three_self (x : V) :
    #(G.finsetWalkLength 3 x x) = 2 * #{e ∈ G.edgeFinset | ∀ v ∈ e, G.Adj x v} := by
  have hpow : (G.adjMatrix ℕ ^ 3) x x = ∑ y, ∑ z,
      if G.Adj y z then (if G.Adj x y ∧ G.Adj x z then 1 else 0) else 0 := by
    rw [pow_succ, pow_two, Matrix.mul_apply]
    simp only [Matrix.mul_apply, adjMatrix_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj y z <;> by_cases h3 : G.Adj x z <;>
      simp [h1, h2, h3, G.adj_comm z x]
  rw [← card_set_walk_length_eq, ← Nat.cast_id (Fintype.card _),
    ← adjMatrix_pow_apply_eq_card_walk, hpow, sum_sum_ite_adj_eq_sum_edgeFinset, card_filter,
    mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ a b =>
  rw [Sym2.lift_mk]
  by_cases ha : G.Adj x a <;> by_cases hb : G.Adj x b <;> simp [ha, hb]

variable {G} in
/-- In a finite walk-regular graph the number of edges joining two neighbours of a vertex does not
depend on the vertex. These edges correspond to the triangles through the vertex, so every vertex
lies in the same number of triangles. -/
theorem IsWalkRegular.card_filter_edgeFinset_adj_eq (h : G.IsWalkRegular) (x y : V) :
    #{e ∈ G.edgeFinset | ∀ v ∈ e, G.Adj x v} = #{e ∈ G.edgeFinset | ∀ v ∈ e, G.Adj y v} := by
  have h3 := h 3 x y
  rw [card_finsetWalkLength_three_self, card_finsetWalkLength_three_self] at h3
  exact Nat.eq_of_mul_eq_mul_left two_pos h3

end Fintype

end SimpleGraph
