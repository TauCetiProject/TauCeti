/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Basic facts about the Laplacian

The Laplacian of an edge-disjoint union is the sum of the two Laplacians. In particular,
the Laplacians of a graph and its complement sum to the Laplacian of the complete graph.
Over any ring, the quadratic form of the Laplacian at the indicator vector of a vertex set `S`
counts the edges from `S` to its complement.
-/

open Finset Matrix

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The Laplacians of a graph and its complement sum to the vertex count times the identity
minus the all-ones matrix. -/
theorem lapMatrix_add_lapMatrix_compl (R : Type*) [AddGroupWithOne R] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.lapMatrix R + Gᶜ.lapMatrix R = (Fintype.card V : Matrix V V R) - Matrix.of 1 := by
  have htop : (G ⊔ Gᶜ).lapMatrix R = (⊤ : SimpleGraph V).lapMatrix R := by
    congr 1
    exact sup_compl_eq_top
  rw [← lapMatrix_sup_of_disjoint R disjoint_compl_right, htop, lapMatrix_top]

/-- **The Laplacian quadratic form counts a cut.** Over any ring, the quadratic form of the
Laplacian at the indicator vector of a vertex set `S` is the number of edges from `S` to its
complement. -/
theorem dotProduct_lapMatrix_mulVec_indicator (G : SimpleGraph V) [DecidableRel G.Adj]
    {R : Type*} [NonAssocRing R] (S : Finset V) :
    (S : Set V).indicator 1 ⬝ᵥ (G.lapMatrix R *ᵥ (S : Set V).indicator 1) =
      (#(G.interedges S Sᶜ) : R) := by
  have hrow (x : V) (hx : x ∈ S) :
      (G.lapMatrix R *ᵥ (S : Set V).indicator 1) x = (#{y ∈ Sᶜ | G.Adj x y} : R) := by
    rw [lapMatrix_mulVec_apply']
    calc ∑ y ∈ G.neighborFinset x, ((S : Set V).indicator 1 x - (S : Set V).indicator 1 y : R)
        = ∑ y ∈ G.neighborFinset x, if y ∉ S then (1 : R) else 0 :=
          sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ S <;> simp [hx, hy]
      _ = _ := by
        rw [sum_boole]
        congr 2
        ext y
        simp [and_comm]
  rw [card_interedges_eq_sum, Nat.cast_sum, dotProduct]
  simp only [Set.indicator_apply, mem_coe, Pi.one_apply, ite_mul, one_mul, zero_mul,
    ← sum_filter, filter_mem_eq_inter, univ_inter]
  exact sum_congr rfl hrow

end SimpleGraph
