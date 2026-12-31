/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.MultiDigraph.Neighborhood
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Cast.Order.Basic

/-!
# Adjacency matrices of multidigraphs

The adjacency matrix `G.adjMatrix R` of a multidigraph `G` has as `(u, v)` entry the number of
edges from `u` to `v`, cast into `R`; parallel edges are counted with multiplicity and a loop at
`v` contributes one to the diagonal entry at `v`. The matrix records the edge counts but forgets
the identities of the edges.

Row `u` of the adjacency matrix sums to the out-degree of `u`
(`TauCeti.MultiDigraph.sum_adjMatrix_row`) and column `v` sums to the in-degree of `v`
(`TauCeti.MultiDigraph.sum_adjMatrix_col`), so in characteristic zero a multidigraph is regular
of degree `r` exactly when every row and every column of its adjacency matrix sums to `r`
(`TauCeti.MultiDigraph.isRegularOfDegree_iff_sum_adjMatrix`). Multiplying a vector `x` by the
adjacency matrix sums `x` over the targets of the out-edges of each vertex
(`TauCeti.MultiDigraph.adjMatrix_mulVec_apply`), and the number of edges from `S` to `T` is the
sum of the entries of the `S × T` block (`TauCeti.MultiDigraph.card_interedges_eq_sum_adjMatrix`).
-/

public section

open Finset Matrix

namespace TauCeti

namespace MultiDigraph

variable {V E : Type*} (G : MultiDigraph V E) [Fintype E] [DecidableEq V] (R : Type*)

/-- The adjacency matrix of a multidigraph: its `(u, v)` entry is the number of edges from `u`
to `v`, cast into `R`. -/
def adjMatrix [NatCast R] : Matrix V V R :=
  Matrix.of fun u v ↦ (#{e | G.src e = u ∧ G.tgt e = v} : R)

@[simp]
theorem adjMatrix_apply [NatCast R] (u v : V) :
    G.adjMatrix R u v = (#{e | G.src e = u ∧ G.tgt e = v} : R) := by
  rw [adjMatrix, of_apply]

/-- The adjacency matrix over any `R` is the cast of the adjacency matrix over `ℕ`. -/
@[simp]
theorem map_adjMatrix [NatCast R] : (G.adjMatrix ℕ).map (Nat.cast : ℕ → R) = G.adjMatrix R := by
  ext u v
  simp

/-- The `(u, v)` entry of the adjacency matrix counts the edges from `{u}` to `{v}`. -/
theorem adjMatrix_apply_eq_card_interedges [NatCast R] (u v : V) :
    G.adjMatrix R u v = (#(G.interedges {u} {v}) : R) := by
  rw [adjMatrix_apply]
  congr 2
  ext e
  simp

variable {R}

section Order

variable [AddMonoidWithOne R] [PartialOrder R] [AddLeftMono R] [ZeroLEOneClass R]

theorem adjMatrix_nonneg (u v : V) : 0 ≤ G.adjMatrix R u v := by
  rw [adjMatrix_apply]
  exact Nat.cast_nonneg' _

/-- An entry of the adjacency matrix is positive exactly when there is an edge between the two
vertices. -/
theorem adjMatrix_pos_iff [NeZero (1 : R)] {u v : V} :
    0 < G.adjMatrix R u v ↔ ∃ e, G.src e = u ∧ G.tgt e = v := by
  rw [adjMatrix_apply, Nat.cast_pos', card_pos]
  simp [Finset.Nonempty]

end Order

/-- The number of edges from `S` to `T` is the sum of the entries of the adjacency matrix in the
rows of `S` and the columns of `T`. -/
theorem card_interedges_eq_sum_adjMatrix [AddCommMonoidWithOne R] (S T : Finset V) :
    (#(G.interedges S T) : R) = ∑ u ∈ S, ∑ v ∈ T, G.adjMatrix R u v := by
  have h := sum_card_fiberwise_eq_card_filter univ (S ×ˢ T) fun e ↦ (G.src e, G.tgt e)
  simp only [sum_product, Prod.mk.injEq, mem_product] at h
  simp only [adjMatrix_apply, ← Nat.cast_sum, h]
  congr 2
  ext
  simp

section Fintype

variable [Fintype V]

/-- Row `u` of the adjacency matrix sums to the out-degree of `u`. -/
theorem sum_adjMatrix_row [AddCommMonoidWithOne R] (u : V) :
    ∑ v, G.adjMatrix R u v = G.outDegree u := by
  rw [← sum_singleton (fun u ↦ ∑ v, G.adjMatrix R u v) u, ← card_interedges_eq_sum_adjMatrix,
    interedges_singleton_univ, card_outEdges]

/-- Column `v` of the adjacency matrix sums to the in-degree of `v`. -/
theorem sum_adjMatrix_col [AddCommMonoidWithOne R] (v : V) :
    ∑ u, G.adjMatrix R u v = G.inDegree v := by
  rw [← sum_singleton (fun v ↦ ∑ u, G.adjMatrix R u v) v, sum_comm,
    ← card_interedges_eq_sum_adjMatrix, interedges_univ_singleton, card_inEdges]

/-- Multiplying a vector by the adjacency matrix sums it over the targets of the out-edges. -/
theorem adjMatrix_mulVec_apply [NonAssocSemiring R] (x : V → R) (u : V) :
    (G.adjMatrix R *ᵥ x) u = ∑ e ∈ G.outEdges u, x (G.tgt e) := by
  rw [mulVec, dotProduct, ← sum_fiberwise' (G.outEdges u) G.tgt x]
  refine sum_congr rfl fun v _ ↦ ?_
  have hv : {e ∈ G.outEdges u | G.tgt e = v} = ({e | G.src e = u ∧ G.tgt e = v} : Finset E) := by
    ext
    simp
  rw [sum_const, nsmul_eq_mul, adjMatrix_apply, hv]

/-- Multiplying a row vector by the adjacency matrix sums it over the sources of the in-edges. -/
theorem vecMul_adjMatrix_apply [NonAssocSemiring R] (x : V → R) (v : V) :
    (x ᵥ* G.adjMatrix R) v = ∑ e ∈ G.inEdges v, x (G.src e) := by
  rw [vecMul, dotProduct, ← sum_fiberwise' (G.inEdges v) G.src x]
  refine sum_congr rfl fun u _ ↦ ?_
  have hu : {e ∈ G.inEdges v | G.src e = u} = ({e | G.src e = u ∧ G.tgt e = v} : Finset E) := by
    ext
    simp [and_comm]
  rw [sum_const, nsmul_eq_mul, adjMatrix_apply, Nat.cast_comm, hu]

/-- The adjacency matrix sends the constant vector `1` to the vector of out-degrees. -/
@[simp]
theorem adjMatrix_mulVec_one [NonAssocSemiring R] :
    G.adjMatrix R *ᵥ 1 = fun u ↦ (G.outDegree u : R) := by
  ext u
  simp [adjMatrix_mulVec_apply]

/-- The constant row vector `1` times the adjacency matrix is the vector of in-degrees. -/
@[simp]
theorem one_vecMul_adjMatrix [NonAssocSemiring R] :
    1 ᵥ* G.adjMatrix R = fun v ↦ (G.inDegree v : R) := by
  ext v
  simp [vecMul_adjMatrix_apply]

/-- In characteristic zero, a multidigraph is regular of degree `r` exactly when every row and
every column of its adjacency matrix sums to `r`. -/
theorem isRegularOfDegree_iff_sum_adjMatrix [AddCommMonoidWithOne R] [CharZero R] {r : ℕ} :
    G.IsRegularOfDegree r ↔
      (∀ u, ∑ v, G.adjMatrix R u v = r) ∧ ∀ v, ∑ u, G.adjMatrix R u v = r := by
  simp only [isRegularOfDegree_iff, sum_adjMatrix_row, sum_adjMatrix_col, Nat.cast_inj]

end Fintype

end MultiDigraph

end TauCeti
