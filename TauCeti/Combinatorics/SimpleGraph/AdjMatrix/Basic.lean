/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# The adjacency, degree and Laplacian matrices

The adjacency matrix `G.adjMatrix R` and the degree matrix `G.degMatrix R` of a simple graph have
entries built from `0`, `1` and natural-number casts, so applying a coefficient map entrywise
gives the same matrix over the target ring; in particular an equality of characteristic
polynomials of adjacency matrices over `ℚ` holds over every commutative ring. The entries of the
square of the adjacency matrix count common neighbours, and the row sums of the adjacency matrix
of a `d`-regular graph are `d`.

The adjacency, degree and Laplacian matrices are additive over the union `G ⊔ H` of two
edge-disjoint graphs on one vertex type. Consequently, for `G ≤ H` the Laplacian of the graph
`H \ G` of the edges of `H` not in `G` is the difference `L(H) - L(G)`; comparisons of Laplacian
spectra under adding edges rest on this decomposition.

## Main results

* `SimpleGraph.adjMatrix_map`: the adjacency matrix is preserved by any map sending `0` to `0`
  and `1` to `1`.
* `SimpleGraph.degMatrix_map`: the degree matrix is preserved by any additive map sending `1`
  to `1`.
* `SimpleGraph.charpoly_adjMatrix_eq_of_rat`: two graphs whose rational adjacency matrices have
  the same characteristic polynomial have this property over every commutative ring.
* `SimpleGraph.adjMatrix_compl_eq_of_one_sub_one_sub_adjMatrix`: the adjacency matrix of the
  complement is `J - I - A`, where `J` is the all-ones matrix.
* `SimpleGraph.sum_filter_adjMatrix_apply`: the sum of row `v` of `A` over the vertices
  satisfying `p` is the number of neighbours of `v` satisfying `p`.
* `SimpleGraph.adjMatrix_apply_nonneg`, `SimpleGraph.adjMatrix_apply_pos_iff`: the entries of
  the adjacency matrix are nonnegative, and positive exactly at the edges.
* `SimpleGraph.adjMatrix_sq_apply`: the `(v, w)` entry of `A²` is the number of common neighbours
  of `v` and `w`.
* `SimpleGraph.IsRegularOfDegree.adjMatrix_mul_of_one`: for a `d`-regular graph, `A J = d J`,
  where `J` is the all-ones matrix; equivalently `(A - d I) J = 0`
  (`SimpleGraph.IsRegularOfDegree.adjMatrix_sub_smul_one_mul_of_one`).
* `SimpleGraph.adjMatrix_sup_of_disjoint`, `SimpleGraph.degMatrix_sup_of_disjoint`,
  `SimpleGraph.lapMatrix_sup_of_disjoint`: the matrices of the union of two edge-disjoint graphs
  are the sums of their matrices.
* `SimpleGraph.lapMatrix_sdiff_of_le`: for `G ≤ H`, `L(H \ G) = L(H) - L(G)`.
-/

public section

open Matrix

namespace SimpleGraph

variable {V R S F : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] [FunLike F R S]

/-- The adjacency matrix is preserved by any map sending `0` to `0` and `1` to `1`. -/
@[simp]
theorem adjMatrix_map [Zero R] [One R] [Zero S] [One S] [ZeroHomClass F R S] [OneHomClass F R S]
    (f : F) : (G.adjMatrix R).map f = G.adjMatrix S := by
  ext v w
  simp [apply_ite f]

/-- The degree matrix is preserved by any additive map sending `1` to `1`. -/
@[simp]
theorem degMatrix_map [AddMonoidWithOne R] [AddMonoidWithOne S] [AddMonoidHomClass F R S]
    [OneHomClass F R S] [Fintype V] [DecidableEq V] (f : F) :
    (G.degMatrix R).map f = G.degMatrix S := by
  ext v w
  simp [degMatrix, diagonal_apply, apply_ite f, map_natCast' f (map_one f)]

variable (R) in
/-- Two graphs whose adjacency matrices over `ℚ` have the same characteristic polynomial have
adjacency matrices with the same characteristic polynomial over every commutative ring `R`. -/
theorem charpoly_adjMatrix_eq_of_rat [Fintype V] [DecidableEq V] {W : Type*} [Fintype W]
    [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]
    (h : (G.adjMatrix ℚ).charpoly = (H.adjMatrix ℚ).charpoly) [CommRing R] :
    (G.adjMatrix R).charpoly = (H.adjMatrix R).charpoly := by
  -- both polynomials come from `ℤ[X]`, which injects into `ℚ[X]`
  have hℤ : (G.adjMatrix ℤ).charpoly = (H.adjMatrix ℤ).charpoly := by
    refine Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_
    rw [← charpoly_map, ← charpoly_map, adjMatrix_map, adjMatrix_map, h]
  rw [← adjMatrix_map (G := G) (R := ℤ) (Int.castRingHom R),
    ← adjMatrix_map (G := H) (R := ℤ) (Int.castRingHom R), charpoly_map, charpoly_map, hℤ]

/-- The adjacency matrix of the complement of `G` is `J - I - A`, where `J` is the all-ones matrix
and `A` is the adjacency matrix of `G`. -/
theorem adjMatrix_compl_eq_of_one_sub_one_sub_adjMatrix [DecidableEq V] [AddGroup R] [One R] :
    Gᶜ.adjMatrix R = of 1 - 1 - G.adjMatrix R := by
  ext v w
  by_cases h : v = w
  · simp [h]
  · by_cases hG : G.Adj v w <;> simp [h, hG]

open Finset in
/-- The sum of row `v` of the adjacency matrix over the vertices satisfying `p` is the number of
neighbours of `v` satisfying `p`. -/
theorem sum_filter_adjMatrix_apply [Fintype V] [AddCommMonoidWithOne R] (p : V → Prop)
    [DecidablePred p] (v : V) :
    ∑ w with p w, G.adjMatrix R v w = (#{w ∈ G.neighborFinset v | p w} : R) := by
  rw [neighborFinset_eq_filter, filter_filter]
  simp [sum_boole, filter_filter, and_comm]

/-- The entries of the adjacency matrix are nonnegative in any order in which `0 ≤ 1`. -/
theorem adjMatrix_apply_nonneg [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] (v w : V) :
    0 ≤ G.adjMatrix R v w := by
  rw [adjMatrix_apply]
  split_ifs
  exacts [zero_le_one, le_rfl]

/-- In an order in which `0 < 1`, the `(v, w)` entry of the adjacency matrix is positive exactly
when `v` and `w` are adjacent. -/
theorem adjMatrix_apply_pos_iff [Zero R] [One R] [PartialOrder R] [ZeroLEOneClass R]
    [NeZero (1 : R)] (v w : V) : 0 < G.adjMatrix R v w ↔ G.Adj v w := by
  rw [adjMatrix_apply]
  split_ifs with h <;> simp [h]

/-- The `(v, w)` entry of the square of the adjacency matrix is the number of common neighbours
of `v` and `w`; on the diagonal this is the degree of `v`. -/
theorem adjMatrix_sq_apply [Fintype V] [DecidableEq V] [Semiring R] (v w : V) :
    (G.adjMatrix R ^ 2) v w = Fintype.card (G.commonNeighbors v w) := by
  rw [sq, adjMatrix_mul_apply, Fintype.card_subtype]
  simp only [adjMatrix_apply, Finset.sum_boole]
  congr 2
  ext u
  simp [commonNeighbors, adj_comm]

/-- For a graph that is regular of degree `d`, the product of the adjacency matrix with the
all-ones matrix `J` is `d • J`. -/
theorem IsRegularOfDegree.adjMatrix_mul_of_one [Fintype V] [NonAssocSemiring R] {d : ℕ}
    (hd : G.IsRegularOfDegree d) :
    G.adjMatrix R * Matrix.of (fun _ _ ↦ (1 : R)) = (d : R) • Matrix.of (fun _ _ ↦ (1 : R)) := by
  ext v w
  simp [adjMatrix_mul_apply, hd v]

/-- For a graph that is regular of degree `d`, `(A - d I) J = 0`, where `J` is the all-ones
matrix. -/
theorem IsRegularOfDegree.adjMatrix_sub_smul_one_mul_of_one [Fintype V] [DecidableEq V] [Ring R]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (G.adjMatrix R - (d : R) • 1) * Matrix.of (fun _ _ ↦ (1 : R)) = 0 := by
  simp [sub_mul, hd.adjMatrix_mul_of_one]

/-! ### Edge-disjoint unions -/

section Disjoint

variable (R) {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The adjacency matrix of the union of two edge-disjoint graphs is the sum of their adjacency
matrices. -/
theorem adjMatrix_sup_of_disjoint [AddZeroClass R] [One R] [DecidableRel (G ⊔ H).Adj]
    (h : Disjoint G H) : (G ⊔ H).adjMatrix R = G.adjMatrix R + H.adjMatrix R := by
  ext v w
  by_cases hG : G.Adj v w
  · have hH : ¬H.Adj v w := disjoint_left.mp h v w hG
    simp [hG, hH]
  · by_cases hH : H.Adj v w <;> simp [hG, hH]

/-- The degree matrix of the union of two edge-disjoint graphs is the sum of their degree
matrices. -/
theorem degMatrix_sup_of_disjoint [AddMonoidWithOne R] [Fintype V] [DecidableEq V]
    [DecidableRel (G ⊔ H).Adj] (h : Disjoint G H) :
    (G ⊔ H).degMatrix R = G.degMatrix R + H.degMatrix R := by
  simp only [degMatrix, diagonal_add, degree_sup_of_disjoint _ h, Nat.cast_add]

/-- The Laplacian of the union of two edge-disjoint graphs is the sum of their Laplacians. -/
theorem lapMatrix_sup_of_disjoint [AddGroupWithOne R] [Fintype V] [DecidableEq V]
    [DecidableRel (G ⊔ H).Adj] (h : Disjoint G H) :
    (G ⊔ H).lapMatrix R = G.lapMatrix R + H.lapMatrix R := by
  rw [lapMatrix.eq_1 R (G ⊔ H), degMatrix_sup_of_disjoint R h, adjMatrix_sup_of_disjoint R h]
  -- `R` need not be commutative, but the matrices involved commute: their entries are casts.
  refine AddCommute.add_sub_add_comm (Matrix.ext fun v w => ?_) (Matrix.ext fun v w => ?_) <;>
    by_cases hG : G.Adj v w
  · simp [hG, disjoint_left.mp h v w hG]
  · simp [hG]
  · simp [hG, hG.ne, degMatrix]
  · simp [hG]

/-- If `G ≤ H`, the Laplacian of the graph `H \ G` of the edges of `H` not in `G` is the
difference of the Laplacians of `H` and `G`. -/
theorem lapMatrix_sdiff_of_le [AddGroupWithOne R] [Fintype V] [DecidableEq V]
    [DecidableRel (H \ G).Adj] (h : G ≤ H) :
    (H \ G).lapMatrix R = H.lapMatrix R - G.lapMatrix R := by
  have hsup : H.lapMatrix R = (H \ G ⊔ G).lapMatrix R := by
    -- The two sides differ only in the graph, `H = H \ G ⊔ G`, and its decidability instance.
    congr!
    exact (sdiff_sup_cancel h).symm
  rw [hsup, lapMatrix_sup_of_disjoint R disjoint_sdiff_self_left, add_sub_cancel_right]

end Disjoint

end SimpleGraph
