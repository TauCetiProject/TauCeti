/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import TauCeti.Combinatorics.SimpleGraph.Dart.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.SimpleGraph.Density
import TauCeti.Data.Matrix.DotProduct

/-!
# Quadratic forms of the adjacency, degree and Laplacian matrices

For a finite simple graph `G` and a vector `u : V → R`, the quadratic forms of the adjacency
matrix `A`, the degree matrix `D` and the Laplacian `L = D - A` are sums over the edges of `G`:

* `uᵀ A u = 2 ∑_{xy ∈ E} u_x u_y` over a commutative semiring,
* `uᵀ D u = ∑_{xy ∈ E} (u_x² + u_y²)` over a semiring,
* `uᵀ L w = ∑_{xy ∈ E} (u_x - u_y) (w_x - w_y)` and `uᵀ L u = ∑_{xy ∈ E} (u_x - u_y)²` over a
  ring.

Each edge is counted once. Mathlib's `SimpleGraph.lapMatrix_toLinearMap₂'` gives the Laplacian
form over a field of characteristic zero as half of a double sum over the ordered adjacent pairs;
the form here holds over every ring. At the indicator vector of a vertex set `S` the Laplacian
form counts the edges from `S` to its complement. At an entrywise product `a ψ` over a commutative
ring the Laplacian form is `∑_v a_v² ψ_v (L ψ)_v + ∑_{xy ∈ E} (a_x - a_y)² ψ_x ψ_y`; for an
eigenvector `ψ` the second sum is the deviation of the form from the eigenvalue, the remainder
whose vanishing gives the equality case in the proof of the weak nodal domain theorem of Davies,
Gladwell, Leydold and Stadler. For a general symmetric matrix the corresponding identity is
`Matrix.IsSymm.sum_sum_mul_sub_sq_mul_mul`.

## Main results

* `SimpleGraph.dotProduct_mulVec_adjMatrix_self`: the quadratic form of `A`.
* `SimpleGraph.dotProduct_mulVec_degMatrix_self`: the quadratic form of `D`.
* `SimpleGraph.sum_sum_ite_adj_sq_add_sq`: the sum of `u x² + u y²` over ordered pairs of
  adjacent vertices is `2 uᵀ D u`.
* `SimpleGraph.dotProduct_mulVec_degMatrix_nonneg`, `SimpleGraph.posSemidef_degMatrix`:
  `0 ≤ xᵀ D x` over a linearly ordered ring, so `D` is positive semidefinite when the star is
  trivial.
* `SimpleGraph.one_dotProduct_mulVec_degMatrix_eq_two_mul_card_edgeFinset`,
  `SimpleGraph.one_dotProduct_mulVec_degMatrix_pos`: `𝟙ᵀ D 𝟙 = 2 #E`, and `𝟙ᵀ D 𝟙 > 0`
  if and only if the graph has an edge.
* `SimpleGraph.dotProduct_mulVec_lapMatrix`: the bilinear form of `L`.
* `SimpleGraph.dotProduct_mulVec_lapMatrix_self`: the quadratic form of `L`.
* `SimpleGraph.mul_dotProduct_mulVec_lapMatrix_mul`: the quadratic form of `L` at a product.
* `SimpleGraph.mul_dotProduct_mulVec_lapMatrix_mul_of_lapMatrix_mulVec_eq_smul`: the quadratic
  form of `L` at the product of a vector with an eigenvector of `L`.
* `SimpleGraph.lapMatrix_mulVec_indicator_apply_of_mem`,
  `SimpleGraph.lapMatrix_mulVec_indicator_apply_of_notMem`: the Laplacian of the indicator vector
  of `S` counts the neighbours of a vertex on the other side of the cut between `S` and its
  complement.
* `SimpleGraph.dotProduct_mulVec_lapMatrix_indicator`: the quadratic form of `L` at the
  indicator vector of `S` is the number of edges from `S` to its complement.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.1.
* E. B. Davies, G. M. L. Gladwell, J. Leydold and P. F. Stadler, *Discrete nodal domain
  theorems*, Linear Algebra Appl. 336 (2001), 51–60, Lemma 1 (the form at a product), numbered as
  in the preprint of Davies, Leydold and Stadler,
  [arXiv:math/0009120v1](https://arxiv.org/abs/math/0009120v1).
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The quadratic form of the adjacency matrix: `uᵀ A u = 2 ∑_{xy ∈ E} u_x u_y`. -/
theorem dotProduct_mulVec_adjMatrix_self {R : Type*} [CommSemiring R] (u : V → R) :
    u ⬝ᵥ (G.adjMatrix R *ᵥ u) =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ u x * u y, fun _ _ ↦ mul_comm _ _⟩ e := by
  rw [dotProduct_mulVec_adjMatrix, sum_sum_ite_adj_eq_sum_edgeFinset, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y => simp [mul_comm (u y), two_mul]

variable [DecidableEq V]

/-- The quadratic form of the degree matrix: `uᵀ D u = ∑_{xy ∈ E} (u_x² + u_y²)`. -/
theorem dotProduct_mulVec_degMatrix_self {R : Type*} [Semiring R] (u : V → R) :
    u ⬝ᵥ (G.degMatrix R *ᵥ u) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ u x ^ 2 + u y ^ 2, fun _ _ ↦ add_comm _ _⟩ e := by
  rw [← sum_sum_ite_adj_eq_sum_edgeFinset]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [degMatrix_mulVec_apply, G.degree_eq_sum_if_adj (R := R), sum_mul, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp [sq]

/-- The sum of `u x² + u y²` over the ordered pairs of adjacent vertices is `2 uᵀ D u`. -/
theorem sum_sum_ite_adj_sq_add_sq {R : Type*} [Semiring R] (u : V → R) :
    (∑ x, ∑ y, if G.Adj x y then u x ^ 2 + u y ^ 2 else 0) = 2 * u ⬝ᵥ (G.degMatrix R *ᵥ u) := by
  rw [sum_sum_ite_adj_eq_sum_edgeFinset, dotProduct_mulVec_degMatrix_self, mul_sum]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ x y => simp only [Sym2.lift_mk]; rw [add_comm (u y ^ 2) (u x ^ 2), two_mul]

/-- The quadratic form of the degree matrix is nonnegative: `0 ≤ xᵀ D x` for every vector `x`
over a linearly ordered ring. -/
theorem dotProduct_mulVec_degMatrix_nonneg {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    (x : V → R) : 0 ≤ x ⬝ᵥ (G.degMatrix R *ᵥ x) := by
  rw [dotProduct_mulVec_degMatrix_self]
  refine sum_nonneg fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b => rw [Sym2.lift_mk]; exact add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- The degree quadratic form at the all-ones vector counts each edge twice:
`𝟙ᵀ D 𝟙 = 2 #E`. -/
theorem one_dotProduct_mulVec_degMatrix_eq_two_mul_card_edgeFinset {R : Type*}
    [NonAssocSemiring R] : (1 : V → R) ⬝ᵥ (G.degMatrix R *ᵥ 1) = 2 * (#G.edgeFinset : R) := by
  simp only [dotProduct, degMatrix_mulVec_apply, Pi.one_apply, one_mul, mul_one]
  rw [← Nat.cast_sum, sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

variable {G} in
/-- The all-ones vector `𝟙` has `𝟙ᵀ D 𝟙 > 0` if and only if the graph has an edge. -/
theorem one_dotProduct_mulVec_degMatrix_pos {R : Type*} [Semiring R] [PartialOrder R]
    [IsStrictOrderedRing R] :
    0 < (1 : V → R) ⬝ᵥ (G.degMatrix R *ᵥ 1) ↔ G ≠ ⊥ := by
  rw [one_dotProduct_mulVec_degMatrix_eq_two_mul_card_edgeFinset]
  refine ⟨fun h hG ↦ ?_, fun hG ↦
    mul_pos two_pos (Nat.cast_pos.2 (card_pos.2 (edgeFinset_nonempty.2 hG)))⟩
  rw [edgeFinset_eq_empty.2 hG] at h
  simp at h

/-- The degree matrix is positive semidefinite. -/
theorem posSemidef_degMatrix (R : Type*) [Ring R] [LinearOrder R] [IsOrderedRing R]
    [StarRing R] [TrivialStar R] : (G.degMatrix R).PosSemidef :=
  .of_dotProduct_mulVec_nonneg (G.isHermitian_degMatrix R) fun u ↦ by
    rw [star_trivial]; exact G.dotProduct_mulVec_degMatrix_nonneg u

/-- The bilinear form of the Laplacian: `uᵀ L w = ∑_{xy ∈ E} (u_x - u_y) (w_x - w_y)`. -/
theorem dotProduct_mulVec_lapMatrix {R : Type*} [Ring R] (u w : V → R) :
    u ⬝ᵥ (G.lapMatrix R *ᵥ w) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ (u x - u y) * (w x - w y),
        fun _ _ ↦ by dsimp only; noncomm_ring⟩ e := by
  -- Row `x` of `L w` sums `w x - w y` over the neighbours `y` of `x`; each edge `xy` then
  -- collects `u x (w x - w y) + u y (w y - w x)`.
  calc u ⬝ᵥ (G.lapMatrix R *ᵥ w)
      = ∑ x, ∑ y, if G.Adj x y then u x * (w x - w y) else 0 := by
        simp only [dotProduct, lapMatrix_mulVec_apply', mul_sum, neighborFinset_eq_filter,
          sum_filter, mul_ite, mul_zero]
    _ = _ := by
        rw [sum_sum_ite_adj_eq_sum_edgeFinset]
        refine sum_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with | _ x y => simp only [Sym2.lift_mk]; noncomm_ring

/-- The quadratic form of the Laplacian: `uᵀ L u = ∑_{xy ∈ E} (u_x - u_y)²`. -/
theorem dotProduct_mulVec_lapMatrix_self {R : Type*} [Ring R] (u : V → R) :
    u ⬝ᵥ (G.lapMatrix R *ᵥ u) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ (u x - u y) ^ 2,
        fun _ _ ↦ by dsimp only; rw [← neg_sub, neg_sq]⟩ e := by
  rw [dotProduct_mulVec_lapMatrix]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y => simp only [Sym2.lift_mk, sq]

/-- **The Laplacian form of a product.** For vectors `a` and `ψ` over a commutative ring, the
Laplacian form at their entrywise product `a ψ` is the form `∑_v a_v² ψ_v (L ψ)_v` plus
`∑_{xy ∈ E} (a_x - a_y)² ψ_x ψ_y`. When `L ψ = θ ψ` the first term is `θ ∑_v (a_v ψ_v)²`, so the
second is the difference between the form at `a ψ` and `θ` times its squared norm. -/
theorem mul_dotProduct_mulVec_lapMatrix_mul {R : Type*} [CommRing R] (a ψ : V → R) :
    (a * ψ) ⬝ᵥ (G.lapMatrix R *ᵥ (a * ψ)) =
      (a * a * ψ) ⬝ᵥ (G.lapMatrix R *ᵥ ψ) +
        ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ (a x - a y) ^ 2 * (ψ x * ψ y),
          fun _ _ ↦ by dsimp only; ring⟩ e := by
  rw [dotProduct_mulVec_lapMatrix, dotProduct_mulVec_lapMatrix, ← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ x y => simp only [Sym2.lift_mk, Pi.mul_apply]; ring

variable {G} in
/-- **The Laplacian form of a product with an eigenvector.** If `L ψ = θ ψ`, the Laplacian form at
`a ψ` is `θ` times its squared norm plus the remainder `∑_{xy ∈ E} (a_x - a_y)² ψ_x ψ_y`. -/
theorem mul_dotProduct_mulVec_lapMatrix_mul_of_lapMatrix_mulVec_eq_smul {R : Type*} [CommRing R]
    {ψ : V → R} {θ : R} (hψ : G.lapMatrix R *ᵥ ψ = θ • ψ) (a : V → R) :
    (a * ψ) ⬝ᵥ (G.lapMatrix R *ᵥ (a * ψ)) = θ * ((a * ψ) ⬝ᵥ (a * ψ)) +
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun x y ↦ (a x - a y) ^ 2 * (ψ x * ψ y),
        fun _ _ ↦ by dsimp only; ring⟩ e := by
  have hθ : (a * a * ψ) ⬝ᵥ (G.lapMatrix R *ᵥ ψ) = θ * ((a * ψ) ⬝ᵥ (a * ψ)) := by
    rw [hψ, dotProduct_smul, smul_eq_mul]
    congr 1
    exact sum_congr rfl fun v _ ↦ by simp only [Pi.mul_apply]; ring
  rw [mul_dotProduct_mulVec_lapMatrix_mul, hθ]

/-- At a vertex `v` of `S`, the Laplacian of the indicator vector of `S` is the number of
neighbours of `v` outside `S`. -/
theorem lapMatrix_mulVec_indicator_apply_of_mem {R : Type*} [NonAssocRing R] {S : Finset V}
    {v : V} (hv : v ∈ S) :
    (G.lapMatrix R *ᵥ (S : Set V).indicator 1) v = (#{w ∈ Sᶜ | G.Adj v w} : R) := by
  rw [lapMatrix_mulVec_apply']
  calc ∑ w ∈ G.neighborFinset v, ((S : Set V).indicator 1 v - (S : Set V).indicator 1 w : R)
      = ∑ w ∈ G.neighborFinset v, if w ∉ S then (1 : R) else 0 :=
        sum_congr rfl fun w _ ↦ by by_cases hw : w ∈ S <;> simp [hv, hw]
    _ = _ := by
      rw [sum_boole]
      congr 2
      ext w
      simp [and_comm]

/-- At a vertex `v` outside `S`, the Laplacian of the indicator vector of `S` is minus the number
of neighbours of `v` in `S`. -/
theorem lapMatrix_mulVec_indicator_apply_of_notMem {R : Type*} [NonAssocRing R] {S : Finset V}
    {v : V} (hv : v ∉ S) :
    (G.lapMatrix R *ᵥ (S : Set V).indicator 1) v = -(#{w ∈ S | G.Adj v w} : R) := by
  rw [lapMatrix_mulVec_apply, Set.indicator_of_notMem (mod_cast hv), mul_zero, zero_sub]
  simp [Set.indicator_apply, neighborFinset_eq_filter, filter_inter]

/-- **The Laplacian quadratic form counts a cut.** Over any ring, the quadratic form of the
Laplacian at the indicator vector of a vertex set `S` is the number of edges from `S` to its
complement. -/
theorem dotProduct_mulVec_lapMatrix_indicator {R : Type*} [NonAssocRing R] (S : Finset V) :
    (S : Set V).indicator 1 ⬝ᵥ (G.lapMatrix R *ᵥ (S : Set V).indicator 1) =
      (#(G.interedges S Sᶜ) : R) := by
  rw [indicator_one_dotProduct, card_interedges_eq_sum, Nat.cast_sum]
  exact sum_congr rfl fun _ hv ↦ G.lapMatrix_mulVec_indicator_apply_of_mem hv

end SimpleGraph
