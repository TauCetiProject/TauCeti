/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import TauCeti.Combinatorics.SimpleGraph.Clique.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.Combinatorics.SimpleGraph.Copy
import TauCeti.Combinatorics.SimpleGraph.Finite

import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.Degree
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# The adjacency, degree and Laplacian matrices

The adjacency matrix `G.adjMatrix R` and the degree matrix `G.degMatrix R` of a simple graph have
entries built from `0`, `1` and natural-number casts, so applying a coefficient map entrywise
gives the same matrix over the target ring; in particular an equality of characteristic
polynomials of adjacency matrices over `ℚ` holds over every commutative ring. The entries of the
square of the adjacency matrix count common neighbours, the trace of its cube is six times the
number of triangles, and the row sums of the adjacency matrix of a `d`-regular graph are `d`.

The minors of the adjacency matrix of small order are read off the graph: along a family
`f : Fin k → V` of vertices, which need not be injective, the minor of order `2` is `-1` if the
two vertices are adjacent and `0` otherwise, and that of order `3` is `2` if the three vertices
are pairwise adjacent and `0` otherwise. Hence the principal minors of order `1` vanish, a
principal minor of order `2` is `-1` on an edge and `0` otherwise, and one of order `3` is `2` on
a triangle and `0` otherwise. They give the first coefficients of the characteristic polynomial.

The adjacency, degree and Laplacian matrices are additive over the union `G ⊔ H` of two
edge-disjoint graphs on one vertex type. Consequently, for `G ≤ H` the Laplacian of the graph
`H \ G` of the edges of `H` not in `G` is the difference `L(H) - L(G)`; comparisons of Laplacian
spectra under adding edges rest on this decomposition.

The disjoint-union matrix identities are adapted from B. Braams, `lean-ASGT`
(https://github.com/bjbraams/lean-ASGT), `ASGT/GraphSpectra/SpectralTheory.lean`.

## Main results

* `SimpleGraph.adjMatrix_map`: the adjacency matrix is preserved by any map sending `0` to `0`
  and `1` to `1`.
* `SimpleGraph.degMatrix_map`: the degree matrix is preserved by any additive map sending `1`
  to `1`.
* `SimpleGraph.charpoly_adjMatrix_eq_of_rat`: two graphs whose rational adjacency matrices have
  the same characteristic polynomial have this property over every commutative ring.
* `SimpleGraph.adjMatrix_compl_eq_of_one_sub_one_sub_adjMatrix`: the adjacency matrix of the
  complement is `J - I - A`, where `J` is the all-ones matrix.
* `SimpleGraph.eq_of_reachable_of_adjMatrix`: for `C = φ A` with `φ ≠ 0`, over a semiring with left
  cancellation by nonzero elements, the symmetry condition `C v w κ w = C w v κ v` forces `κ` to be
  constant on connected components.
* `SimpleGraph.sum_filter_adjMatrix_apply`: the sum of row `v` of `A` over the vertices
  satisfying `p` is the number of neighbours of `v` satisfying `p`.
* `SimpleGraph.one_dotProduct_mulVec_adjMatrix_eq_two_mul_card_edgeFinset`: the adjacency
  quadratic form at the all-ones vector counts each edge twice.
* `SimpleGraph.one_dotProduct_mulVec_adjMatrix`: the entries of `A x` sum to
  `∑ v, deg v * x v`.
* `SimpleGraph.adjMatrix_apply_nonneg`, `SimpleGraph.adjMatrix_apply_pos_iff`: the entries of the
  adjacency matrix are nonnegative when `0 ≤ 1`, and positive exactly at the edges when `0 < 1`.
* `SimpleGraph.exists_walk_of_adjMatrix_pow_apply_pos`, `SimpleGraph.adjMatrix_pow_apply_pos_iff`:
  over a semiring with a translation-invariant partial order in which `0 < 1`, an entry of the
  `k`-th power of the adjacency matrix is positive exactly when a walk of length `k` joins the two
  vertices.
* `SimpleGraph.adjMatrix_pow_apply_le`: if every degree is at most `d`, the entries of `A ^ n` are
  at most `d ^ n`.
* `SimpleGraph.diagonal_mul_eq_neg_mul_diagonal_of_forall_not_adj`: a function `ε` with
  `ε v = -ε w` on every edge makes `diagonal ε` anticommute with every matrix that vanishes off
  the edges and whose entries commute with the values of `ε`.
* `SimpleGraph.adjMatrix_sq_apply`: the `(v, w)` entry of `A²` is the number of common neighbours
  of `v` and `w`.
* `SimpleGraph.trace_adjMatrix_pow_three`: `tr A³ = 6t`, where `t` is the number of triangles.
* `SimpleGraph.IsRegularOfDegree.adjMatrix_mul_of_one`,
  `SimpleGraph.IsRegularOfDegree.of_one_mul_adjMatrix`: for a `d`-regular graph,
  `A J = J A = d J`, where `J` is the all-ones matrix; equivalently `(A - d I) J = 0`
  (`SimpleGraph.IsRegularOfDegree.adjMatrix_sub_smul_one_mul_of_one`), every row of `A` sums to `d`
  (`SimpleGraph.IsRegularOfDegree.sum_adjMatrix_apply`), and, when there is a vertex and `R` is
  nontrivial, the all-ones vector is an eigenvector for `d`
  (`SimpleGraph.IsRegularOfDegree.adjMatrix_mulVec_one`).
* `SimpleGraph.exists_isRegularOfDegree_iff_commute_adjMatrix`: conversely, over a semiring of
  characteristic zero, `G` is regular if and only if `A` commutes with `J`.
* `SimpleGraph.IsRegularOfDegree.aeval_adjMatrix_mulVec_one`: on a `d`-regular graph, every row
  of `p(A)` sums to `p(d)`.
* `Matrix.of_one_mul_of_one`: the product of two all-ones matrices is `n J`, where `n` is the
  inner dimension.
* `Matrix.isIdempotentElem_inv_card_smul_of_one`: `J / n` is idempotent.
* `SimpleGraph.adjMatrix_ne_smul_one_add_smul_of_one`: over a nontrivial semiring, the adjacency
  matrix of a graph that is neither complete nor edgeless is not a linear combination of the
  identity and `J`.
* `SimpleGraph.submatrix_adjMatrix_induce`: a principal submatrix of the adjacency matrix is the
  adjacency matrix of the induced graph.
* `SimpleGraph.det_submatrix_adjMatrix_fin_two`, `SimpleGraph.det_submatrix_adjMatrix_fin_three`:
  the minors of the adjacency matrix along a family of two or three vertices.
* `SimpleGraph.det_submatrix_adjMatrix`: a principal minor of the adjacency matrix is the signed
  number of the permutations that move exactly the given vertices, each to a neighbour.
* `SimpleGraph.det_submatrix_adjMatrix_of_card_eq_one`,
  `SimpleGraph.det_submatrix_adjMatrix_of_card_eq_two`,
  `SimpleGraph.det_submatrix_adjMatrix_of_card_eq_three`: the principal minors of the adjacency
  matrix of orders `1`, `2` and `3`.
* `SimpleGraph.adjMatrix_sup_of_disjoint`, `SimpleGraph.degMatrix_sup_of_disjoint`,
  `SimpleGraph.lapMatrix_sup_of_disjoint`: the matrices of the union of two edge-disjoint graphs
  are the sums of their matrices.
* `SimpleGraph.lapMatrix_sdiff_of_le`: for `G ≤ H`, `L(H \ G) = L(H) - L(G)`.
* `SimpleGraph.Copy.adjMatrix_mulVec_le_extend`, `SimpleGraph.Copy.adjMatrix_mulVec_lt_extend`: over
  an ordered semiring in which addition is monotone, along a copy `f` of `H` in `G`, the row of
  `A_H` at `a` evaluated at a nonnegative vector `x` is at most the row of `A_G` at `f a` evaluated
  at the extension of `x` by zero; if addition is also cancellative for the order, it is strictly
  smaller when `G.Adj (f a) (f b)`, `¬ H.Adj a b` and `0 < x b`.
-/

public section

open Matrix

namespace SimpleGraph

section Decomposition

variable {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

variable [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj]

/-- The adjacency matrix of a disjoint union is block diagonal. -/
theorem adjMatrix_sum (R : Type*) [Zero R] [One R] :
    (G ⊕g H).adjMatrix R = fromBlocks (G.adjMatrix R) 0 0 (H.adjMatrix R) := by
  ext (i | i) (j | j) <;> simp [adjMatrix_apply]

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-- The degree matrix of a disjoint union is block diagonal. -/
theorem degMatrix_sum (R : Type*) [AddMonoidWithOne R] :
    (G ⊕g H).degMatrix R = fromBlocks (G.degMatrix R) 0 0 (H.degMatrix R) := by
  ext (i | i) (j | j) <;> simp [degMatrix, diagonal_apply]

/-- The Laplacian of a disjoint union is block diagonal. -/
theorem lapMatrix_sum (R : Type*) [AddGroupWithOne R] :
    (G ⊕g H).lapMatrix R = fromBlocks (G.lapMatrix R) 0 0 (H.lapMatrix R) := by
  rw [lapMatrix, adjMatrix_sum, degMatrix_sum, lapMatrix, lapMatrix]
  ext (i | i) (j | j) <;> simp

end Decomposition

section ConnectedComponent

variable {V : Type*} (G : SimpleGraph V)

/-- The adjacency matrix has no entries between different connected components. -/
theorem adjMatrix_apply_eq_zero_of_connectedComponentMk_ne [DecidableRel G.Adj] (R : Type*)
    [Zero R] [One R] {v w : V} (h : G.connectedComponentMk v ≠ G.connectedComponentMk w) :
    G.adjMatrix R v w = 0 := by
  rw [adjMatrix_apply, ite_eq_right]
  exact fun hvw ↦ (h (ConnectedComponent.connectedComponentMk_eq_of_adj hvw)).elim

/-- For `C = φ N`, with `N` the adjacency matrix of a simple graph `G` and `φ ≠ 0`, the symmetry
condition `C i j κ j = C j i κ i` forces `κ i = κ j` whenever `i` and `j` are joined by a path in
`G`: `κ` is constant on each connected component. The coefficients may lie in any semiring with
left cancellation by nonzero elements. -/
theorem eq_of_reachable_of_adjMatrix {R : Type*} [Semiring R] [IsLeftCancelMulZero R]
    [DecidableRel G.Adj] {φ : R} (hφ : φ ≠ 0) {κ : V → R}
    (hsymm : ∀ i j, (φ • G.adjMatrix R) i j * κ j = (φ • G.adjMatrix R) j i * κ i)
    {i j : V} (h : G.Reachable i j) : κ i = κ j := by
  have h' := (reachable_iff_reflTransGen i j).1 h
  clear h
  induction h' with
  | refl => rfl
  | @tail b c _ hadj ih =>
    refine ih.trans (mul_left_cancel₀ hφ ?_).symm
    simpa only [Matrix.smul_apply, smul_eq_mul, adjMatrix_apply, hadj, hadj.symm, ↓reduceIte,
      mul_one] using hsymm b c

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- The principal submatrix of the degree matrix on a connected component is the degree matrix of
the induced subgraph. -/
theorem ConnectedComponent.submatrix_degMatrix_induce_supp (R : Type*) [AddMonoidWithOne R]
    (c : G.ConnectedComponent) [Fintype c.supp] [DecidableRel (G.induce c.supp).Adj] :
    (G.degMatrix R).submatrix ((↑) : c.supp → V) (↑) = (G.induce c.supp).degMatrix R := by
  ext v w
  simp [degMatrix, diagonal_apply, Subtype.ext_iff, c.degree_induce_supp]

end ConnectedComponent

variable {V R S F : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] [FunLike F R S]

/-- The entries of `A + 2I` are `2`, `1` and `0` at equal, adjacent and distinct nonadjacent
pairs. -/
theorem adjMatrix_add_two_apply [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : Type*) [AddMonoidWithOne α] (x y : V) :
    (G.adjMatrix α + 2) x y = if x = y then 2 else if G.Adj x y then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy
    simp [ofNat_apply]
  · by_cases ha : G.Adj x y <;> simp [hxy, ha, ofNat_apply]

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

open Finset in
variable (G) in
/-- The adjacency quadratic form at the all-ones vector counts each edge twice. -/
theorem one_dotProduct_mulVec_adjMatrix_eq_two_mul_card_edgeFinset
    [Fintype V] [NonAssocSemiring R] :
    (1 : V → R) ⬝ᵥ (G.adjMatrix R *ᵥ 1) = 2 * (#G.edgeFinset : R) := by
  classical
  calc
    (1 : V → R) ⬝ᵥ (G.adjMatrix R *ᵥ 1) = (G.adjMatrix R *ᵥ 1) ⬝ᵥ 1 := by
      rw [one_dotProduct, dotProduct_one]
    _ = (Fintype.card G.Dart : R) := (G.natCast_card_dart_eq_dotProduct (α := R)).symm
    _ = 2 * (#G.edgeFinset : R) := by
      rw [G.dart_card_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

open Finset in
variable (G) in
/-- The entries of `A x` sum to the sum of the entries of `x` weighted by the degrees:
`𝟙 ⬝ᵥ A x = ∑ v, deg v * x v`. -/
theorem one_dotProduct_mulVec_adjMatrix [Fintype V] [NonAssocSemiring R] (x : V → R) :
    (1 : V → R) ⬝ᵥ (G.adjMatrix R *ᵥ x) = ∑ v, (G.degree v : R) * x v := by
  rw [dotProduct_mulVec_adjMatrix, sum_comm]
  simp [← sum_filter, adj_comm, ← neighborFinset_eq_filter, nsmul_eq_mul]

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

/-- A positive entry of the `k`-th power of the adjacency matrix gives a walk of length `k`
between the two vertices. -/
theorem exists_walk_of_adjMatrix_pow_apply_pos [Fintype V] [DecidableEq V] [Semiring R]
    [PartialOrder R] {k : ℕ} {u v : V} (h : 0 < (G.adjMatrix R ^ k) u v) :
    ∃ p : G.Walk u v, p.length = k := by
  rw [adjMatrix_pow_apply_eq_card_walk] at h
  obtain ⟨⟨p, hp⟩⟩ : Nonempty {p : G.Walk u v | p.length = k} :=
    Fintype.card_pos_iff.mp <| Nat.pos_of_ne_zero fun h0 ↦ (h0 ▸ h).ne (by simp)
  exact ⟨p, hp⟩

variable (G) in
/-- Over a semiring with a translation-invariant partial order in which `0 < 1`, an entry of the
`k`-th power of the adjacency matrix is positive if and only if a walk of length `k` joins the two
vertices. -/
theorem adjMatrix_pow_apply_pos_iff [Fintype V] [DecidableEq V] [Semiring R] [PartialOrder R]
    [AddLeftMono R] [ZeroLEOneClass R] [NeZero (1 : R)] {k : ℕ} {u v : V} :
    0 < (G.adjMatrix R ^ k) u v ↔ ∃ p : G.Walk u v, p.length = k := by
  refine ⟨exists_walk_of_adjMatrix_pow_apply_pos, fun ⟨p, hp⟩ ↦ ?_⟩
  rw [adjMatrix_pow_apply_eq_card_walk, Nat.cast_pos', Fintype.card_pos_iff]
  exact ⟨⟨p, hp⟩⟩

variable (G) in
/-- If every degree is at most `d`, then every entry of the `n`-th power of the adjacency matrix is
at most `d ^ n`: there are at most `d ^ n` walks of length `n` between two given vertices. -/
theorem adjMatrix_pow_apply_le [Fintype V] [DecidableEq V] [Semiring R] [PartialOrder R]
    [IsOrderedRing R] {d : ℕ} (hd : ∀ v, G.degree v ≤ d) (n : ℕ) (v w : V) :
    (G.adjMatrix R ^ n) v w ≤ (d : R) ^ n := by
  induction n generalizing v with
  | zero =>
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ', adjMatrix_mul_apply, pow_succ']
    calc ∑ u ∈ G.neighborFinset v, (G.adjMatrix R ^ n) u w
        ≤ G.degree v • (d : R) ^ n := Finset.sum_le_card_nsmul _ _ _ fun u _ ↦ ih u
      _ ≤ d * (d : R) ^ n := by
        rw [nsmul_eq_mul]
        gcongr
        exact hd v

omit [DecidableRel G.Adj] in
/-- If a function `ε` with values in a ring satisfies `ε v = -ε w` on every edge `v w`, then
`diagonal ε` anticommutes with every matrix `M` that vanishes off the edges, for instance a weighted
or signed adjacency matrix, provided that the entries of `M` commute with the values of `ε`. -/
theorem diagonal_mul_eq_neg_mul_diagonal_of_forall_not_adj [Fintype V] [DecidableEq V]
    [NonUnitalNonAssocRing R] {ε : V → R} {M : Matrix V V R}
    (hε : ∀ ⦃v w⦄, G.Adj v w → ε v = -ε w) (hM : ∀ v w, ¬G.Adj v w → M v w = 0)
    (hcomm : ∀ v w, Commute (ε w) (M v w)) :
    diagonal ε * M = -(M * diagonal ε) := by
  ext u v
  rw [diagonal_mul, Matrix.neg_apply, mul_diagonal]
  by_cases hadj : G.Adj u v
  · rw [hε hadj, neg_mul, (hcomm u v).eq]
  · simp [hM u v hadj]

/-- The `(v, w)` entry of the square of the adjacency matrix is the number of common neighbours
of `v` and `w`; on the diagonal this is the degree of `v`. -/
theorem adjMatrix_sq_apply [Fintype V] [DecidableEq V] [Semiring R] (v w : V) :
    (G.adjMatrix R ^ 2) v w = Fintype.card (G.commonNeighbors v w) := by
  rw [sq, adjMatrix_mul_apply, Fintype.card_subtype]
  simp only [adjMatrix_apply, Finset.sum_boole]
  congr 2
  ext u
  simp [commonNeighbors, adj_comm]

open Finset in
variable (G) in
/-- The trace of the cube of the adjacency matrix, the number of closed walks of length `3`, is
six times the number of triangles: each triangle is traversed from `3` starting vertices in `2`
directions. -/
theorem trace_adjMatrix_pow_three [Fintype V] [DecidableEq V] [Semiring R] :
    (G.adjMatrix R ^ 3).trace = 6 * #(G.cliqueFinset 3) := by
  rw [show (6 : R) * #(G.cliqueFinset 3) = ((6 * #(G.cliqueFinset 3) : ℕ) : R) by norm_num,
    ← card_adj_triples, Fintype.card_subtype, card_filter, Nat.cast_sum]
  simp only [trace, diag_apply, pow_three, Matrix.mul_apply, mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ sum_congr rfl fun z _ ↦ ?_
  by_cases hxy : G.Adj x y <;> by_cases hyz : G.Adj y z <;> by_cases hzx : G.Adj z x <;>
    simp [hxy, hyz, hzx]

/-- For a regular graph of degree `d`, the entries of `A u` sum to `d` times the sum of the
entries of `u`. -/
theorem IsRegularOfDegree.sum_adjMatrix_mulVec [Fintype V] [NonAssocSemiring R] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (u : V → R) :
    ∑ x, (G.adjMatrix R *ᵥ u) x = d * ∑ x, u x := by
  rw [← one_dotProduct, G.one_dotProduct_mulVec_adjMatrix, Finset.mul_sum]
  simp only [hd.degree_eq]

/-- For a graph that is regular of degree `d`, the product of the adjacency matrix with the
all-ones matrix `J` is `d • J`. -/
theorem IsRegularOfDegree.adjMatrix_mul_of_one [Fintype V] [NonAssocSemiring R] {d : ℕ}
    (hd : G.IsRegularOfDegree d) :
    G.adjMatrix R * Matrix.of (fun _ _ ↦ (1 : R)) = (d : R) • Matrix.of (fun _ _ ↦ (1 : R)) := by
  ext v w
  simp [adjMatrix_mul_apply, hd v]

/-- For a graph that is regular of degree `d`, the product of the all-ones matrix `J` with the
adjacency matrix is `d • J`. -/
theorem IsRegularOfDegree.of_one_mul_adjMatrix [Fintype V] [NonAssocSemiring R] {d : ℕ}
    (hd : G.IsRegularOfDegree d) :
    Matrix.of (fun _ _ ↦ (1 : R)) * G.adjMatrix R = (d : R) • Matrix.of (fun _ _ ↦ (1 : R)) := by
  ext v w
  simp [mul_adjMatrix_apply, hd w]

variable (R G) in
/-- Over a semiring of characteristic zero, a graph is regular if and only if its adjacency
matrix commutes with the all-ones matrix, since `(A J)_{v w} = deg v` and `(J A)_{v w} = deg w`.
-/
theorem exists_isRegularOfDegree_iff_commute_adjMatrix [Fintype V] [NonAssocSemiring R]
    [CharZero R] :
    (∃ k, G.IsRegularOfDegree k) ↔ Commute (G.adjMatrix R) (of fun _ _ ↦ (1 : R)) := by
  refine ⟨fun ⟨k, hk⟩ ↦ hk.adjMatrix_mul_of_one.trans hk.of_one_mul_adjMatrix.symm,
    fun h ↦ ?_⟩
  have hdeg (v w : V) : G.degree v = G.degree w := by
    simpa [adjMatrix_mul_apply, mul_adjMatrix_apply] using congrFun (congrFun h v) w
  rcases isEmpty_or_nonempty V with _ | ⟨⟨v⟩⟩
  · exact ⟨0, fun v ↦ isEmptyElim v⟩
  · exact ⟨G.degree v, fun w ↦ hdeg w v⟩

/-- For a graph that is regular of degree `d`, every row of the adjacency matrix sums to `d`. -/
theorem IsRegularOfDegree.sum_adjMatrix_apply [Fintype V] [NonAssocSemiring R] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (v : V) : ∑ w, G.adjMatrix R v w = d := by
  simpa [mulVec, dotProduct] using
    adjMatrix_mulVec_const_apply_of_regular (a := (1 : R)) hd (v := v)

/-- For a graph that is regular of degree `d`, the all-ones vector satisfies `A 𝟙 = d 𝟙`; when there
is a vertex and `R` is nontrivial, it is an eigenvector of the adjacency matrix for the eigenvalue
`d`. -/
theorem IsRegularOfDegree.adjMatrix_mulVec_one [Fintype V] [NonAssocSemiring R] {d : ℕ}
    (hd : G.IsRegularOfDegree d) : G.adjMatrix R *ᵥ 1 = (d : R) • 1 := by
  ext v
  simpa using adjMatrix_mulVec_const_apply_of_regular (a := (1 : R)) hd (v := v)

open Polynomial in
/-- On a regular graph of degree `d`, every row of `p(A)` sums to `p(d)`. -/
theorem IsRegularOfDegree.aeval_adjMatrix_mulVec_one [Fintype V] [DecidableEq V]
    [CommSemiring R] {d : ℕ} (hd : G.IsRegularOfDegree d) (p : R[X]) :
    aeval (G.adjMatrix R) p *ᵥ 1 = p.eval (d : R) • 1 := by
  refine p.induction_on ?_ ?_ ?_
  · intro a
    simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  · intro p q hp hq
    simp [add_mulVec, hp, hq, add_smul]
  · intro n a ih
    rw [pow_succ', mul_left_comm, map_mul, ← mulVec_mulVec, ih]
    simp [mulVec_smul, hd.adjMatrix_mulVec_one, smul_smul, mul_comm (d : R)]

/-- For a graph that is regular of degree `d`, `(A - d I) J = 0`, where `J` is the all-ones
matrix. -/
theorem IsRegularOfDegree.adjMatrix_sub_smul_one_mul_of_one [Fintype V] [DecidableEq V] [Ring R]
    {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (G.adjMatrix R - (d : R) • 1) * Matrix.of (fun _ _ ↦ (1 : R)) = 0 := by
  simp [sub_mul, hd.adjMatrix_mul_of_one]

/-- The product of two all-ones matrices is the all-ones matrix scaled by the inner dimension:
`J J = n J`. -/
theorem _root_.Matrix.of_one_mul_of_one {l m n : Type*} [Fintype m] [NonAssocSemiring R] :
    Matrix.of (fun (_ : l) (_ : m) ↦ (1 : R)) * Matrix.of (fun (_ : m) (_ : n) ↦ (1 : R)) =
      (Fintype.card m : R) • Matrix.of (fun _ _ ↦ (1 : R)) := by
  ext
  simp [Matrix.mul_apply]

/-- The all-ones matrix `J` of order `n`, scaled by `n⁻¹`, is idempotent. If `n = 0` in `R`, then
`n⁻¹ J = 0`. -/
theorem _root_.Matrix.isIdempotentElem_inv_card_smul_of_one {n : Type*} [Fintype n]
    [DivisionSemiring R] :
    IsIdempotentElem
      ((Fintype.card n : R)⁻¹ • (Matrix.of fun _ _ ↦ (1 : R) : Matrix n n R)) := by
  by_cases h : (Fintype.card n : R) = 0
  · simp [h, IsIdempotentElem.zero]
  · ext
    simp [Matrix.mul_apply, mul_inv_cancel_left₀ h]

/-- Over a nontrivial semiring, the adjacency matrix of a graph that is neither complete nor
edgeless is not a linear combination `c I + d J` of the identity and the all-ones matrix: such a
combination has the same entry `d` at an adjacent pair and at a pair of distinct nonadjacent
vertices. -/
theorem adjMatrix_ne_smul_one_add_smul_of_one [DecidableEq V] [NonAssocSemiring R] [Nontrivial R]
    (htop : G ≠ ⊤) (hbot : G ≠ ⊥) (c d : R) :
    G.adjMatrix R ≠ c • 1 + d • Matrix.of (fun _ _ ↦ (1 : R)) := by
  intro hA
  obtain ⟨v, w, hvw⟩ := ne_bot_iff_exists_adj.1 hbot
  obtain ⟨x, y, hxy, hnxy⟩ := ne_top_iff_exists_not_adj.1 htop
  have h1 : 1 = d := by simpa [hvw, hvw.ne] using congr_fun₂ hA v w
  have h0 : 0 = d := by simpa [hnxy, hxy] using congr_fun₂ hA x y
  exact zero_ne_one (h0.trans h1.symm)

/-! ### Small minors -/

/-- A principal submatrix of the adjacency matrix, on the rows and columns of a set `s` of
vertices, is the adjacency matrix of the graph induced on `s`. -/
@[simp]
theorem submatrix_adjMatrix_induce [Zero R] [One R] (s : Set V) [DecidableRel (G.induce s).Adj] :
    (G.adjMatrix R).submatrix ((↑) : s → V) (↑) = (G.induce s).adjMatrix R :=
  (Embedding.induce s).submatrix_adjMatrix R

section Minors

open Finset

variable (G) [CommRing R]

/-- The minor of the adjacency matrix along a family of two vertices is `-1` if they are adjacent
and `0` otherwise. -/
theorem det_submatrix_adjMatrix_fin_two (f : Fin 2 → V) :
    ((G.adjMatrix R).submatrix f f).det = if G.Adj (f 0) (f 1) then -1 else 0 := by
  rw [det_fin_two]
  simp only [submatrix_apply, adjMatrix_apply, G.irrefl, ite_false, G.adj_comm (f 1) (f 0)]
  split_ifs <;> simp

/-- The minor of the adjacency matrix along a family of three vertices is `2` if they are
pairwise adjacent and `0` otherwise. -/
theorem det_submatrix_adjMatrix_fin_three (f : Fin 3 → V) :
    ((G.adjMatrix R).submatrix f f).det =
      if G.Adj (f 0) (f 1) ∧ G.Adj (f 0) (f 2) ∧ G.Adj (f 1) (f 2) then 2 else 0 := by
  rw [det_fin_three]
  simp only [submatrix_apply, adjMatrix_apply, G.irrefl, ite_false, G.adj_comm (f 1) (f 0),
    G.adj_comm (f 2) (f 0), G.adj_comm (f 2) (f 1)]
  split_ifs <;> simp_all
  ring

section Principal

variable [DecidableEq V]

/-- Enumerating a set `s` of `k` vertices by `Fin k` turns the principal minor on `s` into a minor
along a family of `k` vertices, and the statement that `s` is a clique into the pairwise adjacency
of that family. -/
private theorem exists_det_submatrix_coe_eq {k : ℕ} {s : Finset V} (hs : #s = k) :
    ∃ f : Fin k → V,
      ((G.adjMatrix R).submatrix ((↑) : s → V) (↑)).det = ((G.adjMatrix R).submatrix f f).det ∧
        (G.IsClique (s : Set V) ↔ Pairwise fun i j ↦ G.Adj (f i) (f j)) := by
  let e : Fin k ≃ s := (Fintype.equivFinOfCardEq (by simpa using hs)).symm
  refine ⟨Subtype.val ∘ e, (det_submatrix_equiv_self e _).symm, ?_⟩
  rw [← G.isClique_range_iff_pairwise (Subtype.val_injective.comp e.injective), Set.range_comp,
    e.range_eq_univ, Set.image_univ, Subtype.range_coe]

/-- The principal minors of order `1` of the adjacency matrix vanish. -/
theorem det_submatrix_adjMatrix_of_card_eq_one {s : Finset V} (hs : #s = 1) :
    ((G.adjMatrix R).submatrix ((↑) : s → V) (↑)).det = 0 := by
  obtain ⟨f, hdet, -⟩ := G.exists_det_submatrix_coe_eq (R := R) hs
  simp [hdet]

/-- A principal minor of order `2` of the adjacency matrix is `-1` on an edge and `0` otherwise. -/
theorem det_submatrix_adjMatrix_of_card_eq_two {s : Finset V} (hs : #s = 2) :
    ((G.adjMatrix R).submatrix ((↑) : s → V) (↑)).det =
      if G.IsClique (s : Set V) then -1 else 0 := by
  obtain ⟨f, hdet, hcl⟩ := G.exists_det_submatrix_coe_eq (R := R) hs
  rw [hdet, det_submatrix_adjMatrix_fin_two]
  refine if_congr ?_ rfl rfl
  rw [hcl]
  simp [pairwise_fin_succ_iff, Fin.forall_fin_succ, G.adj_comm (f 1) (f 0)]

/-- A principal minor of order `3` of the adjacency matrix is `2` on a triangle and `0`
otherwise. -/
theorem det_submatrix_adjMatrix_of_card_eq_three {s : Finset V} (hs : #s = 3) :
    ((G.adjMatrix R).submatrix ((↑) : s → V) (↑)).det =
      if G.IsClique (s : Set V) then 2 else 0 := by
  obtain ⟨f, hdet, hcl⟩ := G.exists_det_submatrix_coe_eq (R := R) hs
  rw [hdet, det_submatrix_adjMatrix_fin_three]
  refine if_congr ?_ rfl rfl
  rw [hcl]
  simp [pairwise_fin_succ_iff, Fin.forall_fin_succ, G.adj_comm (f 1) (f 0),
    G.adj_comm (f 2) (f 0), G.adj_comm (f 2) (f 1)]
  tauto

open Equiv.Perm in
/-- A principal minor of the adjacency matrix is the signed number of the permutations that move
exactly the given vertices, each to a neighbour. -/
theorem det_submatrix_adjMatrix [Fintype V] (s : Finset V) :
    ((G.adjMatrix R).submatrix ((↑) : s → V) (↑)).det =
      ∑ σ : Equiv.Perm V with (∀ x, σ x ≠ x → G.Adj x (σ x)) ∧ σ.supportFinset = s,
        ((sign σ : ℤ) : R) := by
  simp only [det_apply', submatrix_apply, adjMatrix_apply, Fintype.prod_boole, mul_ite, mul_one,
    mul_zero, ← sum_filter]
  -- Extend a permutation of `s` to the vertices outside `s` by the identity.
  refine sum_bij (fun τ _ ↦ ofSubtype τ) (fun τ hτ ↦ ?_)
    (fun _ _ _ _ h ↦ ofSubtype_injective h) (fun σ hσ ↦ ?_) fun τ _ ↦ by rw [sign_ofSubtype]
  · have hτ (x : s) : G.Adj (τ x) x := (mem_filter.mp hτ).2 x
    have hne (x : V) (hx : x ∈ s) : G.Adj x (ofSubtype τ x) := by
      rw [ofSubtype_apply_of_mem τ hx]
      exact (hτ ⟨x, hx⟩).symm
    have hmem (x : V) (hx : x ∈ (ofSubtype τ).supportFinset) : x ∈ s :=
      ((mem_supportFinset_ofSubtype x τ).mp hx).1
    exact mem_filter.mpr ⟨mem_univ _, fun x hx ↦ hne x (hmem x (mem_supportFinset_iff.mpr hx)),
      Subset.antisymm hmem fun x hx ↦ mem_supportFinset_iff.mpr (hne x hx).ne'⟩
  · obtain ⟨-, hσG, rfl⟩ := mem_filter.mp hσ
    refine ⟨σ.subtypePermOfSupportFinset, mem_filter.mpr ⟨mem_univ _, fun x ↦ ?_⟩,
      ofSubtype_subtypePerm _ fun _ ↦ mem_supportFinset_iff.mpr⟩
    exact (hσG x (mem_supportFinset_iff.mp x.property)).symm

end Principal

end Minors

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

section Copy

variable {W : Type*} {H : SimpleGraph W} [Fintype V] [Fintype W] [DecidableRel H.Adj]

/-- Over a semiring with an order in which addition is monotone, along a copy, each row of `A_H` at
a nonnegative vector is at most the corresponding row of `A_G` at its extension by zero. -/
theorem Copy.adjMatrix_mulVec_le_extend [NonAssocSemiring R] [Preorder R] [AddLeftMono R]
    (f : Copy H G) {x : W → R} (hx : 0 ≤ x) (a : W) :
    (H.adjMatrix R *ᵥ x) a ≤ (G.adjMatrix R *ᵥ Function.extend f x 0) (f a) := by
  rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply]
  calc ∑ b ∈ H.neighborFinset a, x b
      = ∑ b ∈ H.neighborFinset a, Function.extend f x 0 (f b) :=
        Finset.sum_congr rfl fun b _ => (f.injective.extend_apply _ _ b).symm
    _ ≤ _ := f.sum_neighborFinset_comp_le fun w _ _ => Function.extend_nonneg hx le_rfl w

/-- Over a semiring with an order for which addition is monotone and cancellative, along a copy `f`,
if `f a` and `f b` are adjacent in `G` but `a` and `b` are not adjacent in `H`, and the vector is
nonnegative and positive at `b`, the row of `A_H` at `a` is strictly smaller than the row of `A_G`
at `f a` evaluated at the extension by zero. -/
theorem Copy.adjMatrix_mulVec_lt_extend [NonAssocSemiring R] [PartialOrder R]
    [IsOrderedCancelAddMonoid R]
    (f : Copy H G) {x : W → R} (hx : 0 ≤ x) {a b : W}
    (hG : G.Adj (f a) (f b)) (hH : ¬H.Adj a b) (hb : 0 < x b) :
    (H.adjMatrix R *ᵥ x) a < (G.adjMatrix R *ᵥ Function.extend f x 0) (f a) := by
  have hf : Function.Injective (f : W → V) := f.injective
  have hnot : f b ∉ (H.neighborFinset a).map f.toEmbedding :=
    fun hm => hH (f.mem_map_neighborFinset_iff.1 hm)
  rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply]
  calc ∑ c ∈ H.neighborFinset a, x c
      = ∑ c ∈ H.neighborFinset a, Function.extend f x 0 (f c) :=
        Finset.sum_congr rfl fun c _ => (hf.extend_apply _ _ c).symm
    _ < _ := f.sum_neighborFinset_comp_lt ((mem_neighborFinset _ _ _).2 hG) hnot
        (by rwa [hf.extend_apply]) fun w _ _ => Function.extend_nonneg hx le_rfl w

end Copy

end SimpleGraph
