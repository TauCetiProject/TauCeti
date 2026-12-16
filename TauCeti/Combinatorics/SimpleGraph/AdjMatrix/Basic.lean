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

import TauCeti.Combinatorics.SimpleGraph.Degree
public import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# The adjacency, degree and Laplacian matrices

The adjacency matrix `G.adjMatrix R` and the degree matrix `G.degMatrix R` of a simple graph have
entries built from `0`, `1` and natural-number casts, so applying a coefficient map entrywise
gives the same matrix over the target ring; in particular an equality of characteristic
polynomials of adjacency matrices over `ℚ` holds over every commutative ring. The entries of the
square of the adjacency matrix count common neighbours, and the row sums of the adjacency matrix
of a `d`-regular graph are `d`.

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

The adjacency blocks `SimpleGraph.adjBlock` and the block decomposition
`SimpleGraph.exists_submatrix_smul_one_sub_adjMatrix` are from Vilin97's formalization of star
complements in [TauCetiProject/TauCeti#58416](https://github.com/TauCetiProject/TauCeti/pull/58416).

## Main results

* `SimpleGraph.adjMatrix_map`: the adjacency matrix is preserved by any map sending `0` to `0`
  and `1` to `1`.
* `SimpleGraph.degMatrix_map`: the degree matrix is preserved by any additive map sending `1`
  to `1`.
* `SimpleGraph.charpoly_adjMatrix_eq_of_rat`: two graphs whose rational adjacency matrices have
  the same characteristic polynomial have this property over every commutative ring.
* `SimpleGraph.adjMatrix_compl_eq_of_one_sub_one_sub_adjMatrix`: the adjacency matrix of the
  complement is `J - I - A`, where `J` is the all-ones matrix.
* `SimpleGraph.eq_of_reachable_of_adjMatrix`: for `C = φ A` with `φ ≠ 0`, the symmetry condition
  `C v w κ w = C w v κ v` forces `κ` to be constant on connected components.
* `SimpleGraph.sum_filter_adjMatrix_apply`: the sum of row `v` of `A` over the vertices
  satisfying `p` is the number of neighbours of `v` satisfying `p`.
* `SimpleGraph.one_dotProduct_mulVec_adjMatrix_eq_two_mul_card_edgeFinset`: the adjacency
  quadratic form at the all-ones vector counts each edge twice.
* `SimpleGraph.one_dotProduct_mulVec_adjMatrix`: the entries of `A x` sum to
  `∑ v, deg v * x v`.
* `SimpleGraph.adjMatrix_apply_nonneg`, `SimpleGraph.adjMatrix_apply_pos_iff`: the entries of
  the adjacency matrix are nonnegative, and positive exactly at the edges.
* `SimpleGraph.diagonal_mul_adjMatrix_eq_neg_adjMatrix_mul_diagonal`: a function `ε` with
  `ε v = -ε w` on every edge makes `diagonal ε` anticommute with the adjacency matrix.
* `SimpleGraph.adjMatrix_sq_apply`: the `(v, w)` entry of `A²` is the number of common neighbours
  of `v` and `w`.
* `SimpleGraph.IsRegularOfDegree.adjMatrix_mul_of_one`,
  `SimpleGraph.IsRegularOfDegree.of_one_mul_adjMatrix`: for a `d`-regular graph,
  `A J = J A = d J`, where `J` is the all-ones matrix; equivalently `(A - d I) J = 0`
  (`SimpleGraph.IsRegularOfDegree.adjMatrix_sub_smul_one_mul_of_one`), and every row of `A` sums
  to `d` (`SimpleGraph.IsRegularOfDegree.sum_adjMatrix_apply`).
* `Matrix.of_one_mul_of_one`: the product of two all-ones matrices is `n J`, where `n` is the
  inner dimension.
* `SimpleGraph.submatrix_adjMatrix_induce`: a principal submatrix of the adjacency matrix is the
  adjacency matrix of the induced graph.
* `SimpleGraph.adjBlock`, `SimpleGraph.transpose_adjBlock`, `SimpleGraph.adjBlock_self`: the
  block of the adjacency matrix with rows in `X` and columns in `Y`; transposing it swaps `X` and
  `Y`, and the principal block on `X` is the adjacency matrix of the graph induced on `X`.
* `SimpleGraph.exists_submatrix_smul_one_sub_adjMatrix`: reindexed along a set `X` of vertices
  and its complement, `θ • 1 - A` is the block matrix of the shifted principal blocks and the
  negated off-diagonal blocks.
* `SimpleGraph.det_submatrix_adjMatrix_fin_two`, `SimpleGraph.det_submatrix_adjMatrix_fin_three`:
  the minors of the adjacency matrix along a family of two or three vertices.
* `SimpleGraph.det_submatrix_adjMatrix_of_card_eq_one`,
  `SimpleGraph.det_submatrix_adjMatrix_of_card_eq_two`,
  `SimpleGraph.det_submatrix_adjMatrix_of_card_eq_three`: the principal minors of the adjacency
  matrix of orders `1`, `2` and `3`.
* `SimpleGraph.adjMatrix_sup_of_disjoint`, `SimpleGraph.degMatrix_sup_of_disjoint`,
  `SimpleGraph.lapMatrix_sup_of_disjoint`: the matrices of the union of two edge-disjoint graphs
  are the sums of their matrices.
* `SimpleGraph.lapMatrix_sdiff_of_le`: for `G ≤ H`, `L(H \ G) = L(H) - L(G)`.
* `SimpleGraph.Copy.adjMatrix_mulVec_le_extend`, `SimpleGraph.Copy.adjMatrix_mulVec_lt_extend`:
  along a copy `f` of `H` in `G`, the row of `A_H` at `a` evaluated at a nonnegative vector `x` is
  at most the row of `A_G` at `f a` evaluated at the extension of `x` by zero; it is strictly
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

variable (G) in
/-- If a function `ε` with values in a ring satisfies `ε v = -ε w` on every edge `v w`, then
`diagonal ε` anticommutes with the adjacency matrix. -/
theorem diagonal_mul_adjMatrix_eq_neg_adjMatrix_mul_diagonal [Fintype V] [DecidableEq V]
    [NonAssocRing R] {ε : V → R}
    (hε : ∀ ⦃v w⦄, G.Adj v w → ε v = -ε w) :
    diagonal ε * G.adjMatrix R = -(G.adjMatrix R * diagonal ε) := by
  ext u v
  rw [diagonal_mul, Matrix.neg_apply, mul_diagonal]
  by_cases hadj : G.Adj u v
  · simp [adjMatrix_apply, hadj, hε hadj]
  · simp [adjMatrix_apply, hadj]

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

/-- For a graph that is regular of degree `d`, the product of the all-ones matrix `J` with the
adjacency matrix is `d • J`. -/
theorem IsRegularOfDegree.of_one_mul_adjMatrix [Fintype V] [NonAssocSemiring R] {d : ℕ}
    (hd : G.IsRegularOfDegree d) :
    Matrix.of (fun _ _ ↦ (1 : R)) * G.adjMatrix R = (d : R) • Matrix.of (fun _ _ ↦ (1 : R)) := by
  ext v w
  simp [mul_adjMatrix_apply, hd w]

/-- For a graph that is regular of degree `d`, every row of the adjacency matrix sums to `d`. -/
theorem IsRegularOfDegree.sum_adjMatrix_apply [Fintype V] [NonAssocSemiring R] {d : ℕ}
    (hd : G.IsRegularOfDegree d) (v : V) : ∑ w, G.adjMatrix R v w = d := by
  simpa [mulVec, dotProduct] using
    adjMatrix_mulVec_const_apply_of_regular (a := (1 : R)) hd (v := v)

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

/-! ### Small minors -/

/-- A principal submatrix of the adjacency matrix, on the rows and columns of a set `s` of
vertices, is the adjacency matrix of the graph induced on `s`. -/
@[simp]
theorem submatrix_adjMatrix_induce [Zero R] [One R] (s : Set V) [DecidableRel (G.induce s).Adj] :
    (G.adjMatrix R).submatrix ((↑) : s → V) (↑) = (G.induce s).adjMatrix R :=
  (Embedding.induce s).submatrix_adjMatrix R

/-! ### Adjacency blocks -/

section AdjBlock

variable (R) (G) [Zero R] [One R]

/-- The block of the adjacency matrix with rows in `X` and columns in `Y`. -/
def adjBlock (X Y : Finset V) : Matrix X Y R :=
  (G.adjMatrix R).submatrix Subtype.val Subtype.val

/-- An adjacency block is the submatrix of the adjacency matrix on its row and column sets. -/
theorem adjBlock_def (X Y : Finset V) :
    G.adjBlock R X Y = (G.adjMatrix R).submatrix Subtype.val Subtype.val := (rfl)

/-- The entry of an adjacency block is the corresponding entry of the adjacency matrix. -/
@[simp] theorem adjBlock_apply {X Y : Finset V} (x : X) (y : Y) :
    G.adjBlock R X Y x y = G.adjMatrix R x y := by
  rw [adjBlock_def, Matrix.submatrix_apply]

/-- Transposing an adjacency block exchanges its row and column vertex sets. -/
@[simp] theorem transpose_adjBlock (X Y : Finset V) :
    (G.adjBlock R X Y)ᵀ = G.adjBlock R Y X := by
  ext x y
  simpa using (G.isSymm_adjMatrix (α := R)).apply x.val y.val

/-- A principal adjacency block is the adjacency matrix of the induced graph. -/
theorem adjBlock_self (X : Finset V) :
    G.adjBlock R X X = (G.induce (X : Set V)).adjMatrix R :=
  G.submatrix_adjMatrix_induce _

end AdjBlock

variable (G) in
/-- Reindexed along a set `X` of vertices and its complement, the shifted adjacency matrix
`θ • 1 - A` is the block matrix whose diagonal blocks are the shifted principal adjacency blocks
and whose off-diagonal blocks are the negated adjacency blocks across the cut. The reindexing
equivalence restricts to the inclusions of `X` and of `Xᶜ`. -/
theorem exists_submatrix_smul_one_sub_adjMatrix [Fintype V] [DecidableEq V] [NonAssocRing R]
    (θ : R) (X : Finset V) :
    ∃ e : X ⊕ ↥Xᶜ ≃ V, (∀ x : X, e (.inl x) = x) ∧ (∀ x : ↥Xᶜ, e (.inr x) = x) ∧
      (θ • (1 : Matrix V V R) - G.adjMatrix R).submatrix e e =
        fromBlocks (θ • 1 - G.adjBlock R X X) (-G.adjBlock R X Xᶜ)
          (-G.adjBlock R Xᶜ X) (θ • 1 - G.adjBlock R Xᶜ Xᶜ) := by
  let e : X ⊕ ↥Xᶜ ≃ V :=
    ((Equiv.refl X).sumCongr (Equiv.subtypeEquivRight fun _ ↦ Finset.mem_compl)).trans
      (Equiv.sumCompl (· ∈ X))
  have hinl (x : X) : e (.inl x) = x := by simp [e]
  have hinr (x : ↥Xᶜ) : e (.inr x) = x := by simp [e]
  refine ⟨e, hinl, hinr, ?_⟩
  have hne (x : X) (y : ↥Xᶜ) : (x : V) ≠ y :=
    fun h ↦ (Finset.mem_compl.mp y.property) (h ▸ x.property)
  have hne' (x : ↥Xᶜ) (y : X) : (x : V) ≠ y := (hne y x).symm
  ext (x | x) (y | y) <;>
    simp only [submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      hinl, hinr, Matrix.one_apply, Subtype.ext_iff, hne, hne', adjBlock_apply, ite_false,
      smul_zero, zero_sub, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂]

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

/-- Along a copy, each row of `A_H` at a nonnegative vector is at most the corresponding row of
`A_G` at its extension by zero. -/
theorem Copy.adjMatrix_mulVec_le_extend [NonAssocSemiring R] [Preorder R] [AddLeftMono R]
    (f : Copy H G) {x : W → R} (hx : 0 ≤ x) (a : W) :
    (H.adjMatrix R *ᵥ x) a ≤ (G.adjMatrix R *ᵥ Function.extend f x 0) (f a) := by
  rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply]
  calc ∑ b ∈ H.neighborFinset a, x b
      = ∑ b ∈ H.neighborFinset a, Function.extend f x 0 (f b) :=
        Finset.sum_congr rfl fun b _ => (f.injective.extend_apply _ _ b).symm
    _ ≤ _ := f.sum_neighborFinset_comp_le fun w _ _ => Function.extend_nonneg hx le_rfl w

/-- Along a copy `f`, if `f a` and `f b` are adjacent in `G` but `a` and `b` are not adjacent in
`H`, and the vector is nonnegative and positive at `b`, the row of `A_H` at `a` is strictly smaller
than the row of `A_G` at `f a` evaluated at the extension by zero. -/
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
