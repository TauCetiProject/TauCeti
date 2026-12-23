/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Matrix.Mul
public import TauCeti.Combinatorics.SimpleGraph.IntersectionGraph

/-!
# Column compression of sparse matrices by colouring

Two columns of a matrix `A` can be added without loss of information if no row has a nonzero entry
in both. The column intersection graph `A.columnGraph`, the intersection graph of the column
supports, joins the pairs of distinct columns for which this fails. A colouring `c` of it groups
the columns of `A` so that the columns of one colour can be added: if `S` is the seed matrix with
`S j k = 1` for `c j = k` and `0` otherwise, then the compressed matrix `A * S`, which has one
column per colour, contains every nonzero entry of `A`. For a Jacobian matrix `A`, the product
`A * S` is computed by one tangent per colour.

The nonzero columns of one row are pairwise adjacent, so a colouring needs at least as many colours
as any row has nonzero entries. This bound need not be attained.

## Main definitions

* `Matrix.columnGraph A`: the column intersection graph of `A`.
* `Matrix.colourSeed R c`: the seed matrix of an assignment `c` of colours to columns.

## Main results

* `Matrix.columnGraph_mono`: a matrix whose support contains that of `A` has a larger column
  intersection graph, so a colouring of the column graph of a sparsity pattern colours the column
  graph of every matrix with that pattern.
* `Matrix.mul_colourSeed_apply_eq_sum`: the entry `(i, k)` of `A * S` is the sum of the entries of
  row `i` in the columns of colour `k`.
* `Matrix.mul_colourSeed_apply`: for a colouring `c` of the column intersection graph,
  `(A * S) i (c j) = A i j` whenever `A i j ≠ 0`.
* `Matrix.card_nonzero_row_le_chromaticNumber`: the number of nonzero entries of a row is at most
  the chromatic number of the column intersection graph.

## References

* A. Griewank, A. Walther, *Evaluating Derivatives*, 2nd ed., SIAM, 2008, §8.1, (8.6)–(8.8),
  pp. 164–165.
-/

public section

open Finset

namespace Matrix

variable {m n p R : Type*}

/-! ### The column intersection graph -/

section ColumnGraph

variable [Zero R] (A : Matrix m n R)

/-- The **column intersection graph** of a matrix: distinct columns are adjacent when they have a
nonzero entry in a common row. It is the intersection graph of the column supports. -/
def columnGraph : SimpleGraph n :=
  SimpleGraph.intersectionGraph fun j ↦ {i | A i j ≠ 0}

variable {A}

/-- Two columns are adjacent in the column intersection graph exactly when they are distinct and
some row has a nonzero entry in both. -/
@[simp]
theorem columnGraph_adj {j j' : n} :
    A.columnGraph.Adj j j' ↔ j ≠ j' ∧ ∃ i, A i j ≠ 0 ∧ A i j' ≠ 0 := by
  simp [columnGraph, Set.Nonempty]

/-- **Monotonicity in the support.** If every nonzero entry of `A` is a nonzero entry of `B`, then
the column intersection graph of `A` is a subgraph of that of `B`. -/
theorem columnGraph_mono {S : Type*} [Zero S] {B : Matrix m n S}
    (h : ∀ i j, A i j ≠ 0 → B i j ≠ 0) : A.columnGraph ≤ B.columnGraph := fun _ _ hA ↦
  have ⟨hne, i, hi, hi'⟩ := columnGraph_adj.1 hA
  columnGraph_adj.2 ⟨hne, i, h i _ hi, h i _ hi'⟩

variable (A)

/-- The columns in which a fixed row is nonzero form a clique of the column intersection graph. -/
theorem isClique_columnGraph_row (i : m) : A.columnGraph.IsClique {j | A i j ≠ 0} :=
  fun _ hj _ hj' hne ↦ columnGraph_adj.2 ⟨hne, i, hj, hj'⟩

/-- **The row bound.** The number of nonzero entries in any row is at most the chromatic number of
the column intersection graph, so every colouring of that graph uses at least that many colours. -/
theorem card_nonzero_row_le_chromaticNumber [Fintype n] (i : m)
    [DecidablePred fun j ↦ A i j ≠ 0] :
    ((univ.filter fun j ↦ A i j ≠ 0).card : ℕ∞) ≤ A.columnGraph.chromaticNumber :=
  SimpleGraph.IsClique.card_le_chromaticNumber (by
    simpa only [coe_filter, mem_univ, true_and] using A.isClique_columnGraph_row i)

end ColumnGraph

/-! ### The seed matrix and recovery -/

section Seed

variable [DecidableEq p]

/-- The **seed matrix** of an assignment `c` of colours to columns: `S j k` is `1` if column `j` has
colour `k`, and `0` otherwise. -/
def colourSeed (R : Type*) [Zero R] [One R] (c : n → p) : Matrix n p R :=
  Matrix.of fun j k ↦ if c j = k then 1 else 0

/-- The entries of the seed matrix. -/
@[simp]
theorem colourSeed_apply [Zero R] [One R] (c : n → p) (j : n) (k : p) :
    colourSeed R c j k = if c j = k then 1 else 0 := by
  rw [colourSeed, of_apply]

variable [NonAssocSemiring R] [Fintype n]

/-- An entry of the compressed matrix is the sum of the entries of the row in the columns of the
given colour. -/
theorem mul_colourSeed_apply_eq_sum (A : Matrix m n R) (c : n → p) (i : m) (k : p) :
    (A * colourSeed R c) i k = ∑ j with c j = k, A i j := by
  simp only [Matrix.mul_apply, colourSeed_apply, mul_ite, mul_one, mul_zero, sum_filter]

/-- **Column compression.** For a colouring `c` of the column intersection graph of `A`, every
nonzero entry of `A` occurs in the compressed matrix: `(A * S) i (c j) = A i j` if `A i j ≠ 0`
(Curtis, Powell and Reid; Griewank–Walther, (8.6)–(8.8)). -/
theorem mul_colourSeed_apply (A : Matrix m n R) (c : A.columnGraph.Coloring p) {i : m} {j : n}
    (hij : A i j ≠ 0) : (A * colourSeed R c) i (c j) = A i j := by
  rw [mul_colourSeed_apply_eq_sum]
  refine sum_eq_single_of_mem j (mem_filter.2 ⟨mem_univ j, rfl⟩) fun j' hj' hne ↦ ?_
  by_contra h
  exact c.valid (columnGraph_adj.2 ⟨hne, i, h, hij⟩) (mem_filter.1 hj').2

end Seed

end Matrix
