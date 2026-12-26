/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Defs
public import Mathlib.LinearAlgebra.Matrix.Defs
public import TauCeti.Combinatorics.SimpleGraph.IntersectionGraph

/-!
# The column intersection graph of a matrix

The column intersection graph `Matrix.columnGraph A` of a rectangular matrix `A` joins distinct
columns that have a nonzero entry in a common row. For the rows of a matrix `D` take
`Dᵀ.columnGraph`: distinct rows are adjacent when some column is nonzero in both. The columns that
are nonzero in some row of a set `A` form the set `Matrix.colSupport D A`.

If no edge of `Dᵀ.columnGraph` leaves `A`, that is, if `A` is a union of connected components
(`SimpleGraph.exists_biUnion_supp_eq_iff`), then a column in `colSupport D A` vanishes outside the
rows in `A`. So `D` is block diagonal for `A` and its complement, and a bilinear sum over the rows
in `A` is a sum over the columns in `colSupport D A`
(`Matrix.sum_sum_smul_mul_eq_sum_mul_sum_smul`).

For the graph of the off-diagonal entries of a square matrix see `Matrix.matrixGraph`. Colourings of
the column intersection graph are used in `TauCeti/LinearAlgebra/Matrix/ColumnCompression.lean`.

## Main definitions

* `Matrix.columnGraph A`: the column intersection graph of `A`.
* `Matrix.colSupport D A`: the columns with a nonzero entry in a row of `A`.

## Main results

* `Matrix.columnGraph_mono`: a matrix whose support contains that of `A` has a larger column
  intersection graph, so a colouring of the column graph of a sparsity pattern colours the column
  graph of every matrix with that pattern.
* `Matrix.mem_of_mem_colSupport`: if no edge of `Dᵀ.columnGraph` leaves `A`, the columns in
  `colSupport D A` vanish outside `A`.
* `Matrix.sum_sum_smul_mul_eq_sum_mul_sum_smul`: exchange of a sum over rows with a sum over
  columns, for a set of rows that no edge of `Dᵀ.columnGraph` leaves.
-/

public section

namespace Matrix

/-! ### The graph -/

section ColumnGraph

variable {m n R : Type*} [Zero R] (A : Matrix m n R)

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

end ColumnGraph

/-! ### Sets of rows closed under adjacency -/

variable {κ ι S : Type*}

section Zero

variable [Zero S]

/-- The **columns supported on a set of rows**: those with a nonzero entry in some row of `A`. -/
def colSupport (D : Matrix κ ι S) (A : Set κ) : Set ι :=
  {i | ∃ c ∈ A, D c i ≠ 0}

/-- A column is in `D.colSupport A` exactly when it has a nonzero entry in some row of `A`. -/
@[simp]
theorem mem_colSupport {D : Matrix κ ι S} {A : Set κ} {i : ι} :
    i ∈ D.colSupport A ↔ ∃ c ∈ A, D c i ≠ 0 :=
  Iff.rfl

/-- No column is supported on the empty set of rows. -/
@[simp]
theorem colSupport_empty (D : Matrix κ ι S) : D.colSupport ∅ = ∅ := by
  ext
  simp

/-- The columns supported on a union are those supported on one of the two sets. -/
theorem colSupport_union (D : Matrix κ ι S) (A B : Set κ) :
    D.colSupport (A ∪ B) = D.colSupport A ∪ D.colSupport B := by
  ext
  simp [or_and_right, exists_or]

/-- More rows support more columns. -/
@[gcongr]
theorem colSupport_mono {D : Matrix κ ι S} {A B : Set κ} (h : A ⊆ B) :
    D.colSupport A ⊆ D.colSupport B :=
  fun _ ⟨c, hc, hi⟩ ↦ ⟨c, h hc, hi⟩

/-- **Columns supported on a closed set of rows vanish outside it.** If no edge of
`Dᵀ.columnGraph` leaves `A`, a row with a nonzero entry in a column supported on `A` lies in `A`. -/
theorem mem_of_mem_colSupport {D : Matrix κ ι S} {A : Set κ}
    (hA : ∀ ⦃c d : κ⦄, Dᵀ.columnGraph.Adj c d → c ∈ A → d ∈ A) {i : ι}
    (hi : i ∈ D.colSupport A) {d : κ} (hd : D d i ≠ 0) : d ∈ A := by
  obtain ⟨c, hc, hci⟩ := hi
  by_cases hcd : c = d
  · exact hcd ▸ hc
  · exact hA (columnGraph_adj.2 ⟨hcd, i, hci, hd⟩) hc

/-- For a set of rows that no edge of `Dᵀ.columnGraph` leaves, the columns supported on it are
disjoint from those supported on its complement. -/
theorem disjoint_colSupport_compl {D : Matrix κ ι S} {A : Set κ}
    (hA : ∀ ⦃c d : κ⦄, Dᵀ.columnGraph.Adj c d → c ∈ A → d ∈ A) :
    Disjoint (D.colSupport A) (D.colSupport Aᶜ) :=
  Set.disjoint_left.2 fun _ hi ⟨_, hd, hdi⟩ ↦ hd (mem_of_mem_colSupport hA hi hdi)

end Zero

/-- **Exchange of sums over a closed set of rows.** Let `A` be a set of rows of `D` that no
edge of `Dᵀ.columnGraph` leaves. Then
`∑_{c ∈ A} (∑ᵢ D c i • a i) * b c = ∑_{i ∈ I} a i * ∑_c D c i • b c`, where `I = D.colSupport A` and
the inner sum on the right is over all rows. -/
theorem sum_sum_smul_mul_eq_sum_mul_sum_smul {R : Type*} [Fintype κ] [Fintype ι]
    [NonUnitalNonAssocSemiring R] [Zero S] [SMulWithZero S R] [IsScalarTower S R R]
    [SMulCommClass S R R] (D : Matrix κ ι S) {A : Set κ} [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ D.colSupport A)]
    (hA : ∀ ⦃c d : κ⦄, Dᵀ.columnGraph.Adj c d → c ∈ A → d ∈ A) (a : ι → R) (b : κ → R) :
    ∑ c with c ∈ A, (∑ i, D c i • a i) * b c =
      ∑ i with i ∈ D.colSupport A, a i * ∑ c, D c i • b c := by
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  calc
    _ = ∑ c with c ∈ A, ∑ i with i ∈ D.colSupport A, D c i • (a i * b c) :=
      Finset.sum_congr rfl fun c hc ↦ (Finset.sum_filter_of_ne fun i _ h ↦
        ⟨c, (Finset.mem_filter.1 hc).2, fun h0 ↦ h (by rw [h0, zero_smul])⟩).symm
    _ = ∑ i with i ∈ D.colSupport A, ∑ c with c ∈ A, D c i • (a i * b c) := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i hi ↦ Finset.sum_filter_of_ne fun c _ h ↦
      mem_of_mem_colSupport hA (Finset.mem_filter.1 hi).2 fun h0 ↦ h (by rw [h0, zero_smul])

end Matrix
