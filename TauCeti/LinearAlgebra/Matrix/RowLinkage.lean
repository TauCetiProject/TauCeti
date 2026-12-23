/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Linkage of the rows of a matrix

Two rows of a rectangular matrix `D` are *linked* when some column is nonzero in both. This is the
adjacency of the graph `Matrix.rowLinkageGraph D` on the row indices. The columns that are nonzero
in some row of a set `A` form the set `Matrix.colSupport D A`.

If no edge of the graph leaves `A`, that is, if `A` is a union of connected components
(`SimpleGraph.exists_biUnion_supp_eq_iff`), then a column in `colSupport D A` vanishes outside the
rows in `A`. So `D` is block diagonal for `A` and its complement, and a bilinear sum over the rows
in `A` is a sum over the columns in `colSupport D A`
(`Matrix.sum_sum_smul_mul_eq_sum_mul_sum_smul`).

For the graph of the off-diagonal entries of a square matrix see `Matrix.matrixGraph`.

## Main definitions

* `Matrix.rowLinkageGraph D`: distinct rows are adjacent when they share a nonzero column.
* `Matrix.colSupport D A`: the columns with a nonzero entry in a row of `A`.

## Main results

* `Matrix.mem_of_mem_colSupport`: for `A` closed under linkage, the columns in `colSupport D A`
  vanish outside `A`.
* `Matrix.sum_sum_smul_mul_eq_sum_mul_sum_smul`: exchange of a sum over rows with a sum over
  columns, for a set of rows closed under linkage.
-/

public section

namespace Matrix

variable {κ ι S : Type*}

section Zero

variable [Zero S]

/-- The **linkage graph of the rows** of a matrix: distinct rows `c` and `d` are adjacent when
some column `i` has `D c i ≠ 0` and `D d i ≠ 0`. -/
def rowLinkageGraph (D : Matrix κ ι S) : SimpleGraph κ :=
  SimpleGraph.fromRel fun c d ↦ ∃ i, D c i ≠ 0 ∧ D d i ≠ 0

/-- The linkage graph is the graph of the relation of sharing a nonzero column. -/
theorem rowLinkageGraph_def (D : Matrix κ ι S) :
    D.rowLinkageGraph = SimpleGraph.fromRel fun c d ↦ ∃ i, D c i ≠ 0 ∧ D d i ≠ 0 :=
  (rfl)

/-- Distinct rows are adjacent in the linkage graph exactly when they share a nonzero column. -/
@[simp]
theorem rowLinkageGraph_adj {D : Matrix κ ι S} {c d : κ} :
    D.rowLinkageGraph.Adj c d ↔ c ≠ d ∧ ∃ i, D c i ≠ 0 ∧ D d i ≠ 0 := by
  simp only [rowLinkageGraph, SimpleGraph.fromRel_adj, and_comm, or_self]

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

/-- **Columns of a linkage-closed set vanish outside it.** If no edge of the linkage graph leaves
`A`, a row with a nonzero entry in a column supported on `A` lies in `A`. -/
theorem mem_of_mem_colSupport {D : Matrix κ ι S} {A : Set κ}
    (hA : ∀ ⦃c d : κ⦄, D.rowLinkageGraph.Adj c d → c ∈ A → d ∈ A) {i : ι}
    (hi : i ∈ D.colSupport A) {d : κ} (hd : D d i ≠ 0) : d ∈ A := by
  obtain ⟨c, hc, hci⟩ := hi
  by_cases hcd : c = d
  · exact hcd ▸ hc
  · exact hA (rowLinkageGraph_adj.2 ⟨hcd, i, hci, hd⟩) hc

/-- For a set of rows closed under linkage, the columns supported on it are disjoint from those
supported on its complement. -/
theorem disjoint_colSupport_compl {D : Matrix κ ι S} {A : Set κ}
    (hA : ∀ ⦃c d : κ⦄, D.rowLinkageGraph.Adj c d → c ∈ A → d ∈ A) :
    Disjoint (D.colSupport A) (D.colSupport Aᶜ) :=
  Set.disjoint_left.2 fun _ hi ⟨_, hd, hdi⟩ ↦ hd (mem_of_mem_colSupport hA hi hdi)

end Zero

/-- **Exchange of sums over a linkage-closed set of rows.** Let `A` be a set of rows of `D` that no
edge of the linkage graph leaves. Then
`∑_{c ∈ A} (∑ᵢ D c i • a i) * b c = ∑_{i ∈ I} a i * ∑_c D c i • b c`, where `I = D.colSupport A` and
the inner sum on the right is over all rows. -/
theorem sum_sum_smul_mul_eq_sum_mul_sum_smul {R : Type*} [Fintype κ] [Fintype ι]
    [NonUnitalNonAssocSemiring R] [Zero S] [SMulWithZero S R] [IsScalarTower S R R]
    [SMulCommClass S R R] (D : Matrix κ ι S) {A : Set κ} [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ D.colSupport A)]
    (hA : ∀ ⦃c d : κ⦄, D.rowLinkageGraph.Adj c d → c ∈ A → d ∈ A) (a : ι → R) (b : κ → R) :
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
