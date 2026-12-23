/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.MarginMatrix
public import TauCeti.Combinatorics.Young.Partitions

/-!
# Matrices of natural numbers with partition margins

For partitions `μ` and `ν` of `n`, the number `N_{μν}` of matrices of natural numbers with one row
for each part of `μ` and one column for each part of `ν`, whose row sums are the parts of `μ` and
whose column sums are the parts of `ν`, both read in decreasing order, is
`Nat.Partition.natMatrixCount μ ν`. It is the transition matrix from the products `h_μ` of complete
homogeneous symmetric functions to the monomial symmetric functions, `h_μ = ∑_ν N_{μν} m_ν`
(`TauCeti.hsymmPart_eq_sum_natMatrixCount_smul_msymm`), the row of a matrix recording the
monomial taken from each factor `h_{μᵢ}`.

Transposing a matrix exchanges its margins, so `N_{μν} = N_{νμ}`, and `N_{μν}` is never zero: a
matrix of natural numbers with prescribed row and column sums exists as soon as the two totals
agree (`TauCeti.marginMatrices_nonempty_iff`).

## Main definitions

* `Nat.Partition.natMatrixCount μ ν`: the number `N_{μν}` of matrices of natural numbers with row
  sums the parts of `μ` and column sums the parts of `ν`.

## Main results

* `Nat.Partition.natMatrixCount_eq_card`: the count is the cardinality of the finite set
  `TauCeti.marginMatrices` of matrices with these row and column sums.
* `Nat.Partition.natMatrixCount_comm`: `N_{μν} = N_{νμ}`.
* `Nat.Partition.natMatrixCount_pos`: `0 < N_{μν}`.

## References

* [I. G. Macdonald, *Symmetric Functions and Hall Polynomials*][macdonald1995], Chapter I,
  Section 6: the transition matrix from the `h_μ` to the `m_ν` counts matrices of natural
  numbers with prescribed margins, and is symmetric.
* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Proposition 7.5.1.
-/

public section

open Finset TauCeti

namespace Nat.Partition

open YoungDiagram (ofPartition)

variable {n : ℕ}

/-- The number `N_{μν}` of **matrices of natural numbers with margins `μ` and `ν`**: matrices with
one row for each part of `μ` and one column for each part of `ν`, whose row sums are the parts of
`μ` and whose column sums are the parts of `ν`, both in decreasing order. It is the coefficient of
the monomial symmetric polynomial `m_ν` in the product `h_μ` of complete homogeneous symmetric
polynomials. -/
noncomputable def natMatrixCount (μ ν : n.Partition) : ℕ :=
  Nat.card {A : Matrix (Fin μ.parts.card) (Fin ν.parts.card) ℕ //
    A.HasMarginals (fun i => (ofPartition μ).rowLen i) fun j => (ofPartition ν).rowLen j}

/-- `N_{μν}` counts the matrices of natural numbers with row sums the parts of `μ` and column sums
the parts of `ν`. -/
theorem natMatrixCount_def (μ ν : n.Partition) :
    natMatrixCount μ ν = Nat.card {A : Matrix (Fin μ.parts.card) (Fin ν.parts.card) ℕ //
      A.HasMarginals (fun i => (ofPartition μ).rowLen i) fun j => (ofPartition ν).rowLen j} :=
  (rfl)

/-- **`N_{μν}` as the cardinality of a finite set**, that of the matrices with row sums the parts of
`μ` and column sums the parts of `ν`. -/
theorem natMatrixCount_eq_card (μ ν : n.Partition) :
    natMatrixCount μ ν = #(marginMatrices (fun i : Fin μ.parts.card => (ofPartition μ).rowLen i)
      fun j : Fin ν.parts.card => (ofPartition ν).rowLen j) := by
  rw [natMatrixCount_def, card_marginMatrices]

/-- **`N_{μν}` is symmetric**: transposing a matrix exchanges its row and column sums. -/
theorem natMatrixCount_comm (μ ν : n.Partition) : natMatrixCount μ ν = natMatrixCount ν μ := by
  rw [natMatrixCount_eq_card, natMatrixCount_eq_card, card_marginMatrices_comm]

/-- **`N_{μν}` is positive**: a matrix of natural numbers with row sums the parts of `μ` and
column sums the parts of `ν` exists, since both margins sum to `n`. -/
theorem natMatrixCount_pos (μ ν : n.Partition) : 0 < natMatrixCount μ ν := by
  rw [natMatrixCount_eq_card, Finset.card_pos, marginMatrices_nonempty_iff,
    YoungDiagram.sum_fin_rowLen_ofPartition le_rfl,
    YoungDiagram.sum_fin_rowLen_ofPartition le_rfl]

end Nat.Partition
