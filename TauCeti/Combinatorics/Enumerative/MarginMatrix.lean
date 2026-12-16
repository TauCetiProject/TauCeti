/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.Data.Matrix.Marginals
import Mathlib.Data.Matrix.Basic

/-!
# Matrices of natural numbers with prescribed margins

For finite types `ι` and `κ` and functions `r : ι → ℕ` and `c : κ → ℕ`, the matrices of natural
numbers with row sums `r` and column sums `c`, the condition `Matrix.HasMarginals`, form the finite
set `TauCeti.marginMatrices r c`. It is empty unless `r` and `c` have the same total.

These matrices are the `ι`-tuples of rows, the `i`-th one in the antidiagonal `Finset.piAntidiag`
of `r i`, that satisfy the conditions on the columns.

## Main definitions

* `TauCeti.marginMatrices r c`: the finite set of matrices of natural numbers with row sums `r` and
  column sums `c`.

## Main results

* `TauCeti.mem_marginMatrices`: membership is the predicate `Matrix.HasMarginals`.
* `TauCeti.card_marginMatrices`: its cardinality is that of the subtype of such matrices.
* `TauCeti.card_marginMatrices_comp_equiv`: the cardinality does not depend on the labels of the
  rows and columns.
* `TauCeti.card_marginMatrices_comm`: the cardinality is symmetric in the row and column sums.
-/

public section

open Finset

namespace TauCeti

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The finite set of **matrices of natural numbers with row sums `r` and column sums `c`**. -/
def marginMatrices (r : ι → ℕ) (c : κ → ℕ) : Finset (Matrix ι κ ℕ) :=
  {A ∈ (Fintype.piFinset fun i => piAntidiag univ (r i)).map Matrix.of.toEmbedding |
    ∀ j, ∑ i, A i j = c j}

/-- The matrices with row sums `r` and column sums `c`, as the tuples of rows in the antidiagonals
of the `r i` that satisfy the conditions on the columns. -/
theorem marginMatrices_def (r : ι → ℕ) (c : κ → ℕ) :
    marginMatrices r c =
      {A ∈ (Fintype.piFinset fun i : ι => piAntidiag (univ : Finset κ) (r i)).map
          Matrix.of.toEmbedding | ∀ j, ∑ i, A i j = c j} :=
  (rfl)

/-- A matrix belongs to `marginMatrices r c` exactly when its row sums are `r` and its column sums
are `c`, in the sense of `Matrix.HasMarginals`. -/
@[simp]
theorem mem_marginMatrices {r : ι → ℕ} {c : κ → ℕ} {A : Matrix ι κ ℕ} :
    A ∈ marginMatrices r c ↔ A.HasMarginals r c := by
  obtain ⟨B, rfl⟩ := Matrix.of.surjective A
  simp [marginMatrices_def]

/-- The number of matrices with row sums `r` and column sums `c`, as the cardinality of a
subtype. -/
theorem card_marginMatrices (r : ι → ℕ) (c : κ → ℕ) :
    #(marginMatrices r c) = Nat.card {A : Matrix ι κ ℕ // A.HasMarginals r c} := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => mem_marginMatrices)

/-- Relabelling the rows and the columns does not change the number of matrices with given row and
column sums. -/
theorem card_marginMatrices_comp_equiv {ι' κ' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype κ']
    [DecidableEq κ'] (e : ι' ≃ ι) (e' : κ' ≃ κ) (r : ι → ℕ) (c : κ → ℕ) :
    #(marginMatrices (r ∘ e) (c ∘ e')) = #(marginMatrices r c) := by
  refine (card_equiv (Matrix.reindex e.symm e'.symm) fun A => ?_).symm
  simp only [mem_marginMatrices, Matrix.reindex_apply, Equiv.symm_symm,
    Matrix.hasMarginals_submatrix_equiv]

/-- Transposition: exchanging the row sums and the column sums does not change the number of
matrices. -/
theorem card_marginMatrices_comm (r : ι → ℕ) (c : κ → ℕ) :
    #(marginMatrices r c) = #(marginMatrices c r) :=
  card_equiv (Matrix.transposeAddEquiv ι κ ℕ).toEquiv fun A => by
    simp only [mem_marginMatrices, AddEquiv.toEquiv_eq_coe, AddEquiv.coe_toEquiv,
      Matrix.transposeAddEquiv_apply, Matrix.hasMarginals_transpose]

end TauCeti
