/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Ranks of Kronecker products and powers

For two matrices over a field with finitely many columns, `Matrix.rank_kronecker_le` bounds the
rank of their Kronecker product by the product of their ranks. With finitely many rows as well,
the rank of the Kronecker product is the product of the ranks (`Matrix.rank_kronecker`): two nonzero
minors of maximal size give a nonzero minor of the product. For a finite family of matrices
over a field, each with finitely many columns, `Matrix.rank_kroneckerPi_le` bounds the rank of
their Kronecker product by the product of their ranks. The row and column types may vary with the
index.

For a constant family with value `A` and finite index type `κ`, `Matrix.rank_kroneckerPower_le`
bounds the rank of `A.kroneckerPower κ` by `A.rank ^ Fintype.card κ`.
These estimates include rank zero and the empty index type.
The application to Haemers' bound is in `TauCeti.Combinatorics.SimpleGraph.Haemers`.

## References

* W. Haemers, *An upper bound for the Shannon capacity of a graph*.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, §3.7, pp. 43–45.
-/

namespace Matrix

open scoped Kronecker

/-- The rank of the Kronecker product of two matrices over a field, each with finitely many
columns, is at most the product of their ranks. -/
public theorem rank_kronecker_le {l m n p K : Type*} [Finite m] [Finite p] [Field K]
    (A : Matrix l m K) (B : Matrix n p K) : (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
  obtain ⟨L, R, hA⟩ := A.exists_eq_mul_fin_rank
  obtain ⟨L', R', hB⟩ := B.exists_eq_mul_fin_rank
  conv_lhs => rw [hA, hB, mul_kronecker_mul]
  refine (rank_mul_le_left _ _).trans ?_
  simpa only [Fintype.card_prod, Fintype.card_fin] using (L ⊗ₖ L').rank_le_card_width

/-- **The rank of a Kronecker product.** Over a field, the rank of the Kronecker product of two
matrices with finitely many rows and columns is the product of their ranks. -/
public theorem rank_kronecker {l m n p K : Type*} [Finite l] [Finite m] [Finite n] [Finite p]
    [Field K] (A : Matrix l m K) (B : Matrix n p K) : (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  refine (rank_kronecker_le A B).antisymm ?_
  obtain ⟨r, c, hA⟩ := le_rank_iff_exists_det_submatrix_ne_zero.1 (le_refl A.rank)
  obtain ⟨r', c', hB⟩ := le_rank_iff_exists_det_submatrix_ne_zero.1 (le_refl B.rank)
  -- The Kronecker product of two nonzero minors of maximal size is a nonzero minor of `A ⊗ₖ B`.
  have h : ((A ⊗ₖ B).submatrix (Prod.map r r') (Prod.map c c')).det ≠ 0 := by
    rw [← kroneckerMap_submatrix_submatrix, det_kronecker]
    exact mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB)
  simpa [rank_of_det_ne_zero h] using
    rank_submatrix_le_of_finite_width (A ⊗ₖ B) (Prod.map r r') (Prod.map c c')

/-- The rank of the Kronecker product of a finite family of matrices over a field, each with
finitely many columns, is at most the product of their ranks. -/
public theorem rank_kroneckerPi_le {κ K : Type*} {m n : κ → Type*} [Fintype κ]
    [∀ i, Finite (n i)] [Field K] (A : ∀ i, Matrix (m i) (n i) K) :
    (kroneckerPi A).rank ≤ ∏ i, (A i).rank := by
  classical
  choose L R hA using fun i => (A i).exists_eq_mul_fin_rank
  conv_lhs => rw [funext hA, kroneckerPi_mul]
  refine (rank_mul_le_left _ _).trans ?_
  simpa only [Fintype.card_pi, Fintype.card_fin] using (kroneckerPi L).rank_le_card_width

/-- The rank of a Kronecker power of a matrix over a field with finitely many columns is at
most the corresponding power of its rank. -/
public theorem rank_kroneckerPower_le {m n K : Type*} [Finite n] [Field K]
    (A : Matrix m n K) (κ : Type*) [Fintype κ] :
    (A.kroneckerPower κ).rank ≤ A.rank ^ Fintype.card κ := by
  simpa only [kroneckerPower_eq_kroneckerPi, Finset.prod_const, Finset.card_univ] using
    rank_kroneckerPi_le (fun _ : κ ↦ A)

end Matrix
