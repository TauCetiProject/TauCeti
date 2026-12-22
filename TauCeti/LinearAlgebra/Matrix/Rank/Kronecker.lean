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
# Rank bounds for Kronecker products and powers

For a finite family of matrices over a field, each with finitely many columns,
`Matrix.rank_kroneckerPi_le` bounds the rank of their Kronecker product by the product
of their ranks. The row and column types may vary with the index.

For a constant family with value `A` and finite index type `κ`, `Matrix.rank_kroneckerPower_le`
bounds the rank of `A.kroneckerPower κ` by `A.rank ^ Fintype.card κ`.
Both estimates include rank zero and the empty index type.
The application to Haemers' bound is in `TauCeti.Combinatorics.SimpleGraph.Haemers`.

## References

* W. Haemers, *An upper bound for the Shannon capacity of a graph*.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, §3.7, pp. 43–45.
-/

namespace Matrix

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
