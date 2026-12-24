/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The exponential and real diagonal matrices

The exponential of a real diagonal matrix is the diagonal matrix of the exponentials of its entries.

A real diagonal matrix with pairwise distinct entries can be an exponential only if every
entry is positive.
The distinctness assumption matters: repeated negative entries can have real matrix logarithms.

## Main results

* `Matrix.IsDiag.exp_eq_diagonal`: the exponential of a real diagonal matrix, entrywise.
* `Matrix.diag_pos_of_exp_eq_diagonal`: positivity of a diagonal exponential with distinct entries.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, GTM 222
  (2015), Section 2.1, Propositions 2.1 and 2.3, for the matrix exponential.
* Mathlib, `Analysis/Normed/Algebra/MatrixExponential.lean`, for the diagonal exponential.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exponential of a real diagonal matrix is the diagonal matrix of the exponentials of its
entries. -/
theorem IsDiag.exp_eq_diagonal {A : Matrix n n ℝ} (hA : A.IsDiag) :
    NormedSpace.exp A = diagonal fun i ↦ Real.exp (A i i) := by
  conv_lhs => rw [← hA.diagonal_diag, exp_diagonal]
  congr 1
  ext i
  simp [Real.exp_eq_exp_ℝ]

/-- A real diagonal exponential with pairwise distinct entries has strictly positive entries. -/
theorem diag_pos_of_exp_eq_diagonal (A : Matrix n n ℝ) {d : n → ℝ}
    (hd : Function.Injective d) (hA : NormedSpace.exp A = diagonal d) (i : n) : 0 < d i := by
  have hc : Commute (NormedSpace.exp A) A := (Commute.refl A).exp_left
  rw [hA] at hc
  rw [(TauCeti.isDiag_of_commute_diagonal hd hc).exp_eq_diagonal] at hA
  rw [← congrFun (diagonal_injective hA) i]
  exact Real.exp_pos (A i i)

end Matrix
