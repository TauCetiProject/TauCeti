/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Diagonal
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed

/-!
# Diagonal matrices and the exponential

A real diagonal matrix with pairwise distinct entries can be an exponential only if every
entry is positive.
The distinctness assumption matters: repeated negative entries can have real matrix logarithms.
Over an `RCLike` field, the exponential of a scalar matrix is the scalar exponential times the
identity.

## Main results

* `Matrix.diag_pos_of_exp_eq_diagonal`: positivity of a diagonal exponential with distinct entries.
* `Matrix.exp_smul_scalar`: `exp (z • scalar n β) = NormedSpace.exp (z * β) • 1`.

## References

* B. C. Hall, *Lie Groups, Lie Algebras, and Representations*, second edition, GTM 222
  (2015), Section 2.1, Propositions 2.1 and 2.3, for the matrix exponential.
* Mathlib, `Analysis/Normed/Algebra/MatrixExponential.lean`, for the diagonal exponential.
-/

public section

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real diagonal exponential with pairwise distinct entries has strictly positive entries. -/
theorem diag_pos_of_exp_eq_diagonal (A : Matrix n n ℝ) {d : n → ℝ}
    (hd : Function.Injective d) (hA : NormedSpace.exp A = diagonal d) (i : n) : 0 < d i := by
  have hc : Commute (NormedSpace.exp A) A := (Commute.refl A).exp_left
  rw [hA] at hc
  have hdiag := TauCeti.isDiag_of_commute_diagonal hd hc
  have he : NormedSpace.exp (diagonal (diag A)) = diagonal d := by
    rw [hdiag.diagonal_diag]
    exact hA
  rw [exp_diagonal] at he
  have hi := congrArg (fun M : Matrix n n ℝ => M i i) he
  simp only [diagonal_apply_eq, Pi.coe_exp, diag_apply] at hi
  rw [← hi, ← Real.exp_eq_exp_ℝ]
  exact Real.exp_pos (A i i)

/-- The exponential of a scalar matrix is the scalar exponential times the identity. -/
theorem exp_smul_scalar {K : Type*} [RCLike K] (β z : K) :
    NormedSpace.exp (z • scalar n β) = NormedSpace.exp (z * β) • (1 : Matrix n n K) := by
  open scoped Matrix.Norms.Operator in
  have h : z • scalar n β = algebraMap K (Matrix n n K) (z * β) := by
    rw [Algebra.algebraMap_eq_smul_one, ← smul_smul, scalar_apply, ← smul_one_eq_diagonal]
  have hcomm := NormedSpace.algebraMap_exp_comm (𝕂 := K) (𝔸 := Matrix n n K) (z * β)
  rw [Algebra.algebraMap_eq_smul_one] at hcomm
  rw [h]
  exact hcomm.symm

end Matrix
