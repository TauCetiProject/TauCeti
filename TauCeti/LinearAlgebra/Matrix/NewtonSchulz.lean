/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

/-!
# Transpose Gram defects of the rectangular Newton–Schulz step

The cubic Newton–Schulz orthogonalization step sends the transpose Gram defect
`E = 1 - Aᵀ * A` to `E² * (3 + E) / 4`. This defect polynomial has no constant or
linear term and has quadratic term `3 * E² / 4`. It supplies the algebraic input for
quadratic convergence estimates.
The step, correction equation and fixed-point theorem apply to rectangular matrices over
a ring in which `2` is invertible. The transpose-Gram identities require commutative
coefficients; no full-rank hypothesis is needed.

## References

* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*,
  arXiv:2409.20325, Appendix A, Equation (36).
* Y. Su and W. Huang, *An inexact Riemannian gradient descent algorithm on the Stiefel
  manifold with one Newton–Schulz iteration*, arXiv:2608.22774v1, Section 7, Equation (70),
  which quotes the Newton–Schulz defect inequality of N. J. Higham and R. S. Schreiber.
-/

public section

namespace Matrix

open Matrix

variable {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq n]

section Ring

variable [Ring K] [Invertible (2 : K)]

/-- The cubic Newton–Schulz orthogonalization step on rectangular matrices. -/
def newtonSchulz (A : Matrix m n K) : Matrix m n K :=
  (⅟(2 : K)) • (A * (3 - Aᵀ * A))

/-- The defining equation of the rectangular Newton–Schulz step. -/
theorem newtonSchulz_def (A : Matrix m n K) :
    newtonSchulz A = (⅟(2 : K)) • (A * (3 - Aᵀ * A)) := by rfl

/-- The Newton–Schulz step adds half of the matrix times its current transpose Gram defect. -/
theorem newtonSchulz_eq_add_half_defect (A : Matrix m n K) :
    newtonSchulz A = A + (⅟(2 : K)) • (A * (1 - Aᵀ * A)) := by
  rw [newtonSchulz_def]
  have h2 : A * (2 : Matrix n n K) = (2 : K) • A := by
    rw [show (2 : Matrix n n K) = 1 + 1 from one_add_one_eq_two.symm]
    simp [Matrix.mul_add, two_smul K A]
  rw [← two_add_one_eq_three, add_sub_assoc]
  simp [Matrix.mul_add, smul_add, h2]

/-- A matrix whose transpose Gram matrix is the identity is fixed by the Newton–Schulz step. -/
@[simp]
theorem newtonSchulz_eq_self {A : Matrix m n K}
    (hA : Aᵀ * A = 1) : newtonSchulz A = A := by
  simp [newtonSchulz_eq_add_half_defect, hA]

end Ring

section CommRing

variable [CommRing K] [Invertible (2 : K)]

/-- The Gram matrix of one Newton–Schulz step. -/
theorem transpose_newtonSchulz_mul_self (A : Matrix m n K) :
    (newtonSchulz A)ᵀ * newtonSchulz A =
      (⅟(2 : K) ^ 2) • ((3 - Aᵀ * A) * (Aᵀ * A) * (3 - Aᵀ * A)) := by
  simp [newtonSchulz_def, Matrix.transpose_mul, Matrix.mul_assoc, smul_smul, pow_two]

/-- The exact cubic Gram-defect recursion is divisible by the square of the current defect. -/
theorem one_sub_transpose_newtonSchulz_mul_self (A : Matrix m n K) :
    1 - (newtonSchulz A)ᵀ * newtonSchulz A =
      (⅟(2 : K) ^ 2) • ((1 - Aᵀ * A) ^ 2 * (3 + (1 - Aᵀ * A))) := by
  rw [transpose_newtonSchulz_mul_self]
  have hpoly (G : Matrix n n K) :
      (3 - G) * G * (3 - G) + (1 - G) ^ 2 * (3 + (1 - G)) = 4 := by
    noncomm_ring
    simp
  have h := hpoly (Aᵀ * A)
  have h3 : (4 : K) = (2 : K) ^ 2 := by norm_num
  have hcoef : ⅟(2 : K) ^ 2 * 4 = 1 := by
    rw [h3, ← invOf_pow, invOf_mul_self]
  have h4 : (4 : Matrix n n K) = (4 : K) • (1 : Matrix n n K) := by
    simp [ofNat_smul_eq_nsmul K]
  have hfour : (⅟(2 : K) ^ 2) • (4 : Matrix n n K) = 1 := by
    rw [h4, smul_smul, hcoef, one_smul]
  have hsum := congrArg (fun B : Matrix n n K ↦ (⅟(2 : K) ^ 2) • B) h
  rw [smul_add, hfour] at hsum
  rw [sub_eq_iff_eq_add]
  exact hsum.symm.trans (add_comm _ _)

end CommRing

end Matrix
