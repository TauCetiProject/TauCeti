/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.Group.Invertible.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Transpose Gram defects of the rectangular Newton–Schulz step

The cubic Newton–Schulz orthogonalization step sends the transpose Gram defect
`E = 1 - Aᵀ * A` to `E² * (3 + E) / 4`. This exact cubic identity has leading term
`3 * E² / 4` and supplies the algebraic input for quadratic convergence estimates.
The identities apply to rectangular matrices over a commutative ring in which `2` is
invertible; no full-rank hypothesis is needed.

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
  [CommRing K] [Invertible (2 : K)]

/-- The cubic Newton–Schulz orthogonalization step on rectangular matrices. -/
def newtonSchulz (A : Matrix m n K) : Matrix m n K :=
  (⅟(2 : K)) • (A * (3 - Aᵀ * A))

/-- The defining equation of the rectangular Newton–Schulz step. -/
theorem newtonSchulz_def (A : Matrix m n K) :
    newtonSchulz A = (⅟(2 : K)) • (A * (3 - Aᵀ * A)) := by rfl

/-- The Newton–Schulz step is a correction by half the current Gram defect. -/
theorem newtonSchulz_eq_add_half_defect (A : Matrix m n K) :
    newtonSchulz A = A + (⅟(2 : K)) • (A * (1 - Aᵀ * A)) := by
  rw [newtonSchulz_def]
  have h3 : (3 : Matrix n n K) = (3 : K) • (1 : Matrix n n K) := by
    simp [ofNat_smul_eq_nsmul K]
  have hcoef : ⅟(2 : K) * 3 = 1 + ⅟(2 : K) := by
    calc
      ⅟(2 : K) * 3 = ⅟(2 : K) * 2 + ⅟(2 : K) := by ring
      _ = 1 + ⅟(2 : K) := by rw [invOf_mul_self]
  simp only [Matrix.mul_sub, Matrix.mul_one, h3, Matrix.mul_smul, smul_sub, smul_smul]
  rw [hcoef]
  module

/-- A matrix whose transpose Gram matrix is the identity is fixed by the Newton–Schulz step. -/
@[simp]
theorem newtonSchulz_eq_self {A : Matrix m n K}
    (hA : Aᵀ * A = 1) : newtonSchulz A = A := by
  simp [newtonSchulz_eq_add_half_defect, hA]

/-- The Gram matrix of one Newton–Schulz step. -/
theorem transpose_newtonSchulz_mul (A : Matrix m n K) :
    (newtonSchulz A)ᵀ * newtonSchulz A =
      (⅟(2 : K) ^ 2) • ((3 - Aᵀ * A) * (Aᵀ * A) * (3 - Aᵀ * A)) := by
  simp [newtonSchulz_def, Matrix.transpose_mul, Matrix.mul_assoc, smul_smul, pow_two]

/-- The exact cubic Gram-defect recursion, whose leading term is quadratic in the defect. -/
theorem one_sub_transpose_newtonSchulz_mul (A : Matrix m n K) :
    1 - (newtonSchulz A)ᵀ * newtonSchulz A =
      (⅟(2 : K) ^ 2) • ((1 - Aᵀ * A) ^ 2 * (3 + (1 - Aᵀ * A))) := by
  rw [transpose_newtonSchulz_mul]
  have hpoly (G : Matrix n n K) :
      (3 - G) * G * (3 - G) + (1 - G) ^ 2 * (3 + (1 - G)) = 4 := by
    noncomm_ring
    simp
  have h := hpoly (Aᵀ * A)
  have hcoef : ⅟(2 : K) ^ 2 * 4 = 1 := by
    calc
      ⅟(2 : K) ^ 2 * 4 = (⅟(2 : K) * 2) * (⅟(2 : K) * 2) := by ring
      _ = 1 := by rw [invOf_mul_self]; simp
  have hfour : (⅟(2 : K) ^ 2) • (4 : Matrix n n K) = 1 := by
    rw [show (4 : Matrix n n K) = (4 : K) • (1 : Matrix n n K) by
      simp [ofNat_smul_eq_nsmul K], smul_smul, hcoef, one_smul]
  have hsum := congrArg (fun B : Matrix n n K ↦ (⅟(2 : K) ^ 2) • B) h
  rw [smul_add, hfour] at hsum
  rw [sub_eq_iff_eq_add]
  exact hsum.symm.trans (add_comm _ _)

end Matrix
