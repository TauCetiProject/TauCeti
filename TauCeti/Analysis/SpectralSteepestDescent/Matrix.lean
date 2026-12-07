/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: jcguu95
-/
module

public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp

/-!
# Transpose Gram defects of the rectangular Newton–Schulz step

The cubic Newton–Schulz step has an exact quadratic recursion for its transpose Gram defect.
This supplies the algebraic part of StiefelPolarRetraction, Section 5.1: no spectral
or norm estimates are asserted here. The identities use rectangular matrices and
do not require full rank or orthonormal columns.

## References

* StiefelPolarRetraction, Section 5.1, TauCetiRoadmap.
* J. Bernstein and L. Newhouse, *Old optimizer, new norm: an anthology*,
  arXiv:2409.20325, Appendix A, Equation (36).
-/

public section

namespace TauCeti

open Matrix

variable {m n K : Type*} [Fintype m] [Fintype n] [DecidableEq n] [Field K]

/-- The cubic Newton–Schulz orthogonalization step on rectangular matrices. -/
@[expose]
def matrixNewtonSchulz (A : Matrix m n K) : Matrix m n K :=
  (1 / 2 : K) • (A * (3 - Aᵀ * A))

/-- The Newton–Schulz step is a correction by half the current Gram defect. -/
theorem matrixNewtonSchulz_eq_add_half_defect [NeZero (2 : K)] (A : Matrix m n K) :
    matrixNewtonSchulz A = A + (1 / 2 : K) • (A * (1 - Aᵀ * A)) := by
  unfold matrixNewtonSchulz
  have h3 : (3 : Matrix n n K) = (3 : K) • (1 : Matrix n n K) := by
    ext i j
    simp [Matrix.ofNat_apply, Matrix.one_apply]
  have hcoef : (1 / 2 : K) * 3 = 1 + 1 / 2 := by
    field_simp [NeZero.ne (2 : K)]
    ring
  simp only [Matrix.mul_sub, Matrix.mul_one, h3, Matrix.mul_smul, smul_sub, smul_smul]
  rw [hcoef]
  module

/-- A matrix whose transpose Gram matrix is the identity is fixed by the Newton–Schulz step. -/
theorem matrixNewtonSchulz_eq_self [NeZero (2 : K)] {A : Matrix m n K}
    (hA : Aᵀ * A = 1) : matrixNewtonSchulz A = A := by
  simp [matrixNewtonSchulz_eq_add_half_defect, hA]

/-- The Gram matrix of one Newton–Schulz step. -/
theorem transpose_matrixNewtonSchulz_mul (A : Matrix m n K) :
    (matrixNewtonSchulz A)ᵀ * matrixNewtonSchulz A =
      ((1 / 2 : K) * (1 / 2 : K)) • ((3 - Aᵀ * A) * (Aᵀ * A) * (3 - Aᵀ * A)) := by
  simp [matrixNewtonSchulz, Matrix.transpose_mul, Matrix.mul_assoc, smul_smul]

/-- The exact quadratic recursion for the Gram defect, without a rank hypothesis. -/
theorem one_sub_transpose_matrixNewtonSchulz_mul [NeZero (2 : K)] (A : Matrix m n K) :
    1 - (matrixNewtonSchulz A)ᵀ * matrixNewtonSchulz A =
      (1 / 4 : K) • ((1 - Aᵀ * A) ^ 2 * (3 + (1 - Aᵀ * A))) := by
  rw [transpose_matrixNewtonSchulz_mul]
  have h2 : (2 : K) ≠ 0 := NeZero.ne _
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  have hpoly (G : Matrix n n K) :
      (3 - G) * G * (3 - G) + (1 - G) ^ 2 * (3 + (1 - G)) = 4 := by
    noncomm_ring
    simp
  have h := hpoly (Aᵀ * A)
  have hquarter : (1 / 2 : K) * (1 / 2 : K) = 1 / 4 := by
    field_simp
    ring
  rw [hquarter]
  have hfour : (1 / 4 : K) • (4 : Matrix n n K) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.ofNat_apply, smul_eq_mul, h4]
    · simp [Matrix.ofNat_apply, hij]
  have hsum := congrArg (fun B : Matrix n n K ↦ (1 / 4 : K) • B) h
  rw [smul_add, hfour] at hsum
  rw [sub_eq_iff_eq_add]
  exact hsum.symm.trans (add_comm _ _)

end TauCeti
