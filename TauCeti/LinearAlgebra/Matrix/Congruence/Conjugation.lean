/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# Conjugation by similitudes

Let `J` be a square matrix over a commutative semiring. A similitude of `J` with multiplier `r` is a
matrix `g` with `g J gᵀ = r J` in the row convention, or `gᵀ J g = r J` in the column convention;
for `r = 1` it is an isometry. For a general `J` the two conventions differ, and each result below
needs the one that it states. Let `g` be a matrix with inverse `g⁻¹`.

* If `gᵀ J g = r J` (column convention), then conjugation by `g` changes the bilinear form `J A` of
  a matrix `A` by the congruence along `g⁻¹` and the factor `r`.
* If `g⁻¹` is a similitude in the row convention, then conjugation by `g` preserves the isometries
  in the row convention, the matrices `A` with `A J Aᵀ = J`.

Over a commutative ring, let `J` be skew-symmetric with `J ^ 2 = -1`. A similitude `A` in the row
convention, with multiplier `r`, for which the form `J A` is symmetric satisfies `A ^ 2 = -r`; for
`r = 1` it is a complex structure.

## Main results

* `Matrix.mul_self_eq_neg_smul_one_of_isSymm`: `A ^ 2 = -r` if `A J Aᵀ = r J` and `J A` is
  symmetric, for `J` skew-symmetric with `J ^ 2 = -1`.
* `Matrix.mul_conj_eq_smul_of_transpose_mul_mul_eq_smul`: `J (g A g⁻¹) = r (g⁻¹)ᵀ (J A) g⁻¹` if
  `gᵀ J g = r J`.
* `Matrix.conj_mul_mul_transpose_conj`: if `g⁻¹ J (g⁻¹)ᵀ = r J` and `A J Aᵀ = J`, then `g A g⁻¹`
  satisfies the same equation as `A`.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n]

/-- Let `J` be skew-symmetric with `J ^ 2 = -1`. A similitude `A` of `J` with multiplier `r`, in the
row convention `A J Aᵀ = r J`, for which the form `J A` is symmetric has square `-r`. -/
theorem mul_self_eq_neg_smul_one_of_isSymm [CommRing R] {J A : Matrix n n R} {r : R}
    (hJ : J * J = -1) (hJt : Jᵀ = -J) (hA : A * J * Aᵀ = r • J) (hsymm : (J * A).IsSymm) :
    A * A = -(r • 1) := by
  have h : J * A = -(Aᵀ * J) := by rw [← hsymm.eq, transpose_mul, hJt, Matrix.mul_neg]
  calc A * A = -(A * (J * J) * A) := by simp [hJ]
    _ = -(A * J * (J * A)) := by simp only [Matrix.mul_assoc]
    _ = A * J * Aᵀ * J := by rw [h, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
    _ = -(r • 1) := by rw [hA, Matrix.smul_mul, hJ, smul_neg]

variable [CommSemiring R] {J A g h : Matrix n n R} {r : R}

/-- **Conjugation by a similitude and the form `J A`**: let `g` be a similitude of `J` with
multiplier `r`, in the column convention `gᵀ J g = r J`, and with inverse `h`. Then `J (g A h)` is
the congruate of `J A` along `h`, times `r`. -/
theorem mul_conj_eq_smul_of_transpose_mul_mul_eq_smul (hgh : g * h = 1)
    (hg : gᵀ * J * g = r • J) (A : Matrix n n R) :
    J * (g * A * h) = r • (hᵀ * (J * A) * h) := by
  calc _ = (g * h)ᵀ * J * (g * A * h) := by rw [hgh, transpose_one, Matrix.one_mul]
    _ = hᵀ * (gᵀ * J * g * A) * h := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = r • (hᵀ * (J * A) * h) := by simp only [hg, Matrix.smul_mul, Matrix.mul_smul]

/-- **Similitudes conjugate isometries to isometries**: if `h` is a similitude of `J` in the row
convention `h J hᵀ = r J`, with inverse `g`, and `A J Aᵀ = J`, then `g A h` satisfies the same
equation as `A`. -/
theorem conj_mul_mul_transpose_conj (hgh : g * h = 1) (hh : h * J * hᵀ = r • J)
    (hA : A * J * Aᵀ = J) : g * A * h * J * (g * A * h)ᵀ = J := by
  calc _ = g * (A * (h * J * hᵀ) * Aᵀ) * gᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = g * (h * J * hᵀ) * gᵀ := by rw [hh, Matrix.mul_smul, Matrix.smul_mul, hA]
    _ = J := mul_mul_mul_transpose_mul_transpose_of_mul_eq_one hgh J

end Matrix
