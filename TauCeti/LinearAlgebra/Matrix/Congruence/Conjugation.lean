/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Matrix.Congruence

/-!
# Conjugation by similitudes

Let `J` be a square matrix over a commutative semiring. A similitude of `J` with multiplier `r` is a
matrix `g` with `g J gᵀ = r J`; for `r = 1` it is an isometry. Conjugation by an invertible
similitude preserves the isometries of `J`.

Now let the scalars form a commutative ring. If `J ^ 2 = -1`, as for the standard symplectic form,
conjugation of a matrix `A` by `g` changes the bilinear form `J A` by the congruence along `g⁻¹` and
the factor `r`. A similitude `A` of a skew-symmetric `J` with `J ^ 2 = -1` for which the form `J A`
is symmetric satisfies `A ^ 2 = -r`; for `r = 1` it is a complex structure.

## Main results

* `Matrix.mul_self_eq_neg_smul_one_of_isSymm`: `A ^ 2 = -r` for a similitude `A` with `J A`
  symmetric.
* `Matrix.mul_conj_eq_smul_of_mul_mul_transpose_eq_smul`: `J (g A g⁻¹) = r (g⁻¹)ᵀ (J A) g⁻¹`.
* `Matrix.conj_mul_mul_transpose_conj`: similitudes conjugate isometries to isometries.
-/

public section

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {J A : Matrix n n R} {r : R}

/-- Let `J` be skew-symmetric with `J ^ 2 = -1`. A similitude `A` of `J` with multiplier `r` for
which the form `J A` is symmetric has square `-r`. -/
theorem mul_self_eq_neg_smul_one_of_isSymm (hJ : J * J = -1) (hJt : Jᵀ = -J)
    (hA : A * J * Aᵀ = r • J) (hsymm : (J * A).IsSymm) : A * A = -(r • 1) := by
  have h : J * A = -(Aᵀ * J) := by rw [← hsymm.eq, transpose_mul, hJt, Matrix.mul_neg]
  calc A * A = -(A * (J * J) * A) := by simp [hJ]
    _ = -(A * J * (J * A)) := by simp only [Matrix.mul_assoc]
    _ = A * J * Aᵀ * J := by rw [h, Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc]
    _ = -(r • 1) := by rw [hA, Matrix.smul_mul, hJ, smul_neg]

/-- **Conjugation by a similitude and the form `J A`**: let `J ^ 2 = -1`, and let `g` be an
invertible similitude of `J` with multiplier `r`. Then `J (g A g⁻¹)` is the congruate of `J A`
along `g⁻¹`, times `r`. -/
theorem mul_conj_eq_smul_of_mul_mul_transpose_eq_smul (hJ : J * J = -1) {g : (Matrix n n R)ˣ}
    (hg : g.val * J * g.valᵀ = r • J) (A : Matrix n n R) :
    J * (g.val * A * g⁻¹.val) = r • (g⁻¹.valᵀ * (J * A) * g⁻¹.val) := by
  have h : g.val * J = r • (J * g⁻¹.valᵀ) := by
    rw [← Matrix.smul_mul, ← hg, Matrix.mul_assoc _ g.valᵀ, ← transpose_mul, Units.inv_mul,
      transpose_one, Matrix.mul_one]
  have h' : J * g.val = r • (g⁻¹.valᵀ * J) := by
    calc J * g.val = -(J * (g.val * J) * J) := by simp [Matrix.mul_assoc, hJ]
      _ = -(r • (J * J * g⁻¹.valᵀ * J)) := by
        rw [h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc J J]
      _ = r • (g⁻¹.valᵀ * J) := by simp [hJ]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h']
  simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- **Similitudes conjugate isometries to isometries**: if `h` is a similitude of `J` with
inverse `g`, and `A J Aᵀ = J`, then `g A h` has the same property. -/
theorem conj_mul_mul_transpose_conj {n R : Type*} [Fintype n] [DecidableEq n] [CommSemiring R]
    {J A g h : Matrix n n R} {r : R} (hgh : g * h = 1) (hh : h * J * hᵀ = r • J)
    (hA : A * J * Aᵀ = J) : g * A * h * J * (g * A * h)ᵀ = J := by
  calc _ = g * (A * (h * J * hᵀ) * Aᵀ) * gᵀ := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = g * (h * J * hᵀ) * gᵀ := by rw [hh, Matrix.mul_smul, Matrix.smul_mul, hA]
    _ = J := mul_mul_mul_transpose_mul_transpose_of_mul_eq_one hgh J

end Matrix
