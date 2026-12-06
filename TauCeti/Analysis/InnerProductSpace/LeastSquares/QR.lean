/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.LeastSquares.Matrix
public import TauCeti.Analysis.Matrix.QR

/-!
# Least-squares solutions by QR factorization

If `A = Q R` with `Qᴴ Q = 1` and `R` square and nonsingular, then the least-squares problem
`A x ≈ b` has the unique solution `x = R⁻¹ Qᴴ b`: substituting `A = Q R` in the normal equations
`Aᴴ A x = Aᴴ b` and using `Qᴴ Q = 1` reduces them to `Rᴴ R x = Rᴴ Qᴴ b`, and `Rᴴ` is invertible.
No triangularity of `R` is needed; for a reduced QR factorization (`Matrix.IsReducedQR`) the
solution is obtained by back substitution in `R x = Qᴴ b`.

## Main results

* `Matrix.isLeastSquares_toEuclideanLin_iff_of_eq_mul`: if `A = Q R`, `Qᴴ Q = 1` and
  `det R ≠ 0`, then `x` is a least-squares solution of `A x ≈ b` exactly when
  `x = R⁻¹ Qᴴ b`.
* `Matrix.isLeastSquares_toEuclideanLin_iff_of_isReducedQR`: the same for a reduced QR
  factorization with `det R ≠ 0`.

The argument is adapted from B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>),
commit 8efdbf7, `NASC/DirectMethods.lean` (`NASC.minimizesLeastSquares_iff_of_thinQR`), here
stated for main's `LinearMap.IsLeastSquares`, for any finite row index type, and for a general
nonsingular `R` (no triangularity).

## References

* Å. Björck, *Numerical Methods for Least Squares Problems*, 2nd ed., SIAM, 2024,
  Theorem 2.2.5, p. 56 (real case).
* L. N. Trefethen and D. Bau, *Numerical Linear Algebra*, SIAM, 1997, Algorithm 11.2, p. 83.
-/

public section

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-- **Least squares by an orthonormal factorization.** If `A = Q R`, where `Q` has orthonormal
columns (`Qᴴ Q = 1`) and the square factor `R` is nonsingular, then `x` is a least-squares
solution of `A x ≈ b` if and only if `x = R⁻¹ Qᴴ b`; in particular the solution is unique. -/
theorem isLeastSquares_toEuclideanLin_iff_of_eq_mul [DecidableEq m] {A Q : Matrix m n 𝕜}
    {R : Matrix n n 𝕜} (hQ : Qᴴ * Q = 1) (hA : A = Q * R) (hR : R.det ≠ 0)
    (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 n) :
    (toEuclideanLin A).IsLeastSquares b x ↔ x = toEuclideanLin R⁻¹ (toEuclideanLin Qᴴ b) := by
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.2 hR
  have hRHu : IsUnit Rᴴ := by
    rw [isUnit_iff_isUnit_det, det_conjTranspose]
    exact hRu.star
  have hinj : Function.Injective (toEuclideanLin Rᴴ) :=
    (injective_toEuclideanLin_iff _).2 (mulVec_injective_iff_isUnit.2 hRHu)
  -- With `A = Q R` and `Qᴴ Q = 1`, the normal equations are `Rᴴ (R x) = Rᴴ (Qᴴ b)`.
  have hAA : Aᴴ * A = Rᴴ * R := by
    rw [hA, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul]
  have hAb : Aᴴ = Rᴴ * Qᴴ := by rw [hA, conjTranspose_mul]
  have hne : (toEuclideanLin A).IsLeastSquares b x ↔
      toEuclideanLin (Aᴴ * A) x = toEuclideanLin Aᴴ b :=
    (isLeastSquares_toEuclideanLin_tfae A b x).out 1 2
  rw [hne, hAA, hAb, toLpLin_mul_same,
    toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply, hinj.eq_iff]
  constructor
  · intro h
    rw [← h, ← LinearMap.comp_apply, ← toLpLin_mul_same, nonsing_inv_mul R hRu, toLpLin_one,
      LinearMap.id_apply]
  · rintro rfl
    rw [← LinearMap.comp_apply, ← toLpLin_mul_same, mul_nonsing_inv R hRu, toLpLin_one,
      LinearMap.id_apply]

/-- **Least squares by QR factorization** (Björck, Theorem 2.2.5; Trefethen–Bau,
Algorithm 11.2). If `A = Q R` is a reduced QR factorization with `det R ≠ 0`, then `x` is a
least-squares solution of `A x ≈ b` if and only if `x = R⁻¹ Qᴴ b`. -/
theorem isLeastSquares_toEuclideanLin_iff_of_isReducedQR [DecidableEq m] {k : ℕ}
    {A Q : Matrix m (Fin k) 𝕜} {R : Matrix (Fin k) (Fin k) 𝕜} (h : IsReducedQR A Q R)
    (hR : R.det ≠ 0) (b : EuclideanSpace 𝕜 m) (x : EuclideanSpace 𝕜 (Fin k)) :
    (toEuclideanLin A).IsLeastSquares b x ↔ x = toEuclideanLin R⁻¹ (toEuclideanLin Qᴴ b) :=
  isLeastSquares_toEuclideanLin_iff_of_eq_mul h.conjTranspose_mul_self_eq_one h.eq_mul hR b x

end Matrix
