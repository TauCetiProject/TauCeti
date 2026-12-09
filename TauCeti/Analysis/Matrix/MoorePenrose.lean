/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Frobenius

/-!
# The Moore–Penrose inverse of a matrix

`Matrix.moorePenroseInverse A` is the matrix of `LinearMap.moorePenroseInverse` of the Euclidean
operator `Matrix.toEuclideanLin A`. It is defined for every rectangular matrix, with no rank
hypothesis, and it is the unique matrix `D` satisfying the four Penrose equations

```text
A D A = A     D A D = D     (A D)ᴴ = A D     (D A)ᴴ = D A
```

When `A Aᴴ` is invertible (that is, `A` has full row rank) the Moore–Penrose inverse is the right
inverse `Aᴴ (A Aᴴ)⁻¹`, and dually it is the left inverse `(Aᴴ A)⁻¹ Aᴴ` when `Aᴴ A` is invertible.
In the first case its squared Frobenius norm is the trace of `(A Aᴴ)⁻¹`; this is the identity
through which the moments of the pseudoinverse of a Gaussian matrix reduce to the mean of an
inverse-Wishart matrix.

## Main definitions

* `Matrix.moorePenroseInverse A`: the Moore–Penrose inverse of a rectangular matrix.

## Main results

* `Matrix.toEuclideanLin_moorePenroseInverse`: its Euclidean operator is the Moore–Penrose
  inverse of the Euclidean operator of `A`.
* `Matrix.mul_moorePenroseInverse_mul_self`, `Matrix.moorePenroseInverse_mul_self_mul`,
  `Matrix.isHermitian_mul_moorePenroseInverse`, `Matrix.isHermitian_moorePenroseInverse_mul`:
  the four Penrose equations.
* `Matrix.eq_moorePenroseInverse_of_penrose`: the Penrose equations characterize it.
* `Matrix.moorePenroseInverse_moorePenroseInverse`, `Matrix.conjTranspose_moorePenroseInverse`
  and `Matrix.moorePenroseInverse_eq_inv`: it is involutive, commutes with the conjugate
  transpose, and is the inverse of an invertible square matrix.
* `Matrix.moorePenroseInverse_eq_conjTranspose_mul_inv` and
  `Matrix.moorePenroseInverse_eq_inv_mul_conjTranspose`: the full-row-rank and full-column-rank
  formulas.
* `Matrix.frobenius_norm_moorePenroseInverse_sq`: for invertible `A Aᴴ`,
  `‖A⁺‖_F² = re (tr (A Aᴴ)⁻¹)`.

## References

* R. Penrose, *A generalized inverse for matrices*, Proc. Cambridge Philos. Soc. **51** (1955),
  406–413.
* A. Ben-Israel, T. N. E. Greville, *Generalized Inverses: Theory and Applications*, 2nd ed.,
  CMS Books in Mathematics, Springer (2003), Chapter 1.
-/

public section

noncomputable section

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- The **Moore–Penrose inverse** of a rectangular matrix: the matrix of the Moore–Penrose
inverse `LinearMap.moorePenroseInverse` of its Euclidean operator. It exists for every matrix,
whatever its rank, and is characterized by the four Penrose equations
(`Matrix.eq_moorePenroseInverse_of_penrose`). -/
def moorePenroseInverse (A : Matrix m n 𝕜) : Matrix n m 𝕜 :=
  toEuclideanLin.symm (toEuclideanLin A).moorePenroseInverse

/-- The Euclidean operator of the Moore–Penrose inverse of `A` is the Moore–Penrose inverse of
the Euclidean operator of `A`. -/
@[simp]
theorem toEuclideanLin_moorePenroseInverse (A : Matrix m n 𝕜) :
    toEuclideanLin A.moorePenroseInverse = (toEuclideanLin A).moorePenroseInverse :=
  toEuclideanLin.apply_symm_apply _

/-- The Euclidean operator of the Moore–Penrose inverse is a Moore–Penrose inverse of the
Euclidean operator of `A`, in the sense of the predicate `LinearMap.IsMoorePenroseInverse`. -/
theorem isMoorePenroseInverse_toEuclideanLin_moorePenroseInverse (A : Matrix m n 𝕜) :
    (toEuclideanLin A).IsMoorePenroseInverse (toEuclideanLin A.moorePenroseInverse) := by
  rw [toEuclideanLin_moorePenroseInverse]
  exact (toEuclideanLin A).isMoorePenroseInverse_moorePenroseInverse

/-- The first Penrose equation, `A A⁺ A = A`. -/
theorem mul_moorePenroseInverse_mul_self (A : Matrix m n 𝕜) :
    A * A.moorePenroseInverse * A = A :=
  toEuclideanLin.injective <| by
    simpa only [toLpLin_mul_same, LinearMap.comp_assoc] using
      (isMoorePenroseInverse_toEuclideanLin_moorePenroseInverse A).comp_comp_self

/-- The second Penrose equation, `A⁺ A A⁺ = A⁺`. -/
theorem moorePenroseInverse_mul_self_mul (A : Matrix m n 𝕜) :
    A.moorePenroseInverse * A * A.moorePenroseInverse = A.moorePenroseInverse :=
  toEuclideanLin.injective <| by
    simpa only [toLpLin_mul_same, LinearMap.comp_assoc] using
      (isMoorePenroseInverse_toEuclideanLin_moorePenroseInverse A).comp_comp_self'

/-- The third Penrose equation: `A A⁺` is Hermitian. -/
theorem isHermitian_mul_moorePenroseInverse (A : Matrix m n 𝕜) :
    (A * A.moorePenroseInverse).IsHermitian := by
  rw [← isSymmetric_toEuclideanLin_iff, toLpLin_mul_same]
  exact (isMoorePenroseInverse_toEuclideanLin_moorePenroseInverse A).isSymmetric_comp

/-- The fourth Penrose equation: `A⁺ A` is Hermitian. -/
theorem isHermitian_moorePenroseInverse_mul (A : Matrix m n 𝕜) :
    (A.moorePenroseInverse * A).IsHermitian := by
  rw [← isSymmetric_toEuclideanLin_iff, toLpLin_mul_same]
  exact (isMoorePenroseInverse_toEuclideanLin_moorePenroseInverse A).isSymmetric_comp'

/-- **The Penrose equations characterize the Moore–Penrose inverse**: a matrix `D` with
`A D A = A`, `D A D = D` and `A D`, `D A` Hermitian is `A⁺`. -/
theorem eq_moorePenroseInverse_of_penrose {A : Matrix m n 𝕜} {D : Matrix n m 𝕜}
    (h₁ : A * D * A = A) (h₂ : D * A * D = D) (h₃ : (A * D).IsHermitian)
    (h₄ : (D * A).IsHermitian) : D = A.moorePenroseInverse :=
  toEuclideanLin.injective <| by
    rw [toEuclideanLin_moorePenroseInverse]
    exact (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse _).mp
      (isMoorePenroseInverse_toEuclideanLin_of_penrose h₁ h₂ h₃ h₄)

/-- The Moore–Penrose inverse of the zero matrix is zero. -/
@[simp]
theorem moorePenroseInverse_zero : (0 : Matrix m n 𝕜).moorePenroseInverse = 0 :=
  (eq_moorePenroseInverse_of_penrose (by simp) (by simp) (by simp [IsHermitian])
    (by simp [IsHermitian])).symm

/-- The Moore–Penrose inverse is involutive: `(A⁺)⁺ = A`. -/
@[simp]
theorem moorePenroseInverse_moorePenroseInverse (A : Matrix m n 𝕜) :
    A.moorePenroseInverse.moorePenroseInverse = A :=
  (eq_moorePenroseInverse_of_penrose (moorePenroseInverse_mul_self_mul A)
    (mul_moorePenroseInverse_mul_self A) (isHermitian_moorePenroseInverse_mul A)
    (isHermitian_mul_moorePenroseInverse A)).symm

/-- The Moore–Penrose inverse commutes with the conjugate transpose: `(A⁺)ᴴ = (Aᴴ)⁺`. -/
theorem conjTranspose_moorePenroseInverse (A : Matrix m n 𝕜) :
    A.moorePenroseInverseᴴ = Aᴴ.moorePenroseInverse := by
  refine eq_moorePenroseInverse_of_penrose ?_ ?_ ?_ ?_
  · rw [← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc,
      mul_moorePenroseInverse_mul_self]
  · rw [← conjTranspose_mul, ← conjTranspose_mul, ← Matrix.mul_assoc,
      moorePenroseInverse_mul_self_mul]
  · rw [← conjTranspose_mul]
    exact (isHermitian_moorePenroseInverse_mul A).conjTranspose
  · rw [← conjTranspose_mul]
    exact (isHermitian_mul_moorePenroseInverse A).conjTranspose

/-- The Moore–Penrose inverse of an invertible square matrix is its inverse. -/
theorem moorePenroseInverse_eq_inv {A : Matrix n n 𝕜} (h : IsUnit A) :
    A.moorePenroseInverse = A⁻¹ := by
  have hdet := (isUnit_iff_isUnit_det A).mp h
  refine (eq_moorePenroseInverse_of_penrose ?_ ?_ ?_ ?_).symm
  · rw [mul_nonsing_inv A hdet, Matrix.one_mul]
  · rw [nonsing_inv_mul A hdet, Matrix.one_mul]
  · rw [mul_nonsing_inv A hdet]
    exact isHermitian_one
  · rw [nonsing_inv_mul A hdet]
    exact isHermitian_one

/-- **Full row rank.** When `A Aᴴ` is invertible, the Moore–Penrose inverse of `A` is the right
inverse `Aᴴ (A Aᴴ)⁻¹`. -/
theorem moorePenroseInverse_eq_conjTranspose_mul_inv {A : Matrix m n 𝕜} (h : IsUnit (A * Aᴴ)) :
    A.moorePenroseInverse = Aᴴ * (A * Aᴴ)⁻¹ := by
  have hM : ((A * Aᴴ)⁻¹)ᴴ = (A * Aᴴ)⁻¹ := (isHermitian_mul_conjTranspose_self A).inv
  have hR : A * (Aᴴ * (A * Aᴴ)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h)]
  refine (eq_moorePenroseInverse_of_penrose ?_ ?_ ?_ ?_).symm
  · rw [hR, Matrix.one_mul]
  · rw [Matrix.mul_assoc, hR, Matrix.mul_one]
  · rw [hR]
    exact isHermitian_one
  · simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hM,
      Matrix.mul_assoc]

/-- **Full column rank.** When `Aᴴ A` is invertible, the Moore–Penrose inverse of `A` is the left
inverse `(Aᴴ A)⁻¹ Aᴴ`. -/
theorem moorePenroseInverse_eq_inv_mul_conjTranspose {A : Matrix m n 𝕜} (h : IsUnit (Aᴴ * A)) :
    A.moorePenroseInverse = (Aᴴ * A)⁻¹ * Aᴴ := by
  have hM : ((Aᴴ * A)⁻¹)ᴴ = (Aᴴ * A)⁻¹ := (isHermitian_conjTranspose_mul_self A).inv
  have hL : (Aᴴ * A)⁻¹ * Aᴴ * A = 1 := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp h)]
  refine (eq_moorePenroseInverse_of_penrose ?_ ?_ ?_ ?_).symm
  · rw [Matrix.mul_assoc, hL, Matrix.mul_one]
  · rw [hL, Matrix.one_mul]
  · simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hM,
      Matrix.mul_assoc]
  · rw [hL]
    exact isHermitian_one

open scoped Matrix.Norms.Frobenius in
/-- When `A Aᴴ` is invertible, the squared Frobenius norm of the Moore–Penrose inverse of `A` is
the trace of `(A Aᴴ)⁻¹`. -/
theorem frobenius_norm_moorePenroseInverse_sq {A : Matrix m n 𝕜} (h : IsUnit (A * Aᴴ)) :
    ‖A.moorePenroseInverse‖ ^ 2 = RCLike.re (A * Aᴴ)⁻¹.trace := by
  have hM : ((A * Aᴴ)⁻¹)ᴴ = (A * Aᴴ)⁻¹ := (isHermitian_mul_conjTranspose_self A).inv
  rw [moorePenroseInverse_eq_conjTranspose_mul_inv h, ← re_trace_conjTranspose_mul_self,
    conjTranspose_mul, conjTranspose_conjTranspose, hM, Matrix.mul_assoc, ← Matrix.mul_assoc A,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h), Matrix.mul_one]

end Matrix
