/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.Analysis.Matrix.EuclideanLin.Projection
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
* `Matrix.moorePenroseInverse_moorePenroseInverse`, `Matrix.moorePenroseInverse_conjTranspose`
  and `Matrix.moorePenroseInverse_eq_inv`: it is involutive, commutes with the conjugate
  transpose, and is the inverse of an invertible square matrix.
* `Matrix.moorePenroseInverse_conjTranspose_mul_self_mul_conjTranspose`: `A⁺ = (Aᴴ A)⁺ Aᴴ`.
* `Matrix.rank_mul_eq_left_of_mul_mul_eq_self`,
  `Matrix.isStarProjection_mul_of_mul_mul_eq_self`: for an inner inverse `D` of `A`
  (`A D A = A`), the product `A D` has the rank of `A`, and it is a star projection when it is
  self-adjoint.
* `Matrix.isStarProjection_mul_moorePenroseInverse`, `Matrix.rank_mul_moorePenroseInverse`: `A A⁺`
  is a star projection, and it has the rank of `A`.
* `Matrix.mul_moorePenroseInverse_eq_rangeProj`: `A A⁺` is the orthogonal projector onto the
  column space of `A`.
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

section InnerInverse

variable {R : Type*} {m n : Type*} [Fintype m] [Fintype n]

/-- If `D` is an inner inverse of `A` (`A D A = A`), then `A D` has the rank of `A`. -/
theorem rank_mul_eq_left_of_mul_mul_eq_self [CommSemiring R] [StrongRankCondition R]
    {A : Matrix m n R} {D : Matrix n m R} (h : A * D * A = A) : (A * D).rank = A.rank := by
  refine (rank_mul_le_left _ _).antisymm ?_
  conv_lhs => rw [← h]
  exact rank_mul_le_left _ _

/-- If `D` is an inner inverse of `A` (`A D A = A`) and `A D` is self-adjoint, then `A D` is a
star projection. -/
theorem isStarProjection_mul_of_mul_mul_eq_self [Semiring R] [StarRing R] {A : Matrix m n R}
    {D : Matrix n m R} (h : A * D * A = A) (hAD : IsSelfAdjoint (A * D)) :
    IsStarProjection (A * D) where
  isIdempotentElem := by rw [IsIdempotentElem, ← Matrix.mul_assoc, h]
  isSelfAdjoint := hAD

end InnerInverse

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
  toEuclideanLin.injective <| by simp

/-- The Moore–Penrose inverse is involutive: `(A⁺)⁺ = A`. -/
@[simp]
theorem moorePenroseInverse_moorePenroseInverse (A : Matrix m n 𝕜) :
    A.moorePenroseInverse.moorePenroseInverse = A :=
  toEuclideanLin.injective <| by simp

/-- The Moore–Penrose inverse commutes with the conjugate transpose: `(Aᴴ)⁺ = (A⁺)ᴴ`. -/
@[simp]
theorem moorePenroseInverse_conjTranspose (A : Matrix m n 𝕜) :
    Aᴴ.moorePenroseInverse = A.moorePenroseInverseᴴ :=
  toEuclideanLin.injective <| by
    simp [toEuclideanLin_conjTranspose_eq_adjoint]

/-- The Moore–Penrose inverse of an invertible square matrix is its inverse. -/
theorem moorePenroseInverse_eq_inv {A : Matrix n n 𝕜} (h : IsUnit A) :
    A.moorePenroseInverse = A⁻¹ := by
  have hdet := (isUnit_iff_isUnit_det A).mp h
  refine toEuclideanLin.injective ?_
  rw [toEuclideanLin_moorePenroseInverse]
  exact LinearEquiv.moorePenroseInverse_eq_symm
    (.ofLinearMap (toEuclideanLin A) (toEuclideanLin A⁻¹)
      (by rw [← toLpLin_mul_same, mul_nonsing_inv A hdet, toLpLin_one])
      (by rw [← toLpLin_mul_same, nonsing_inv_mul A hdet, toLpLin_one]))

/-- The Moore–Penrose inverse of `A` is `(Aᴴ A)⁺ Aᴴ`, with the Moore–Penrose inverse of the
positive semidefinite square matrix `Aᴴ A`. -/
theorem moorePenroseInverse_conjTranspose_mul_self_mul_conjTranspose (A : Matrix m n 𝕜) :
    (Aᴴ * A).moorePenroseInverse * Aᴴ = A.moorePenroseInverse := by
  have hA : A.moorePenroseInverseᴴ * (Aᴴ * A) = A := by
    rw [← Matrix.mul_assoc, ← conjTranspose_mul, (isHermitian_mul_moorePenroseInverse A).eq,
      mul_moorePenroseInverse_mul_self]
  have h₁ := mul_moorePenroseInverse_mul_self (Aᴴ * A)
  have h₂ := moorePenroseInverse_mul_self_mul (Aᴴ * A)
  have h₄ := isHermitian_moorePenroseInverse_mul (Aᴴ * A)
  have hP : (Aᴴ * A).moorePenroseInverseᴴ = (Aᴴ * A).moorePenroseInverse := by
    rw [← moorePenroseInverse_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  generalize (Aᴴ * A).moorePenroseInverse = P at h₁ h₂ h₄ hP ⊢
  refine eq_moorePenroseInverse_of_penrose ?_ ?_ ?_ ?_
  · calc A * (P * Aᴴ) * A = A.moorePenroseInverseᴴ * (Aᴴ * A) * (P * Aᴴ) * A := by rw [hA]
      _ = A.moorePenroseInverseᴴ * (Aᴴ * A * P * (Aᴴ * A)) := by simp only [Matrix.mul_assoc]
      _ = A := by rw [h₁, hA]
  · calc P * Aᴴ * A * (P * Aᴴ) = P * (Aᴴ * A) * P * Aᴴ := by simp only [Matrix.mul_assoc]
      _ = P * Aᴴ := by rw [h₂]
  · simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hP, Matrix.mul_assoc]
  · simpa only [Matrix.mul_assoc] using h₄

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

/-- `A A⁺` is a star projection: it is Hermitian and idempotent. -/
theorem isStarProjection_mul_moorePenroseInverse (A : Matrix m n 𝕜) :
    IsStarProjection (A * A.moorePenroseInverse) :=
  isStarProjection_mul_of_mul_mul_eq_self (mul_moorePenroseInverse_mul_self A)
    (isHermitian_mul_moorePenroseInverse A).isSelfAdjoint

/-- The projection `A A⁺` has the rank of `A`. -/
@[simp]
theorem rank_mul_moorePenroseInverse (A : Matrix m n 𝕜) :
    (A * A.moorePenroseInverse).rank = A.rank :=
  rank_mul_eq_left_of_mul_mul_eq_self (mul_moorePenroseInverse_mul_self A)

/-- `A A⁺` is the orthogonal projector `rangeProj A` onto the column space of `A`. -/
theorem mul_moorePenroseInverse_eq_rangeProj (A : Matrix m n 𝕜) :
    A * A.moorePenroseInverse = rangeProj A := by
  obtain ⟨M, hM⟩ := exists_rangeProj_eq_mul A
  -- `P = rangeProj A` and `Q = A A⁺` satisfy `P Q = Q` and `Q P = P`; with `Pᴴ = P` and
  -- `Qᴴ = Q` the second equation gives `P Q = P`.
  have hPQ : rangeProj A * (A * A.moorePenroseInverse) = A * A.moorePenroseInverse := by
    rw [← Matrix.mul_assoc, rangeProj_mul_self]
  have hQP : A * A.moorePenroseInverse * rangeProj A = rangeProj A := by
    rw [hM, ← Matrix.mul_assoc, mul_moorePenroseInverse_mul_self]
  have h := congrArg conjTranspose hQP
  rw [conjTranspose_mul, conjTranspose_rangeProj,
    (isHermitian_mul_moorePenroseInverse A).eq] at h
  rw [← hPQ, h]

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
