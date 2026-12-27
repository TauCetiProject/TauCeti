/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.StationaryIteration
public import TauCeti.LinearAlgebra.Matrix.Triangular.StrictPart
import TauCeti.LinearAlgebra.Matrix.Block
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# The Jacobi and the successive over-relaxation iterations

Write a square matrix `A` as `A = D + L + U`, with `D = diagonal A.diag` its diagonal part, `L`
its strictly lower triangular part and `U` its strictly upper triangular part (see
`Matrix.strictLowerPart` and `Matrix.strictUpperPart`). The classical iterative methods for the
linear system `A *ᵥ x = b` are stationary iterations `x (k + 1) = G *ᵥ x k + c` (see
`Matrix.stationaryIterate`) for the following iteration matrices:

* the Jacobi iteration, with `G = 1 - D⁻¹ * A` and `c = D⁻¹ *ᵥ b`;
* the successive over-relaxation (SOR) iteration with relaxation parameter `ω`, with
  `G = (D + ω • L)⁻¹ * ((1 - ω) • D - ω • U)` and `c = ω • ((D + ω • L)⁻¹ *ᵥ b)`. The value
  `ω = 1` gives the Gauss–Seidel iteration.

This file defines these iteration matrices and iterates over a commutative ring, and proves the
basic algebraic facts: when the diagonal entries of `A` are units, `D + ω • L` is invertible for
every `ω`, the SOR matrix has determinant `(1 - ω) ^ n`, and the fixed points of the Jacobi map,
and of the SOR map for `ω` a non-zero-divisor, are exactly the solutions of `A *ᵥ x = b`. Both
fixed-point statements are cases of `Matrix.isFixedPt_mulVec_add_nonsing_inv_mulVec_iff`. Over a
field, the hypotheses are that the diagonal entries are nonzero and that `ω ≠ 0`.

Matrix inverses are Mathlib's `Matrix.inv`, which is `0` for a singular matrix, so the results
that need an inverse assume that the diagonal entries of `A` are units.

## Main declarations

* `Matrix.jacobiMatrix A`, `Matrix.jacobiIterate A b x₀`: the Jacobi iteration matrix and the
  Jacobi iterates.
* `Matrix.isUnit_det_diagonal_diag`: `det D` is a unit when the diagonal entries of `A` are units.
* `Matrix.jacobiMatrix_apply`: the entries `1 i j - Ring.inverse (A i i) * A i j` of
  `jacobiMatrix A`.
* `Matrix.jacobiMatrix_eq_nonsing_inv_mul_sub`: `jacobiMatrix A = D⁻¹ * (D - A)` when `D` is
  invertible.
* `Matrix.isFixedPt_jacobiMatrix_iff`: the fixed points of the Jacobi map are the solutions of
  `A *ᵥ x = b`.
* `Matrix.jacobiMatrix_map`, `Matrix.sorMatrix_map`: a local ring homomorphism applied entrywise,
  such as the coercion of real to complex matrices, commutes with the iteration matrices.
* `Matrix.jacobiMatrix_eq_neg_inv_mul_strictLowerPart_add_inv_mul_strictUpperPart`: the Jacobi
  matrix is `-(D⁻¹ * L + D⁻¹ * U)` when the diagonal entries of `A` are units.
* `Matrix.sorMatrix A ω`, `Matrix.sorIterate A ω b x₀`: the SOR iteration matrix and the SOR
  iterates.
* `Matrix.diagonal_add_smul_strictLowerPart_eq`: `D + ω • L = ((1 - ω) • D - ω • U) + ω • A`.
* `Matrix.det_diagonal_add_smul_strictLowerPart`: `det (D + ω • L) = ∏ i, A i i`.
* `Matrix.isUnit_det_diagonal_add_smul_strictLowerPart`: `det (D + ω • L)` is a unit when the
  diagonal entries of `A` are units.
* `Matrix.isUnit_diagonal_add_smul_strictLowerPart_iff`: `D + ω • L` is invertible if and only if
  the diagonal entries of `A` are units.
* `Matrix.diagonal_add_strictLowerPart_mul_sorMatrix_one`: the Gauss–Seidel splitting
  `(D + L) * sorMatrix A 1 = -U`.
* `Matrix.sorMatrix_eq_one_sub_smul_nonsing_inv_mul`:
  `sorMatrix A ω = 1 - ω • ((D + ω • L)⁻¹ * A)`.
* `Matrix.det_sorMatrix`: `det (sorMatrix A ω) = (1 - ω) ^ n`.
* `Matrix.det_scalar_sub_sorMatrix`:
  `det (t - sorMatrix A ω) = det ((t + ω - 1) • 1 + ω • (t • (D⁻¹ * L) + D⁻¹ * U))`.
* `Matrix.isFixedPt_sorMatrix_iff`: the fixed points of the SOR map are the solutions of
  `A *ᵥ x = b`.
* `Matrix.strictLowerPart_jacobiMatrix`, `Matrix.strictUpperPart_jacobiMatrix`: the strictly
  triangular parts of the Jacobi matrix are `-(D⁻¹ * L)` and `-(D⁻¹ * U)`.
* `Matrix.sorMatrix_one_eq_inv_one_sub_strictLowerPart_mul`: the Gauss–Seidel matrix is
  `(1 - L')⁻¹ * U'` for the strictly triangular parts `L'` and `U'` of the Jacobi matrix.

## References

* Yousef Saad, *Iterative Methods for Sparse Linear Systems*, second edition, SIAM, 2003:
  the iterations (4.5), (4.8) and (4.12), pp. 106–107, with `E = -L` and `F = -U`.
-/

public section

open Finset

namespace Matrix

variable {ι R : Type*}

section Splitting

variable [LinearOrder ι] [Ring R]

/-- The two parts of the SOR splitting differ by `ω • A`:
`D + ω • L = ((1 - ω) • D - ω • U) + ω • A`, where `D`, `L` and `U` are the diagonal, the strictly
lower and the strictly upper triangular parts of `A`. -/
theorem diagonal_add_smul_strictLowerPart_eq (A : Matrix ι ι R) (ω : R) :
    diagonal A.diag + ω • strictLowerPart A =
      (1 - ω) • diagonal A.diag - ω • strictUpperPart A + ω • A := by
  calc diagonal A.diag + ω • strictLowerPart A
      = (1 - ω) • diagonal A.diag - ω • strictUpperPart A +
          ω • (diagonal A.diag + strictLowerPart A + strictUpperPart A) := by
        simp only [smul_add, sub_smul, one_smul]
        abel
    _ = _ := by rw [diagonal_diag_add_strictLowerPart_add_strictUpperPart]

end Splitting

variable [Fintype ι] [CommRing R]

section Jacobi

variable [DecidableEq ι]

/-- The Jacobi iteration matrix `1 - D⁻¹ * A` of a square matrix `A`, where `D = diagonal A.diag`
is the diagonal part of `A`. -/
noncomputable def jacobiMatrix (A : Matrix ι ι R) : Matrix ι ι R :=
  1 - (diagonal A.diag)⁻¹ * A

/-- The Jacobi iterates for the linear system `A *ᵥ x = b` from `x₀`: the stationary iterates of
`x ↦ jacobiMatrix A *ᵥ x + D⁻¹ *ᵥ b`, where `D = diagonal A.diag`. -/
noncomputable def jacobiIterate (A : Matrix ι ι R) (b x₀ : ι → R) : ℕ → ι → R :=
  stationaryIterate (jacobiMatrix A) ((diagonal A.diag)⁻¹ *ᵥ b) x₀

/-- The definition of `jacobiMatrix`. -/
theorem jacobiMatrix_def (A : Matrix ι ι R) : jacobiMatrix A = 1 - (diagonal A.diag)⁻¹ * A :=
  (rfl)

/-- The Jacobi iterates are the stationary iterates of the Jacobi map. -/
theorem jacobiIterate_def (A : Matrix ι ι R) (b x₀ : ι → R) :
    jacobiIterate A b x₀ = stationaryIterate (jacobiMatrix A) ((diagonal A.diag)⁻¹ *ᵥ b) x₀ :=
  (rfl)

/-- The Jacobi iteration starts at `x₀`. -/
@[simp]
theorem jacobiIterate_zero (A : Matrix ι ι R) (b x₀ : ι → R) : jacobiIterate A b x₀ 0 = x₀ :=
  stationaryIterate_zero _ _ _

/-- One step of the Jacobi iteration. -/
@[simp]
theorem jacobiIterate_succ (A : Matrix ι ι R) (b x₀ : ι → R) (k : ℕ) :
    jacobiIterate A b x₀ (k + 1) =
      jacobiMatrix A *ᵥ jacobiIterate A b x₀ k + (diagonal A.diag)⁻¹ *ᵥ b :=
  stationaryIterate_succ _ _ _ _

/-- The diagonal part `D = diagonal A.diag` of `A` has a unit determinant when the diagonal
entries of `A` are units. -/
theorem isUnit_det_diagonal_diag {A : Matrix ι ι R} (hA : ∀ i, IsUnit (A i i)) :
    IsUnit (diagonal A.diag).det := by
  simpa using IsUnit.prod_univ_iff.mpr hA

/-- The entries of the Jacobi iteration matrix, when the diagonal entries of `A` are units:
`jacobiMatrix A i j = 1 i j - Ring.inverse (A i i) * A i j`. In particular its diagonal entries
are `0`. -/
theorem jacobiMatrix_apply {A : Matrix ι ι R} (hA : ∀ i, IsUnit (A i i)) (i j : ι) :
    jacobiMatrix A i j = (1 : Matrix ι ι R) i j - Ring.inverse (A i i) * A i j := by
  have hij := congrFun₂ (mul_nonsing_inv_cancel_left _ A (isUnit_det_diagonal_diag hA)) i j
  rw [diagonal_mul, diag_apply] at hij
  rw [jacobiMatrix, Matrix.sub_apply, ← hij, Ring.inverse_mul_cancel_left _ _ (hA i)]

/-- The Jacobi splitting: `D * jacobiMatrix A = D - A`, where `D = diagonal A.diag`, when the
diagonal entries of `A` are units. -/
theorem diagonal_diag_mul_jacobiMatrix {A : Matrix ι ι R} (hA : ∀ i, IsUnit (A i i)) :
    diagonal A.diag * jacobiMatrix A = diagonal A.diag - A := by
  rw [jacobiMatrix, Matrix.mul_sub, Matrix.mul_one,
    mul_nonsing_inv_cancel_left _ _ (isUnit_det_diagonal_diag hA)]

/-- The Jacobi matrix is the iteration matrix `D⁻¹ * (D - A)` of the Jacobi splitting
`A = D - (D - A)`, where `D = diagonal A.diag`, when `D` is invertible. -/
theorem jacobiMatrix_eq_nonsing_inv_mul_sub {A : Matrix ι ι R} (hD : IsUnit (diagonal A.diag)) :
    jacobiMatrix A = (diagonal A.diag)⁻¹ * (diagonal A.diag - A) := by
  rw [jacobiMatrix_def, inv_mul_eq_one_sub_inv_mul (sub_sub_cancel _ A).symm hD, sub_sub_cancel]

/-- A local ring homomorphism applied entrywise commutes with the Jacobi matrix. For instance,
the Jacobi matrix of a real matrix, viewed as a complex matrix, is the Jacobi matrix of the
complex matrix. -/
@[simp]
theorem jacobiMatrix_map {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    [IsLocalHom f] (A : Matrix ι ι R) : (jacobiMatrix A).map f = jacobiMatrix (A.map f) := by
  rw [jacobiMatrix_def, jacobiMatrix_def, Matrix.map_sub _ (map_sub f),
    Matrix.map_one _ (map_zero f) (map_one f), Matrix.map_mul, map_nonsing_inv,
    diagonal_map (map_zero f), diag_map, Function.comp_def]

/-- If the diagonal entries of `A` are units, the fixed points of the Jacobi map
`x ↦ jacobiMatrix A *ᵥ x + D⁻¹ *ᵥ b` are exactly the solutions of `A *ᵥ x = b`. -/
theorem isFixedPt_jacobiMatrix_iff {A : Matrix ι ι R} (hA : ∀ i, IsUnit (A i i))
    (b x : ι → R) :
    Function.IsFixedPt (jacobiMatrix A *ᵥ · + (diagonal A.diag)⁻¹ *ᵥ b) x ↔ A *ᵥ x = b :=
  isFixedPt_mulVec_add_nonsing_inv_mulVec_iff (isUnit_det_diagonal_diag hA)
    (diagonal_diag_mul_jacobiMatrix hA) b x

end Jacobi

section OrderedField

variable {K : Type*} [DecidableEq ι] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] {A M : Matrix ι ι K}

/-- The Jacobi matrix of a matrix with positive diagonal and nonpositive off-diagonal entries is
entrywise nonnegative. -/
theorem jacobiMatrix_nonneg (hd : ∀ i, 0 < M i i) (hM : ∀ i j, i ≠ j → M i j ≤ 0) (i j : ι) :
    0 ≤ jacobiMatrix M i j := by
  rw [jacobiMatrix_apply (fun i ↦ (hd i).ne'.isUnit), Ring.inverse_eq_inv']
  rcases eq_or_ne i j with rfl | hij
  · rw [one_apply_eq, inv_mul_cancel₀ (hd i).ne', sub_self]
  · rw [one_apply_ne hij, zero_sub, ← mul_neg]
    exact mul_nonneg (inv_nonneg.2 (hd i).le) (neg_nonneg.2 (hM i j hij))

/-- If `M` dominates `A` entrywise, `A` has positive diagonal and `M` has nonpositive off-diagonal
entries, then the Jacobi matrix of `M` is entrywise at most that of `A`. -/
theorem jacobiMatrix_le_jacobiMatrix (hd : ∀ i, 0 < A i i) (hAM : ∀ i j, A i j ≤ M i j)
    (hM : ∀ i j, i ≠ j → M i j ≤ 0) (i j : ι) : jacobiMatrix M i j ≤ jacobiMatrix A i j := by
  have hdM (i : ι) : 0 < M i i := (hd i).trans_le (hAM i i)
  rw [jacobiMatrix_apply (fun i ↦ (hdM i).ne'.isUnit),
    jacobiMatrix_apply (fun i ↦ (hd i).ne'.isUnit), Ring.inverse_eq_inv']
  rcases eq_or_ne i j with rfl | hij
  · rw [one_apply_eq, inv_mul_cancel₀ (hdM i).ne', inv_mul_cancel₀ (hd i).ne']
  · rw [one_apply_ne hij, zero_sub, zero_sub, ← mul_neg, ← mul_neg]
    exact mul_le_mul (inv_anti₀ (hd i) (hAM i i)) (neg_le_neg (hAM i j))
      (neg_nonneg.2 (hM i j hij)) (inv_nonneg.2 (hd i).le)

end OrderedField

section SOR

variable [LT ι] [DecidableLT ι] [DecidableEq ι]

/-- The SOR iteration matrix `(D + ω • L)⁻¹ * ((1 - ω) • D - ω • U)` of a square matrix `A` with
relaxation parameter `ω`, where `D`, `L` and `U` are the diagonal, the strictly lower and the
strictly upper triangular parts of `A`. The value `ω = 1` gives the Gauss–Seidel matrix. The order
on the indices is meant to be linear, so that `A = D + L + U`. -/
noncomputable def sorMatrix (A : Matrix ι ι R) (ω : R) : Matrix ι ι R :=
  (diagonal A.diag + ω • strictLowerPart A)⁻¹ *
    ((1 - ω) • diagonal A.diag - ω • strictUpperPart A)

/-- The SOR iterates for the linear system `A *ᵥ x = b` with relaxation parameter `ω` from `x₀`:
the stationary iterates of `x ↦ sorMatrix A ω *ᵥ x + ω • ((D + ω • L)⁻¹ *ᵥ b)`. When `D + ω • L`
is invertible, the step solves `(D + ω • L) *ᵥ x (k + 1) = ((1 - ω) • D - ω • U) *ᵥ x k + ω • b`
for `x (k + 1)`. -/
noncomputable def sorIterate (A : Matrix ι ι R) (ω : R) (b x₀ : ι → R) : ℕ → ι → R :=
  stationaryIterate (sorMatrix A ω) (ω • ((diagonal A.diag + ω • strictLowerPart A)⁻¹ *ᵥ b)) x₀

/-- The definition of `sorMatrix`. -/
theorem sorMatrix_def (A : Matrix ι ι R) (ω : R) :
    sorMatrix A ω = (diagonal A.diag + ω • strictLowerPart A)⁻¹ *
      ((1 - ω) • diagonal A.diag - ω • strictUpperPart A) :=
  (rfl)

/-- The SOR iterates are the stationary iterates of the SOR map. -/
theorem sorIterate_def (A : Matrix ι ι R) (ω : R) (b x₀ : ι → R) :
    sorIterate A ω b x₀ = stationaryIterate (sorMatrix A ω)
      (ω • ((diagonal A.diag + ω • strictLowerPart A)⁻¹ *ᵥ b)) x₀ :=
  (rfl)

/-- The SOR iteration starts at `x₀`. -/
@[simp]
theorem sorIterate_zero (A : Matrix ι ι R) (ω : R) (b x₀ : ι → R) :
    sorIterate A ω b x₀ 0 = x₀ :=
  stationaryIterate_zero _ _ _

/-- One step of the SOR iteration. -/
@[simp]
theorem sorIterate_succ (A : Matrix ι ι R) (ω : R) (b x₀ : ι → R) (k : ℕ) :
    sorIterate A ω b x₀ (k + 1) = sorMatrix A ω *ᵥ sorIterate A ω b x₀ k +
      ω • ((diagonal A.diag + ω • strictLowerPart A)⁻¹ *ᵥ b) :=
  stationaryIterate_succ _ _ _ _

/-- With relaxation parameter `ω = 0` the SOR matrix is the identity, when the diagonal entries of
`A` are units. Then the SOR map leaves every vector fixed. -/
theorem sorMatrix_zero {A : Matrix ι ι R} (hA : ∀ i, IsUnit (A i i)) : sorMatrix A 0 = 1 := by
  rw [sorMatrix]
  simpa using nonsing_inv_mul _ (isUnit_det_diagonal_diag hA)

/-- A local ring homomorphism applied entrywise commutes with the SOR matrix, the relaxation
parameter being mapped too. -/
@[simp]
theorem sorMatrix_map {S F : Type*} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    [IsLocalHom f] (A : Matrix ι ι R) (ω : R) :
    (sorMatrix A ω).map f = sorMatrix (A.map f) (f ω) := by
  rw [sorMatrix_def, sorMatrix_def, Matrix.map_mul, map_nonsing_inv]
  congr 2 <;> ext i j <;> by_cases h : i = j <;>
    simp [h, strictLowerPart_apply, strictUpperPart_apply, apply_ite f]

end SOR

section SORLinearOrder

variable [LinearOrder ι]

/-- When the diagonal entries of `A` are units, the Jacobi matrix is `-(D⁻¹ * L + D⁻¹ * U)`,
where `D`, `L` and `U` are the diagonal, the strictly lower and the strictly upper triangular
parts of `A`. -/
theorem jacobiMatrix_eq_neg_inv_mul_strictLowerPart_add_inv_mul_strictUpperPart
    {A : Matrix ι ι R} (hA : ∀ i, IsUnit (A i i)) :
    jacobiMatrix A = -((diagonal A.diag)⁻¹ * strictLowerPart A +
      (diagonal A.diag)⁻¹ * strictUpperPart A) := by
  have h : (diagonal A.diag)⁻¹ * (diagonal A.diag + strictLowerPart A + strictUpperPart A) =
      (diagonal A.diag)⁻¹ * A := by
    rw [diagonal_diag_add_strictLowerPart_add_strictUpperPart]
  rw [jacobiMatrix_def, ← h, Matrix.mul_add, Matrix.mul_add,
    nonsing_inv_mul _ (isUnit_det_diagonal_diag hA)]
  abel

/-- The determinant of `D + ω • L` is the product of the diagonal entries of `A`, where `D` and
`L` are the diagonal and the strictly lower triangular parts of `A`. -/
theorem det_diagonal_add_smul_strictLowerPart (A : Matrix ι ι R) (ω : R) :
    (diagonal A.diag + ω • strictLowerPart A).det = ∏ i, A i i := by
  rw [det_of_isLowerTriangular _ ((blockTriangular_diagonal _).add
    (BlockTriangular.smul (isLowerTriangular_strictLowerPart A) ω))]
  simp

/-- `D + ω • L` has a unit determinant when the diagonal entries of `A` are units, where `D` and
`L` are the diagonal and the strictly lower triangular parts of `A`. -/
theorem isUnit_det_diagonal_add_smul_strictLowerPart {A : Matrix ι ι R}
    (hA : ∀ i, IsUnit (A i i)) (ω : R) :
    IsUnit (diagonal A.diag + ω • strictLowerPart A).det := by
  rw [det_diagonal_add_smul_strictLowerPart]
  exact IsUnit.prod_univ_iff.mpr hA

/-- `D + ω • L` is invertible if and only if the diagonal entries of `A` are units, where `D` and
`L` are the diagonal and the strictly lower triangular parts of `A`. -/
theorem isUnit_diagonal_add_smul_strictLowerPart_iff {A : Matrix ι ι R} {ω : R} :
    IsUnit (diagonal A.diag + ω • strictLowerPart A) ↔ ∀ i, IsUnit (A i i) := by
  rw [isUnit_iff_isUnit_det, det_diagonal_add_smul_strictLowerPart, IsUnit.prod_univ_iff]

/-- The SOR splitting: `(D + ω • L) * sorMatrix A ω = (1 - ω) • D - ω • U` when the diagonal
entries of `A` are units. -/
theorem diagonal_add_smul_strictLowerPart_mul_sorMatrix {A : Matrix ι ι R}
    (hA : ∀ i, IsUnit (A i i)) (ω : R) :
    (diagonal A.diag + ω • strictLowerPart A) * sorMatrix A ω =
      (1 - ω) • diagonal A.diag - ω • strictUpperPart A := by
  rw [sorMatrix,
    mul_nonsing_inv_cancel_left _ _ (isUnit_det_diagonal_add_smul_strictLowerPart hA ω)]

/-- The Gauss–Seidel splitting: `(D + L) * sorMatrix A 1 = -U` when the diagonal entries of `A`
are units. -/
theorem diagonal_add_strictLowerPart_mul_sorMatrix_one {A : Matrix ι ι R}
    (hA : ∀ i, IsUnit (A i i)) :
    (diagonal A.diag + strictLowerPart A) * sorMatrix A 1 = -strictUpperPart A := by
  simpa using diagonal_add_smul_strictLowerPart_mul_sorMatrix hA 1

/-- The SOR matrix is `1 - ω • ((D + ω • L)⁻¹ * A)` when the diagonal entries of `A` are units,
where `D` and `L` are the diagonal and the strictly lower triangular parts of `A`. -/
theorem sorMatrix_eq_one_sub_smul_nonsing_inv_mul {A : Matrix ι ι R} (hA : ∀ i, IsUnit (A i i))
    (ω : R) :
    sorMatrix A ω = 1 - ω • ((diagonal A.diag + ω • strictLowerPart A)⁻¹ * A) := by
  have hN := isUnit_det_diagonal_add_smul_strictLowerPart hA ω
  rw [← nonsing_inv_mul_cancel_left _ (sorMatrix A ω) hN,
    diagonal_add_smul_strictLowerPart_mul_sorMatrix hA ω,
    eq_sub_of_add_eq (diagonal_add_smul_strictLowerPart_eq A ω).symm, Matrix.mul_sub,
    nonsing_inv_mul _ hN, Matrix.mul_smul]

/-- If the diagonal entries of `A` are units, the SOR matrix has determinant `(1 - ω) ^ n`, where
`n` is the size of `A`. -/
theorem det_sorMatrix {A : Matrix ι ι R} (hA : ∀ i, IsUnit (A i i)) (ω : R) :
    (sorMatrix A ω).det = (1 - ω) ^ Fintype.card ι := by
  -- The numerator `(1 - ω) • D - ω • U` is upper triangular with diagonal `(1 - ω) * A i i`.
  have hU : ((1 - ω) • diagonal A.diag - ω • strictUpperPart A).IsUpperTriangular :=
    (BlockTriangular.smul (blockTriangular_diagonal _) (1 - ω)).sub
      (BlockTriangular.smul (isUpperTriangular_strictUpperPart A) ω)
  have hN : ((1 - ω) • diagonal A.diag - ω • strictUpperPart A).det =
      (1 - ω) ^ Fintype.card ι * ∏ i, A i i := by
    simp [det_of_isUpperTriangular hU, prod_mul_distrib]
  rw [sorMatrix, det_mul, det_nonsing_inv, det_diagonal_add_smul_strictLowerPart, hN]
  -- Cancel the unit `∏ i, A i i`.
  rw [mul_comm _ (∏ i, A i i), Ring.inverse_mul_cancel_left _ _ (IsUnit.prod_univ_iff.mpr hA)]

/-- The determinant identity behind Young's relation: if the diagonal entries of `A` are units,
then `det (t - sorMatrix A ω) = det ((t + ω - 1) • 1 + ω • (t • (D⁻¹ * L) + D⁻¹ * U))`, where
`D`, `L` and `U` are the diagonal, the strictly lower and the strictly upper triangular parts of
`A`. -/
theorem det_scalar_sub_sorMatrix {A : Matrix ι ι R} (hA : ∀ i, IsUnit (A i i)) (ω t : R) :
    (scalar ι t - sorMatrix A ω).det =
      ((t + ω - 1) • 1 + ω • (t • ((diagonal A.diag)⁻¹ * strictLowerPart A) +
        (diagonal A.diag)⁻¹ * strictUpperPart A)).det := by
  have hDD : diagonal A.diag * (diagonal A.diag)⁻¹ = 1 :=
    mul_nonsing_inv _ (isUnit_det_diagonal_diag hA)
  -- Multiply `t - sorMatrix A ω` on the left by `D + ω • L` and factor out `D`.
  have hP : (diagonal A.diag + ω • strictLowerPart A) * (scalar ι t - sorMatrix A ω) =
      diagonal A.diag * ((t + ω - 1) • 1 + ω • (t • ((diagonal A.diag)⁻¹ * strictLowerPart A) +
        (diagonal A.diag)⁻¹ * strictUpperPart A)) := by
    rw [Matrix.mul_sub, diagonal_add_smul_strictLowerPart_mul_sorMatrix hA, scalar_apply,
      ← smul_one_eq_diagonal]
    simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, hDD,
      Matrix.one_mul]
    module
  have hdet := congrArg det hP
  rw [det_mul, det_mul, det_diagonal_add_smul_strictLowerPart, det_diagonal] at hdet
  -- Cancel the unit `∏ i, A i i`.
  exact (IsUnit.prod_univ_iff.mpr hA).mul_left_cancel hdet

/-- If the diagonal entries of `A` are units and `ω` is a non-zero-divisor, the fixed points of
the SOR map `x ↦ sorMatrix A ω *ᵥ x + ω • ((D + ω • L)⁻¹ *ᵥ b)` are exactly the solutions of
`A *ᵥ x = b`. -/
theorem isFixedPt_sorMatrix_iff {A : Matrix ι ι R} (hA : ∀ i, IsUnit (A i i)) {ω : R}
    (hω : ω ∈ nonZeroDivisors R) (b x : ι → R) :
    Function.IsFixedPt
        (sorMatrix A ω *ᵥ · + ω • ((diagonal A.diag + ω • strictLowerPart A)⁻¹ *ᵥ b)) x ↔
      A *ᵥ x = b := by
  have hω' : Function.Injective (ω • · : (ι → R) → ι → R) := fun u v h ↦
    funext fun i ↦ (mul_cancel_left_mem_nonZeroDivisors hω).mp (by simpa using congrFun h i)
  -- The splitting `M * sorMatrix A ω = M - ω • A` with `M = D + ω • L`.
  have hG : (diagonal A.diag + ω • strictLowerPart A) * sorMatrix A ω =
      diagonal A.diag + ω • strictLowerPart A - ω • A :=
    (diagonal_add_smul_strictLowerPart_mul_sorMatrix hA ω).trans
      (eq_sub_of_add_eq (diagonal_add_smul_strictLowerPart_eq A ω).symm)
  rw [← mulVec_smul, isFixedPt_mulVec_add_nonsing_inv_mulVec_iff
    (isUnit_det_diagonal_add_smul_strictLowerPart hA ω) hG, smul_mulVec, hω'.eq_iff]

/-- The strictly lower triangular part of the Jacobi matrix is `-(D⁻¹ * L)`, where `D` and `L` are
the diagonal and the strictly lower triangular parts of `A`. When a diagonal entry of `A` is not a
unit, both sides are `0`, as `D⁻¹ = 0` and `jacobiMatrix A = 1`. -/
theorem strictLowerPart_jacobiMatrix (A : Matrix ι ι R) :
    strictLowerPart (jacobiMatrix A) = -((diagonal A.diag)⁻¹ * strictLowerPart A) := by
  by_cases hA : ∀ i, IsUnit (A i i)
  · rw [jacobiMatrix_eq_neg_inv_mul_strictLowerPart_add_inv_mul_strictUpperPart hA, inv_diagonal]
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [diagonal_mul, h.not_gt]
    · simp [diagonal_mul]
    · simp [diagonal_mul, h, h.not_gt]
  · have hD : ¬ IsUnit (diagonal A.diag).det := by rwa [det_diagonal, IsUnit.prod_univ_iff]
    rw [jacobiMatrix_def, nonsing_inv_apply_not_isUnit _ hD]
    ext i j
    simp only [strictLowerPart_apply, Matrix.zero_mul, sub_zero, neg_zero, Matrix.zero_apply]
    split_ifs with h
    exacts [one_apply_ne h.ne', rfl]

/-- The strictly upper triangular part of the Jacobi matrix is `-(D⁻¹ * U)`, where `D` and `U` are
the diagonal and the strictly upper triangular parts of `A`. When a diagonal entry of `A` is not a
unit, both sides are `0`, as `D⁻¹ = 0` and `jacobiMatrix A = 1`. -/
theorem strictUpperPart_jacobiMatrix (A : Matrix ι ι R) :
    strictUpperPart (jacobiMatrix A) = -((diagonal A.diag)⁻¹ * strictUpperPart A) := by
  by_cases hA : ∀ i, IsUnit (A i i)
  · rw [jacobiMatrix_eq_neg_inv_mul_strictLowerPart_add_inv_mul_strictUpperPart hA, inv_diagonal]
    ext i j
    rcases lt_trichotomy i j with h | rfl | h
    · simp [diagonal_mul, h, h.not_gt]
    · simp [diagonal_mul]
    · simp [diagonal_mul, h.not_gt]
  · have hD : ¬ IsUnit (diagonal A.diag).det := by rwa [det_diagonal, IsUnit.prod_univ_iff]
    rw [jacobiMatrix_def, nonsing_inv_apply_not_isUnit _ hD]
    ext i j
    simp only [strictUpperPart_apply, Matrix.zero_mul, sub_zero, neg_zero, Matrix.zero_apply]
    split_ifs with h
    exacts [one_apply_ne h.ne, rfl]

/-- The Gauss–Seidel matrix is `(1 - L')⁻¹ * U'`, where `L'` and `U'` are the strictly lower and
upper triangular parts of the Jacobi matrix. When a diagonal entry of `A` is not a unit, both sides
are `0`. -/
theorem sorMatrix_one_eq_inv_one_sub_strictLowerPart_mul (A : Matrix ι ι R) :
    sorMatrix A 1 =
      (1 - strictLowerPart (jacobiMatrix A))⁻¹ * strictUpperPart (jacobiMatrix A) := by
  by_cases hA : ∀ i, IsUnit (A i i)
  · have hD : IsUnit (diagonal A.diag).det := isUnit_det_diagonal_diag hA
    -- `1 - L' = D⁻¹ * (D + L)`, so `(1 - L')⁻¹ = (D + L)⁻¹ * D`.
    have h1 : 1 - strictLowerPart (jacobiMatrix A) =
        (diagonal A.diag)⁻¹ * (diagonal A.diag + strictLowerPart A) := by
      rw [strictLowerPart_jacobiMatrix, Matrix.mul_add, nonsing_inv_mul _ hD, sub_neg_eq_add]
    rw [h1, mul_inv_rev, nonsing_inv_nonsing_inv _ hD, strictUpperPart_jacobiMatrix,
      Matrix.mul_neg, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hD, sorMatrix_def]
    simp
  · -- Both `D` and `D + L` are singular, so both sides vanish.
    have hDL : ¬ IsUnit (diagonal A.diag + (1 : R) • strictLowerPart A).det := by
      rwa [det_diagonal_add_smul_strictLowerPart, IsUnit.prod_univ_iff]
    have hD : ¬ IsUnit (diagonal A.diag).det := by rwa [det_diagonal, IsUnit.prod_univ_iff]
    rw [strictUpperPart_jacobiMatrix, nonsing_inv_apply_not_isUnit _ hD, sorMatrix_def,
      nonsing_inv_apply_not_isUnit _ hDL]
    simp

end SORLinearOrder

end Matrix
