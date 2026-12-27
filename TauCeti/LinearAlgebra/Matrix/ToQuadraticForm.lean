/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
import TauCeti.Data.Matrix.Block
import TauCeti.LinearAlgebra.QuadraticForm.Isometry

/-!
# Basic rules for the quadratic form of a matrix

Elementary rules for Mathlib's `Matrix.toQuadraticForm'` — evaluation, the polar form for a
symmetric matrix, its behaviour under scaling, addition, negation, transposition and on diagonal
matrices — together with the isometries of the attached forms induced by congruence, block
diagonals and reindexing. They are kept apart from the signature theory so that consumers needing
only these rules do not import it.

## Main definitions

* `Matrix.isometryEquivCongr`: congruence by a matrix with unit determinant is an isometry.
* `Matrix.isometryEquivFromBlocks`: a block-diagonal matrix gives the product of the forms.
* `Matrix.isometryEquivReindex`: reindexing transports the coordinates of the form.
* `Matrix.isometryEquivFromBlocksOfMulEq`: if `A` is symmetric and `A U = B`, the coordinate
  change `(u, v) ↦ (u + U v, v)` is an isometry from the form of `[[A, B], [Bᵀ, D]]` onto the
  product of the forms of `A` and of `D - Bᵀ U`.

## Main results

* `Matrix.toQuadraticForm'_apply`: the form evaluated at a vector is `x ⬝ᵥ A *ᵥ x`.
* `Matrix.toQuadraticForm'_apply_eq_sum_sum`: the same as the double sum `∑ᵢⱼ Aᵢⱼ xᵢ xⱼ`.
* `Matrix.IsSymm.polar_toQuadraticForm'`: the polar form of the form of a symmetric matrix `A` is
  `(x, y) ↦ 2 * (x ⬝ᵥ A *ᵥ y)`.
* `Matrix.toQuadraticForm'_smul`: scaling a matrix scales its quadratic form.
* `Matrix.toQuadraticForm'_add`: the quadratic form is additive in the matrix.
* `Matrix.toQuadraticForm'_transpose`: a matrix and its transpose carry the same form.
* `Matrix.toQuadraticForm'_add_transpose`: the form of `A + Aᵀ` is twice the form of `A`.
* `Matrix.toQuadraticForm'_single`: the form at a standard basis vector is the diagonal entry.
* `Matrix.toQuadraticForm'_diagonal`: a diagonal matrix gives a weighted sum of squares.
* `Matrix.isometryEquivCongr_apply`, `Matrix.isometryEquivFromBlocks_apply`,
  `Matrix.isometryEquivFromBlocksOfMulEq_apply`,
  `Matrix.isometryEquivFromBlocksOfMulEq_symm_apply`: the coordinate rules of these isometries.
-/

public section

open QuadraticMap

namespace Matrix

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-- The quadratic form attached to a matrix, evaluated at a vector. -/
theorem toQuadraticForm'_apply (A : Matrix ι ι R) (x : ι → R) :
    A.toQuadraticForm' x = x ⬝ᵥ A *ᵥ x := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- The quadratic form attached to a matrix, evaluated at a vector, as the double sum
`∑ᵢⱼ Aᵢⱼ xᵢ xⱼ`. -/
theorem toQuadraticForm'_apply_eq_sum_sum (A : Matrix ι ι R) (x : ι → R) :
    A.toQuadraticForm' x = ∑ i, ∑ j, A i j * (x i * x j) := by
  simp only [toQuadraticForm'_apply, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The polar form of the quadratic form `x ↦ xᵀ A x` of a symmetric matrix `A` is twice the
bilinear form `(x, y) ↦ xᵀ A y`. -/
theorem IsSymm.polar_toQuadraticForm' {A : Matrix ι ι R} (hA : A.IsSymm) (x y : ι → R) :
    polar A.toQuadraticForm' x y = 2 * (x ⬝ᵥ A *ᵥ y) := by
  rw [toQuadraticForm', LinearMap.BilinMap.polar_toQuadraticMap, toLinearMap₂'_apply',
    toLinearMap₂'_apply', hA.dotProduct_mulVec_comm (x := y), two_mul]

/-- Scaling a matrix scales its quadratic form. -/
@[simp]
theorem toQuadraticForm'_smul (c : R) (A : Matrix ι ι R) :
    (c • A).toQuadraticForm' = c • A.toQuadraticForm' := by
  simp [Matrix.toQuadraticForm']

/-- The quadratic form of a sum of matrices is the sum of their quadratic forms. -/
@[simp]
theorem toQuadraticForm'_add (A B : Matrix ι ι R) :
    (A + B).toQuadraticForm' = A.toQuadraticForm' + B.toQuadraticForm' := by
  simp [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_add]

/-- A matrix and its transpose carry the same quadratic form. -/
@[simp]
theorem toQuadraticForm'_transpose (A : Matrix ι ι R) :
    (Aᵀ).toQuadraticForm' = A.toQuadraticForm' := by
  ext x
  rw [toQuadraticForm'_apply, toQuadraticForm'_apply, dotProduct_transpose_mulVec]

/-- The quadratic form of `A + Aᵀ` is twice the quadratic form of `A`. -/
theorem toQuadraticForm'_add_transpose (A : Matrix ι ι R) :
    (A + Aᵀ).toQuadraticForm' = (2 : R) • A.toQuadraticForm' := by
  rw [toQuadraticForm'_add, toQuadraticForm'_transpose, two_smul]

/-- The quadratic form of `-A` is the negative of the quadratic form of `A`. -/
@[simp]
theorem toQuadraticForm'_neg (A : Matrix ι ι R) :
    (-A).toQuadraticForm' = -A.toQuadraticForm' := by
  ext x
  simp [toQuadraticForm'_apply, neg_mulVec]

/-- The quadratic form of a matrix at a standard basis vector is the corresponding diagonal
entry. -/
@[simp]
theorem toQuadraticForm'_single (A : Matrix ι ι R) (i : ι) :
    A.toQuadraticForm' (Pi.single i 1) = A i i := by
  simp [toQuadraticForm'_apply]

/-- The quadratic form of a diagonal matrix is the corresponding weighted sum of squares. -/
theorem toQuadraticForm'_diagonal (d : ι → R) :
    (diagonal d).toQuadraticForm' = weightedSumSquares R d := by
  ext x
  simp only [toQuadraticForm'_apply, weightedSumSquares_apply, dotProduct, mulVec_diagonal,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Congruence by a matrix with unit determinant is an isometry of the attached quadratic
forms. -/
noncomputable def isometryEquivCongr {P : Matrix ι ι R} (hP : IsUnit P.det) (A : Matrix ι ι R) :
    (P * A * Pᵀ).toQuadraticForm'.IsometryEquiv A.toQuadraticForm' where
  toLinearEquiv := Pᵀ.toLinearEquiv (Pi.basisFun R ι) (by rwa [det_transpose])
  map_app' x := by
    simp [toQuadraticForm'_apply, toLin_eq_toLin', ← mulVec_mulVec, dotProduct_mulVec,
      mulVec_transpose]

/-- The isometry `Matrix.isometryEquivCongr` sends `x` to `Pᵀ x`. -/
@[simp]
theorem isometryEquivCongr_apply {P : Matrix ι ι R} (hP : IsUnit P.det) (A : Matrix ι ι R)
    (x : ι → R) : isometryEquivCongr hP A x = Pᵀ *ᵥ x := by
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  simp [isometryEquivCongr, toLin_eq_toLin', mulVec_transpose]

/-- Splitting the coordinates of a block-diagonal matrix is an isometry onto the orthogonal
product of the quadratic forms of the two blocks. -/
def isometryEquivFromBlocks (A : Matrix ι ι R) (B : Matrix κ κ R) :
    (fromBlocks A 0 0 B).toQuadraticForm'.IsometryEquiv
      (A.toQuadraticForm'.prod B.toQuadraticForm') where
  toLinearEquiv := LinearEquiv.sumArrowLequivProdArrow ι κ R R
  map_app' x := by
    obtain ⟨u, v, rfl⟩ : ∃ u v, Sum.elim u v = x := ⟨_, _, Sum.elim_comp_inl_inr x⟩
    have huv : LinearEquiv.sumArrowLequivProdArrow ι κ R R (Sum.elim u v) = (u, v) := by
      ext <;> simp
    simp [toQuadraticForm'_apply, huv, fromBlocks_mulVec, sumElim_dotProduct_sumElim]

/-- The isometry `Matrix.isometryEquivFromBlocks` sends `x` to `(x ∘ Sum.inl, x ∘ Sum.inr)`. -/
@[simp]
theorem isometryEquivFromBlocks_apply (A : Matrix ι ι R) (B : Matrix κ κ R) (x : ι ⊕ κ → R) :
    isometryEquivFromBlocks A B x = (x ∘ Sum.inl, x ∘ Sum.inr) := by
  rw [← QuadraticMap.IsometryEquiv.coe_toLinearEquiv]
  ext <;> simp [isometryEquivFromBlocks]

/-- Reindexing the rows and columns of a matrix along the same equivalence only transports the
coordinates of its quadratic form. -/
def isometryEquivReindex (e : ι ≃ κ) (A : Matrix ι ι R) :
    (reindex e e A).toQuadraticForm'.IsometryEquiv A.toQuadraticForm' where
  toLinearEquiv := LinearEquiv.funCongrLeft R R e
  map_app' x := by
    have hx : LinearEquiv.funCongrLeft R R e x = x ∘ e := funext fun _ => by simp
    simp [toQuadraticForm'_apply, hx, submatrix_mulVec_equiv]

section SchurComplement

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- If `A` is symmetric and `A U = B`, then the coordinate change `(u, v) ↦ (u + U v, v)` is an
isometry from the quadratic form of `[[A, B], [Bᵀ, D]]` onto the product of the quadratic forms
of `A` and of `D - Bᵀ U`. -/
noncomputable def isometryEquivFromBlocksOfMulEq (A : Matrix m m R) {B : Matrix m n R}
    (D : Matrix n n R) {U : Matrix m n R} (hA : Aᵀ = A) (hU : A * U = B) :
    (fromBlocks A B Bᵀ D).toQuadraticForm'.IsometryEquiv
      (A.toQuadraticForm'.prod (D - Bᵀ * U).toQuadraticForm') :=
  (IsometryEquiv.ofEq (by rw [fromBlocks_eq_mul_mul_transpose A D hA hU])).trans
    ((isometryEquivCongr (P := fromBlocks 1 0 Uᵀ 1) (by simp [det_fromBlocks_zero₁₂])
      (fromBlocks A 0 0 (D - Bᵀ * U))).trans (isometryEquivFromBlocks A (D - Bᵀ * U)))

/-- The isometry `Matrix.isometryEquivFromBlocksOfMulEq` sends `x = (u, v)` to `(u + U v, v)`. -/
@[simp]
theorem isometryEquivFromBlocksOfMulEq_apply (A : Matrix m m R) {B : Matrix m n R}
    (D : Matrix n n R) {U : Matrix m n R} (hA : Aᵀ = A) (hU : A * U = B) (x : m ⊕ n → R) :
    isometryEquivFromBlocksOfMulEq A D hA hU x =
      (x ∘ Sum.inl + U *ᵥ (x ∘ Sum.inr), x ∘ Sum.inr) := by
  rw [isometryEquivFromBlocksOfMulEq, IsometryEquiv.trans_apply, IsometryEquiv.trans_apply,
    IsometryEquiv.ofEq_apply, isometryEquivCongr_apply, isometryEquivFromBlocks_apply]
  ext i <;> simp [fromBlocks_transpose, fromBlocks_mulVec]

/-- The inverse of `Matrix.isometryEquivFromBlocksOfMulEq` sends `(u, v)` to the vector with the
blocks `u - U v` and `v`. -/
@[simp]
theorem isometryEquivFromBlocksOfMulEq_symm_apply (A : Matrix m m R) {B : Matrix m n R}
    (D : Matrix n n R) {U : Matrix m n R} (hA : Aᵀ = A) (hU : A * U = B)
    (y : (m → R) × (n → R)) :
    (isometryEquivFromBlocksOfMulEq A D hA hU).symm y = Sum.elim (y.1 - U *ᵥ y.2) y.2 := by
  rw [IsometryEquiv.symm_apply_eq, isometryEquivFromBlocksOfMulEq_apply]
  ext <;> simp

end SchurComplement

end Matrix
