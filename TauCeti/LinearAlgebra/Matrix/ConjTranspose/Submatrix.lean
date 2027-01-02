/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Relabelling the Gram equation

The Gram equation `Xᴴ * G * X = B` says that `X` represents the form with Gram matrix `B` in the
form with Gram matrix `G`. It is unchanged by relabelling the two bases.

Restricting the symmetrization `ψ + n ψᴴ` of a square matrix to the rows `e` and the columns `f`
gives `ψ.submatrix e f + n (ψ.submatrix f e)ᴴ`: the second term restricts `ψ` to the rows `f` and
the columns `e`.

## Main results

* `Matrix.conjTranspose_submatrix_mul_mul_submatrix_eq_iff`: relabelling the rows of `X` along `e`
  and its columns along `f` relabels `G` along `e` and `B` along `f`.
* `Matrix.submatrix_mul_submatrix_mul_conjTranspose`: selecting the rows of `A` along any map `g`,
  and relabelling the columns of `A` and both sides of `M` along an equivalence `f`, restricts both
  the rows and the columns of the congruence `A M Aᴴ` along `g`.
* `Matrix.submatrix_add_zsmul_conjTranspose`: restricting the symmetrization `ψ + n ψᴴ`.
-/

public section

namespace Matrix

/-- Relabelling the rows of `X` along `e` and its columns along `f` relabels both sides of the Gram
equation `Xᴴ * G * X = B`. -/
theorem conjTranspose_submatrix_mul_mul_submatrix_eq_iff {m m' n n' R : Type*} [Fintype m]
    [Fintype m'] [AddCommMonoid R] [Mul R] [Star R] (X : Matrix m n R) (G : Matrix m m R)
    (B : Matrix n n R) (e : m' ≃ m) (f : n' ≃ n) :
    (X.submatrix e f)ᴴ * G.submatrix e e * X.submatrix e f = B.submatrix f f ↔
      Xᴴ * G * X = B := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    (submatrix_injective f.surjective f.surjective).eq_iff]

/-- Selecting the rows of `A` along any map `g`, and relabelling the columns of `A` and both sides
of `M` along an equivalence `f`, restricts both the rows and the columns of `A M Aᴴ` along `g`:
`A.submatrix g f * M.submatrix f f * (A.submatrix g f)ᴴ = (A * M * Aᴴ).submatrix g g`. The map `g`
may repeat or omit indices. -/
theorem submatrix_mul_submatrix_mul_conjTranspose {ι ι' κ κ' R : Type*} [Fintype ι] [Fintype ι']
    [AddCommMonoid R] [Mul R] [Star R] (A : Matrix κ ι R) (M : Matrix ι ι R) (g : κ' → κ)
    (f : ι' ≃ ι) :
    A.submatrix g f * M.submatrix f f * (A.submatrix g f)ᴴ = (A * M * Aᴴ).submatrix g g := by
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

/-- Restricting the symmetrization of `ψ` to the rows `e` and the columns `f`:
`(ψ + n ψᴴ).submatrix e f = ψ.submatrix e f + n (ψ.submatrix f e)ᴴ`. The selectors may repeat or
omit indices. -/
theorem submatrix_add_zsmul_conjTranspose {l m o α : Type*} [AddGroup α] [Star α]
    (ψ : Matrix m m α) (n : ℤ) (e : l → m) (f : o → m) :
    (ψ + n • ψᴴ).submatrix e f = ψ.submatrix e f + n • (ψ.submatrix f e)ᴴ := by
  ext i j
  simp

end Matrix
