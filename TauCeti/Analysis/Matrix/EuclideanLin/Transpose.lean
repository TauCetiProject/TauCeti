/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Moving a matrix across the inner product of Euclidean space

The linear map of a matrix `L` on Euclidean space has the adjoint given by the conjugate
transpose `Lᴴ` (`Matrix.toEuclideanLin_conjTranspose_eq_adjoint`), so `L` moves across the inner
product as `Lᴴ`: `⟪a, L u⟫ = ⟪Lᴴ a, u⟫`. For a real matrix `Lᴴ = Lᵀ`.

## Main results

* `Matrix.inner_toEuclideanLin_eq_inner_conjTranspose`: `⟪a, L u⟫ = ⟪Lᴴ a, u⟫`.
* `Matrix.inner_toEuclideanLin_eq_inner_transpose`: `⟪a, L u⟫ = ⟪Lᵀ a, u⟫` for a real matrix.
* `Matrix.adjoint_toEuclideanLin_eq_toEuclideanLin_transpose`: the adjoint of the map of a real
  matrix `L` is the map of `Lᵀ`.
* `Matrix.inner_toEuclideanLin_add`: `⟪x + y, A (x + y)⟫ = ⟪x, A x⟫ + ⟪(A + Aᵀ) x, y⟫ + ⟪y, A y⟫`
  for a real square matrix.
* `Matrix.norm_toEuclideanLin_sq_sub_norm_sq`: `‖L u‖² - ‖u‖² = re ⟪(Lᴴ * L - 1) u, u⟫`.
* `Matrix.norm_toEuclideanLin_piLpExtendByZero_sq_sub_norm_sq`: the same identity for a vector
  extended by zero along an embedding `f`, in terms of the submatrix of the columns in the range
  of `f`.
-/

public section

open scoped InnerProductSpace

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A matrix `L` moves across the inner product of Euclidean space as its conjugate transpose:
`⟪a, L u⟫ = ⟪Lᴴ a, u⟫`. -/
theorem inner_toEuclideanLin_eq_inner_conjTranspose (L : Matrix m n 𝕜)
    (a : EuclideanSpace 𝕜 m) (u : EuclideanSpace 𝕜 n) :
    ⟪a, L.toEuclideanLin u⟫_𝕜 = ⟪Lᴴ.toEuclideanLin a, u⟫_𝕜 := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

omit [DecidableEq m] in
/-- In the inner product with the image under `S * A * T`, move `S` to the first vector as its
conjugate transpose and apply `T` to the second vector. -/
theorem inner_toEuclideanLin_mul_mul {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (S : Matrix p m 𝕜) (A : Matrix m n 𝕜) (T : Matrix n q 𝕜)
    (u : EuclideanSpace 𝕜 q) (v : EuclideanSpace 𝕜 p) :
    ⟪v, (S * A * T).toEuclideanLin u⟫_𝕜 =
      ⟪Sᴴ.toEuclideanLin v, A.toEuclideanLin (T.toEuclideanLin u)⟫_𝕜 := by
  classical
  simp only [toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]
  exact S.inner_toEuclideanLin_eq_inner_conjTranspose _ _

/-- A real matrix `L` moves across the inner product of Euclidean space as its transpose:
`⟪a, L u⟫ = ⟪Lᵀ a, u⟫`. -/
theorem inner_toEuclideanLin_eq_inner_transpose (L : Matrix m n ℝ)
    (a : EuclideanSpace ℝ m) (u : EuclideanSpace ℝ n) :
    ⟪a, L.toEuclideanLin u⟫_ℝ = ⟪Lᵀ.toEuclideanLin a, u⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_inner_conjTranspose, conjTranspose_eq_transpose_of_trivial]

/-- The adjoint of the Euclidean map of a real matrix `L` is the map of its transpose `Lᵀ`. -/
@[simp]
theorem adjoint_toEuclideanLin_eq_toEuclideanLin_transpose (L : Matrix m n ℝ) :
    LinearMap.adjoint L.toEuclideanLin = Lᵀ.toEuclideanLin := by
  rw [← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]

/-- Expanding the real quadratic form `x ↦ ⟪x, A x⟫` at a sum `x + y` gives
`⟪x, A x⟫ + ⟪(A + Aᵀ) x, y⟫ + ⟪y, A y⟫`. -/
theorem inner_toEuclideanLin_add (A : Matrix n n ℝ) (x y : EuclideanSpace ℝ n) :
    ⟪x + y, A.toEuclideanLin (x + y)⟫_ℝ =
      ⟪x, A.toEuclideanLin x⟫_ℝ + ⟪(A + Aᵀ).toEuclideanLin x, y⟫_ℝ +
        ⟪y, A.toEuclideanLin y⟫_ℝ := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    inner_toEuclideanLin_eq_inner_transpose A x y, real_inner_comm (A.toEuclideanLin x) y,
    map_add, LinearMap.add_apply, inner_add_left]
  abel

omit [DecidableEq m] in
/-- The defect `‖L u‖² - ‖u‖²` of a matrix from an isometry is the quadratic form of
`Lᴴ * L - 1` at `u`. -/
theorem norm_toEuclideanLin_sq_sub_norm_sq (L : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) :
    ‖L.toEuclideanLin u‖ ^ 2 - ‖u‖ ^ 2 = RCLike.re ⟪(Lᴴ * L - 1).toEuclideanLin u, u⟫_𝕜 := by
  classical
  have h := congrArg RCLike.re (L.inner_toEuclideanLin_toEuclideanLin 1 u)
  simp only [toLpLin_one, LinearMap.id_apply, Matrix.mul_one, inner_self_eq_norm_sq] at h
  rw [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub, toLpLin_one,
    LinearMap.id_apply, inner_self_eq_norm_sq, h, inner_re_symm]

omit [DecidableEq m] in
/-- At the extension by zero of `z` along an embedding `f`, the defect `‖L u‖² - ‖u‖²` is the
quadratic form of `L_fᴴ * L_f - 1` at `z`, where `L_f` is the submatrix of the columns `f i`
of `L`. -/
theorem norm_toEuclideanLin_piLpExtendByZero_sq_sub_norm_sq {ι : Type*} [Fintype ι]
    [DecidableEq ι] (L : Matrix m n 𝕜) (f : ι ↪ n) (z : EuclideanSpace 𝕜 ι) :
    ‖L.toEuclideanLin (LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f z)‖ ^ 2 -
        ‖LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 f z‖ ^ 2 =
      RCLike.re ⟪((L.submatrix id f)ᴴ * L.submatrix id f - 1).toEuclideanLin z, z⟫_𝕜 := by
  rw [norm_toEuclideanLin_sq_sub_norm_sq, inner_toEuclideanLin_piLpExtendByZero,
    submatrix_conjTranspose_mul_self_sub_one]

end Matrix
