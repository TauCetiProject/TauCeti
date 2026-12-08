/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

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
* `Matrix.norm_toEuclideanLin_sq_eq_re_inner`: `‖L u‖² = re ⟪(Lᴴ * L) u, u⟫`, the quadratic form
  of the Gram matrix.
* `Matrix.norm_toEuclideanLin_sq_sub_norm_sq`: `‖L u‖² - ‖u‖² = re ⟪(Lᴴ * L - 1) u, u⟫`.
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
omit [DecidableEq m] in
/-- The squared Euclidean norm of `L u` is the quadratic form of the Gram matrix `Lᴴ * L` at
`u`: `‖L u‖² = re ⟪(Lᴴ * L) u, u⟫`. -/
theorem norm_toEuclideanLin_sq_eq_re_inner (L : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) :
    ‖L.toEuclideanLin u‖ ^ 2 = RCLike.re ⟪(Lᴴ * L).toEuclideanLin u, u⟫_𝕜 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), inner_toEuclideanLin_eq_inner_conjTranspose,
    toLpLin_mul_same, LinearMap.comp_apply]

omit [DecidableEq m] in
/-- The defect `‖L u‖² - ‖u‖²` of a matrix from an isometry is the quadratic form of
`Lᴴ * L - 1` at `u`. -/
theorem norm_toEuclideanLin_sq_sub_norm_sq (L : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) :
    ‖L.toEuclideanLin u‖ ^ 2 - ‖u‖ ^ 2 = RCLike.re ⟪(Lᴴ * L - 1).toEuclideanLin u, u⟫_𝕜 := by
  rw [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub, ← norm_toEuclideanLin_sq_eq_re_inner,
    toLpLin_one, LinearMap.id_apply, inner_self_eq_norm_sq]

end Matrix
