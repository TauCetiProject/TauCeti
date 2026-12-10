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

end Matrix
