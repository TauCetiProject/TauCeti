/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Hermitian
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Matrix.EuclideanLin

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
* `Matrix.norm_toEuclideanLin_sq_sub_norm_sq`: `‖L u‖² - ‖u‖² = re ⟪(Lᴴ * L - 1) u, u⟫`.
* `Matrix.isSelfAdjoint_toEuclideanCLM_iff`: `toEuclideanCLM M` is self-adjoint iff `M` is
  Hermitian.
* `Matrix.inner_toEuclideanCLM_eq_of_pullback`: coordinate pullback of a matrix corresponds to
  pulling back the bilinear form `⟪M₁ u, v⟫ = ⟪M₂ (L u), L v⟫`.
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
/-- The defect `‖L u‖² - ‖u‖²` of a matrix from an isometry is the quadratic form of
`Lᴴ * L - 1` at `u`. -/
theorem norm_toEuclideanLin_sq_sub_norm_sq (L : Matrix m n 𝕜) (u : EuclideanSpace 𝕜 n) :
    ‖L.toEuclideanLin u‖ ^ 2 - ‖u‖ ^ 2 = RCLike.re ⟪(Lᴴ * L - 1).toEuclideanLin u, u⟫_𝕜 := by
  classical
  have h := congrArg RCLike.re (L.inner_toEuclideanLin_toEuclideanLin 1 u)
  simp only [toLpLin_one, LinearMap.id_apply, Matrix.mul_one, inner_self_eq_norm_sq] at h
  rw [map_sub, LinearMap.sub_apply, inner_sub_left, map_sub, toLpLin_one,
    LinearMap.id_apply, inner_self_eq_norm_sq, h, inner_re_symm]

/-- `Matrix.toEuclideanCLM M` is self-adjoint if and only if `M` is Hermitian. -/
theorem isSelfAdjoint_toEuclideanCLM_iff (M : Matrix n n 𝕜) :
    IsSelfAdjoint (toEuclideanCLM (𝕜 := 𝕜) M) ↔ M.IsHermitian := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, coe_toEuclideanCLM_eq_toEuclideanLin,
    isSymmetric_toEuclideanLin_iff]

/-- If `M₁ i j = ∑ k, ∑ l, M₂ k l * L (eᵢ) k * L (eⱼ) l`, then
`⟪M₁ u, v⟫ = ⟪M₂ (L u), L v⟫` for all vectors `u, v : EuclideanSpace ℝ n`. -/
theorem inner_toEuclideanCLM_eq_of_pullback
    {M₁ M₂ : Matrix n n ℝ} {L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n}
    (h : ∀ i j, M₁ i j =
      ∑ k, ∑ l, M₂ k l * L (EuclideanSpace.single i 1) k * L (EuclideanSpace.single j 1) l)
    (u v : EuclideanSpace ℝ n) :
    ⟪toEuclideanCLM (𝕜 := ℝ) M₁ u, v⟫_ℝ = ⟪toEuclideanCLM (𝕜 := ℝ) M₂ (L u), L v⟫_ℝ := by
  simp only [PiLp.inner_apply, ofLp_toEuclideanCLM, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct]
  have hquad (M : Matrix n n ℝ) (a b : EuclideanSpace ℝ n) :
      ∑ i, b i * ∑ j, M i j * a j = ∑ i, ∑ j, M i j * b i * a j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum := L.toLinearMap.sum_mul_apply_mul_apply M₂ v u
  simp only [ContinuousLinearMap.coe_coe] at hsum
  rw [hquad M₁ u v, hquad M₂ (L u) (L v), hsum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [h i j]

end Matrix
