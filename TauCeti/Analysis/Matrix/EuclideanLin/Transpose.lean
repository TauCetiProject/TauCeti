/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Matrix.Hermitian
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
* `LinearIsometryEquiv.pullback_matrix_comp`: composition of coordinate matrix pullbacks along a
  linear isometric equivalence.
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

/-- Reindexing identity for a 4-fold sum over a finite type. -/
private lemma sum_four_swap {ι : Type*} [Fintype ι] (F : ι → ι → ι → ι → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ a, ∑ b, F a b c d := by
  have h1 : ∀ a, ∑ b, ∑ c, ∑ d, F a b c d = ∑ c, ∑ d, ∑ b, F a b c d := fun a ↦ by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  simp_rw [h1]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- If `M₁ i j = ∑ k, ∑ l, M₂ k l * L (eᵢ) k * L (eⱼ) l`, then
`⟪M₁ u, v⟫ = ⟪M₂ (L u), L v⟫` for all vectors `u, v : EuclideanSpace ℝ n`. -/
theorem inner_toEuclideanCLM_eq_of_pullback
    {M₁ M₂ : Matrix n n ℝ} {L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n}
    (h : ∀ i j, M₁ i j =
      ∑ k, ∑ l, M₂ k l * L (EuclideanSpace.single i 1) k * L (EuclideanSpace.single j 1) l)
    (u v : EuclideanSpace ℝ n) :
    ⟪toEuclideanCLM (𝕜 := ℝ) M₁ u, v⟫_ℝ = ⟪toEuclideanCLM (𝕜 := ℝ) M₂ (L u), L v⟫_ℝ := by
  have hL (w : EuclideanSpace ℝ n) (k : n) :
      (L w) k = ∑ i, w i * L (EuclideanSpace.single i 1) k := by
    have hw : w = ∑ i, w i • EuclideanSpace.single i (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun n ℝ).sum_repr w).symm
    conv_lhs => rw [hw, _root_.map_sum]
    simp
  simp only [PiLp.inner_apply, ofLp_toEuclideanCLM, RCLike.inner_apply, conj_trivial,
    Matrix.mulVec, dotProduct]
  have hLHS : ∑ i, v i * ∑ j, M₁ i j * u j =
      ∑ i, ∑ j, ∑ k, ∑ l, M₂ k l * L (EuclideanSpace.single i 1) k *
        L (EuclideanSpace.single j 1) l * u j * v i := by
    simp only [h, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hRHS : ∑ k, (L v) k * ∑ l, M₂ k l * (L u) l =
      ∑ k, ∑ l, ∑ i, ∑ j, M₂ k l * L (EuclideanSpace.single i 1) k *
        L (EuclideanSpace.single j 1) l * u j * v i := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hL v k]
    simp_rw [hL u, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hLHS, hRHS, sum_four_swap]

/-- Composition of matrix pullbacks along a linear isometric equivalence `A`:
evaluating `M` on `A v` and `A w` equals evaluating the pullback of `M` by `A` on `v` and `w`. -/
theorem _root_.LinearIsometryEquiv.pullback_matrix_comp
    (A : EuclideanSpace ℝ n ≃ₗᵢ[ℝ] EuclideanSpace ℝ n)
    (M : n → n → ℝ) (v w : EuclideanSpace ℝ n) :
    ∑ k, ∑ l, M k l * (A v) k * (A w) l =
      ∑ p, ∑ q, (∑ k, ∑ l, M k l * A (EuclideanSpace.single p 1) k *
        A (EuclideanSpace.single q 1) l) * v p * w q := by
  have hA (u : EuclideanSpace ℝ n) (k : n) :
      (A u) k = ∑ p, u p * A (EuclideanSpace.single p 1) k := by
    have hu : u = ∑ p, u p • EuclideanSpace.single p (1 : ℝ) := by
      simpa using ((EuclideanSpace.basisFun n ℝ).sum_repr u).symm
    conv_lhs => rw [hu, _root_.map_sum]
    simp
  have h1 : ∀ k l, M k l * (A v) k * (A w) l =
      ∑ p, ∑ q, M k l * A (EuclideanSpace.single p 1) k *
        A (EuclideanSpace.single q 1) l * v p * w q := fun k l ↦ by
    rw [hA v k, hA w l]; simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [h1, Finset.sum_mul]
  exact sum_four_swap _

end Matrix
