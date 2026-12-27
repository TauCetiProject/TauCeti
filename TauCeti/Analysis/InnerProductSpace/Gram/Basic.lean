/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The Gram matrix as the matrix of the inner product

The matrix of the inner product `innerₛₗ 𝕜` in a basis `b`, as computed by Mathlib's
`LinearMap.toMatrix₂`, is the Gram matrix `Matrix.gram 𝕜 b` of `b`, with entries `⟪b i, b j⟫`
(`Module.Basis.toMatrix₂_innerₛₗ`). This holds over `ℝ` and `ℂ` alike, in any semi-inner product
space. Over `ℝ` it reads `LinearMap.BilinForm.toMatrix b (innerₗ E) = Matrix.gram ℝ b`
(`LinearMap.BilinForm.toMatrix_innerₗ`), which is the form in which Gram matrices enter the
bilinear-form API, for instance through dual bases. In an orthonormal basis it is the identity
matrix (`LinearMap.BilinForm.toMatrix_innerₗ_orthonormalBasis`).

The Gram matrix of the sum of two families that are pairwise orthogonal across the two families is
the sum of their Gram matrices (`Matrix.gram_add_of_inner_eq_zero`).

For two families `u` and `v` of real unit vectors, the increments `A p p + A q q - 2 A p q` of the
entrywise product `gram ℝ u ⊙ gram ℝ v` are at most those of the sum `gram ℝ u + gram ℝ v`
(`Matrix.gram_hadamard_gram_increment_le_gram_add_gram_increment`).

The Gram matrix `Matrix.gram 𝕜` depends continuously on the family of vectors
(`Matrix.continuous_gram`).
-/

public section

open scoped InnerProductSpace

variable {𝕜 E ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix of the inner product in a basis `b` is the Gram matrix of `b`. -/
theorem Module.Basis.toMatrix₂_innerₛₗ [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] (b : Module.Basis ι 𝕜 E) :
    LinearMap.toMatrix₂ b b (innerₛₗ 𝕜) = Matrix.gram 𝕜 b := by
  ext k l
  rw [LinearMap.toMatrix₂_apply, innerₛₗ_apply_apply, Matrix.gram_apply]

/-- The matrix of the real inner product in a basis `b` is the Gram matrix of `b`. -/
theorem LinearMap.BilinForm.toMatrix_innerₗ [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : Module.Basis ι ℝ E) : toMatrix b (innerₗ E) = Matrix.gram ℝ b :=
  b.toMatrix₂_innerₛₗ

/-- The matrix of the real inner product in an orthonormal basis is the identity matrix. -/
theorem LinearMap.BilinForm.toMatrix_innerₗ_orthonormalBasis [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E) : toMatrix b.toBasis (innerₗ E) = 1 := by
  rw [toMatrix_innerₗ, OrthonormalBasis.coe_toBasis, Matrix.gram_eq_one_iff_orthonormal]
  exact b.orthonormal

/-- The Gram matrix of a sum of two families of vectors that are pairwise orthogonal across the two
families is the sum of their Gram matrices. -/
theorem Matrix.gram_add_of_inner_eq_zero {ι 𝕜 E : Type*} [RCLike 𝕜]
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {u v : ι → E}
    (h : ∀ i j, ⟪u i, v j⟫_𝕜 = 0) :
    Matrix.gram 𝕜 (u + v) = Matrix.gram 𝕜 u + Matrix.gram 𝕜 v := by
  ext i j
  have h' : ⟪v i, u j⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, h j i, map_zero]
  simp [Pi.add_apply, inner_add_left, inner_add_right, h i j, h']

open scoped Matrix RealInnerProductSpace in
/-- For unit vectors, the increments of `gram ℝ u ⊙ gram ℝ v` are at most those of
`gram ℝ u + gram ℝ v`: with `a = ⟪u p, u q⟫ ≤ 1` and `b = ⟪v p, v q⟫ ≤ 1` they read
`2 - 2 a b ≤ 4 - 2 a - 2 b`. -/
theorem Matrix.gram_hadamard_gram_increment_le_gram_add_gram_increment {ι E F : Type*}
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] [SeminormedAddCommGroup F]
    [InnerProductSpace ℝ F] {u : ι → E} {v : ι → F} (hu : ∀ p, ‖u p‖ = 1)
    (hv : ∀ p, ‖v p‖ = 1) (p q : ι) :
    (gram ℝ u ⊙ gram ℝ v) p p + (gram ℝ u ⊙ gram ℝ v) q q - 2 * (gram ℝ u ⊙ gram ℝ v) p q ≤
      (gram ℝ u + gram ℝ v) p p + (gram ℝ u + gram ℝ v) q q -
        2 * (gram ℝ u + gram ℝ v) p q := by
  have ha : ⟪u p, u q⟫ ≤ 1 := by simpa [hu] using real_inner_le_norm (u p) (u q)
  have hb : ⟪v p, v q⟫ ≤ 1 := by simpa [hv] using real_inner_le_norm (v p) (v q)
  simp only [hadamard_apply, Matrix.add_apply, gram_apply, real_inner_self_eq_norm_sq, hu, hv]
  nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 hb)]

/-- The Gram matrix of a family of vectors is continuous in the family. -/
@[fun_prop]
theorem Matrix.continuous_gram {𝕜 E ι : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] :
    Continuous (Matrix.gram 𝕜 : (ι → E) → Matrix ι ι 𝕜) :=
  continuous_matrix fun i j ↦ (continuous_apply i).inner (continuous_apply j)
