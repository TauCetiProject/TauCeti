/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import TauCeti.Algebra.Lie.Symplectic.Cartan.Basis
import TauCeti.Algebra.Lie.CartanInvolution.Decomposition

/-!
# The adjoint action of `sp l ℝ` as matrices

The symplectic Lie algebra `sp l ℝ` acts on itself by `ad X = ⁅X, ·⁆`. This file writes this
action as matrices in the basis `LieAlgebra.Symplectic.cartanBasis` of `sp l ℝ`, which is
orthonormal for the Cartan metric `⟪X, Y⟫ = -κ(X, θ Y)`; the result `adMatrix l X` is linear in
`X`. The Cartan-adjoint of `ad X` is `ad Xᵀ`, so the transpose of the matrix of `ad X` is the
matrix of `ad Xᵀ`, and the matrix of `ad X` is symmetric when `X` is.

## Main definitions

* `LieAlgebra.Symplectic.adMatrix l`: the adjoint action `X ↦ ad X` of `sp l ℝ` in the
  Cartan-orthonormal basis.

## Main results

* `LieAlgebra.Symplectic.transpose_adMatrix`: `(ad X)ᵀ = ad Xᵀ`.
* `LieAlgebra.Symplectic.isHermitian_adMatrix`: the matrix of `ad X` is symmetric when `X` is.
-/

public section

noncomputable section

open Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l : Type*} [Fintype l] [DecidableEq l]

namespace LieAlgebra.Symplectic

variable (l) in
/-- **The adjoint action of `sp l ℝ` as matrices**: `X ↦ ad X`, `ad X Y = ⁅X, Y⁆ = X Y - Y X`,
written in the Cartan-orthonormal basis `LieAlgebra.Symplectic.cartanBasis` of `sp l ℝ`. -/
def adMatrix : sp l ℝ →ₗ[ℝ] Matrix (Fin (finrank ℝ (sp l ℝ))) (Fin (finrank ℝ (sp l ℝ))) ℝ :=
  (LinearMap.toMatrix (cartanBasis l) (cartanBasis l)).toLinearMap ∘ₗ
    (LieAlgebra.ad ℝ (sp l ℝ) : sp l ℝ →ₗ[ℝ] Module.End ℝ (sp l ℝ))

/-- The matrix `adMatrix l X` is the matrix of `ad X` in `cartanBasis`. -/
theorem adMatrix_apply (X : sp l ℝ) :
    adMatrix l X =
      LinearMap.toMatrix (cartanBasis l) (cartanBasis l) (LieAlgebra.ad ℝ (sp l ℝ) X) :=
  (rfl)

/-- The entries of `adMatrix l X` are the Cartan-metric pairings `⟪⁅X, b j⁆, b i⟫` with the basis
vectors. -/
theorem adMatrix_apply_apply (X : sp l ℝ) (i j : Fin (finrank ℝ (sp l ℝ))) :
    adMatrix l X i j =
      (cartanInvolution l ℝ).twistedKillingForm ⁅X, cartanBasis l j⁆ (cartanBasis l i) := by
  rw [adMatrix_apply, LinearMap.toMatrix_apply,
    LinearMap.BilinForm.repr_apply_eq_apply_basis toMatrix₂_cartanBasis, LieAlgebra.ad_apply]

/-- `adMatrix l X` sends the coordinates of `Y` in `cartanBasis` to those of `⁅X, Y⁆`. -/
theorem adMatrix_mulVec_repr (X Y : sp l ℝ) :
    adMatrix l X *ᵥ (cartanBasis l).repr Y = (cartanBasis l).repr ⁅X, Y⁆ := by
  rw [adMatrix_apply, LinearMap.toMatrix_mulVec_repr, LieAlgebra.ad_apply]

/-- **The matrices of `ad` are transpose stable**: the transpose of the matrix of `ad X` in the
Cartan-orthonormal basis is the matrix of `ad Xᵀ`, since the Cartan-adjoint of `ad X` is
`ad Xᵀ = -ad (θ X)`. -/
theorem transpose_adMatrix (X : sp l ℝ) :
    (adMatrix l X)ᵀ =
      adMatrix l ⟨(X : Matrix (l ⊕ l) (l ⊕ l) ℝ)ᵀ, transpose_mem_sp X.property⟩ := by
  have h : (adMatrix l X)ᵀ = LinearMap.toMatrix (cartanBasis l) (cartanBasis l)
      (-LieAlgebra.ad ℝ (sp l ℝ) ((cartanInvolution l ℝ).symm X)) :=
    LinearMap.IsAdjointPair.transpose_toMatrix
      ((cartanInvolution l ℝ).isAdjointPair_twistedKillingForm_ad X) toMatrix₂_cartanBasis
  rw [h, adMatrix_apply, cartanInvolution_symm, ← neg_cartanInvolution]
  simp only [map_neg]

/-- The matrix of `ad X` is symmetric when `X` is. -/
theorem isHermitian_adMatrix {X : sp l ℝ} (hX : (X : Matrix (l ⊕ l) (l ⊕ l) ℝ).IsHermitian) :
    (adMatrix l X).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at hX ⊢
  simp_rw [transpose_adMatrix, hX]

end LieAlgebra.Symplectic
