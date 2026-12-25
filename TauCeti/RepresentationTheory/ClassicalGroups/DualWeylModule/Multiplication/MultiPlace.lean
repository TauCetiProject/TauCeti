/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Multiplication.Gram
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Product
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Tensor.Product
import Mathlib.Analysis.Complex.Basic
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Gram isometry and norm submultiplicativity for the multi-place multiplication matrix

For a finite family of places `τ : Φ`, row counts `N : Φ → ℕ`, and families of Young diagrams
`μ`, `μ'`, `ν` with `ν τ` the row-wise sum of `μ τ` and `μ' τ`, the **multi-place multiplication
matrix** `TauCeti.DualWeylModule.prodMulMatrix R N h` is the Kronecker product over the places of
the one-place multiplication matrices `TauCeti.DualWeylModule.mulMatrix R (N τ) (h τ)`, read on the
index `(∏ τ, μ τ) × (∏ τ, μ' τ)` of pairs of tuples of tableaux. It expresses products of
multi-place standard bideterminants in the standard basis of shape `ν`.

Writing `‖w‖²_G := (star w ⬝ᵥ G *ᵥ w).re` for the squared Gram norm of a coordinate vector with the
multi-place Gram matrix `G = TauCeti.DualWeylModule.prodGramMatrix`, this file proves the
multi-place analogues of the one-place Gram isometry and norm submultiplicativity:

* `transpose_prodMulMatrix_mul_prodGramMatrix_kronecker_prodGramMatrix_mul_prodMulMatrix`:
  over every commutative ring `R`, the multiplication matrix `C = prodMulMatrix R N h` is an
  isometry for the multi-place Gram matrices, `Cᵀ * ((G_μ ⊗ₖ G_{μ'}) * C) = G_ν`.
* `re_star_dotProduct_prodGramMatrix_mulVec_le_mul_of_vecMul_eq`: over `ℂ`, if coordinate
  vectors `ξ`, `η`, `ζ` satisfy `(G_μ *ᵥ ξ ⊗ G_{μ'} *ᵥ η) ᵥ* C = G_ν *ᵥ ζ`, then
  `‖ζ‖²_G ≤ ‖ξ‖²_G * ‖η‖²_G`.

These feed the submultiplicativity of the Gram norm under products of semi-invariants across several
places, used to bound the first factors of the theta-lift comparison operator.

## Provenance

The multi-place statements follow the one-place Gram isometry and norm submultiplicativity of
`TauCeti.DualWeylModule.Multiplication.Gram` place by place through `Matrix.kroneckerPi`. The
one-place results are adapted from `grh-lean` (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic PBC), file `src/Lib/GLn/SchurModule/GramMatrix.lean`
(`New.GL.comulMatrix_isometry` and `New.weylNormSq_le_mul_of_toPoly_eq`).
-/

public section

open MvPolynomial Matrix Finset
open scoped Kronecker ComplexOrder

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ}
  {μ μ' ν : Φ → YoungDiagram}

/-- The equivalence `(∏ τ, μ τ × μ' τ) ≃ (∏ τ, μ τ) × ∏ τ, μ' τ` used to read the Kronecker product
over places on the pair index of the multiplication matrix. -/
private abbrev pairEquiv (N : Φ → ℕ) (μ μ' : Φ → YoungDiagram) :
    (∀ τ, BoundedSSYT (N τ) (μ τ) × BoundedSSYT (N τ) (μ' τ)) ≃
      (∀ τ, BoundedSSYT (N τ) (μ τ)) × ∀ τ, BoundedSSYT (N τ) (μ' τ) :=
  Equiv.arrowProdEquivProdArrow Φ (fun τ ↦ BoundedSSYT (N τ) (μ τ))
    (fun τ ↦ BoundedSSYT (N τ) (μ' τ))

variable (R N) in
/-- The **multi-place multiplication matrix**: the Kronecker product over the places `τ : Φ` of the
one-place multiplication matrices `TauCeti.DualWeylModule.mulMatrix R (N τ) (h τ)`, with its row
index `∏ τ, (μ τ × μ' τ)` of tuples of tableau pairs reindexed to the pair of tuples index
`(∏ τ, μ τ) × (∏ τ, μ' τ)`. -/
noncomputable def prodMulMatrix (h : ∀ τ, ∀ i, (ν τ).rowLen i = (μ τ).rowLen i + (μ' τ).rowLen i) :
    Matrix ((∀ τ, BoundedSSYT (N τ) (μ τ)) × ∀ τ, BoundedSSYT (N τ) (μ' τ))
      (∀ τ, BoundedSSYT (N τ) (ν τ)) R :=
  (kroneckerPi fun τ ↦ mulMatrix R (N τ) (h τ)).submatrix (pairEquiv N μ μ').symm id

omit [DecidableEq Φ] in
/-- The conjugate transpose of the multi-place multiplication matrix is its transpose, since the
one-place multiplication matrices have integer entries. -/
theorem conjTranspose_prodMulMatrix [StarRing R]
    (h : ∀ τ, ∀ i, (ν τ).rowLen i = (μ τ).rowLen i + (μ' τ).rowLen i) :
    (prodMulMatrix R N h)ᴴ = (prodMulMatrix R N h)ᵀ := by
  simp only [prodMulMatrix, conjTranspose_submatrix, transpose_submatrix, conjTranspose_kroneckerPi,
    transpose_kroneckerPi, conjTranspose_mulMatrix]

omit [DecidableEq Φ] in
/-- The Kronecker product of the multi-place Gram matrices, read on the pair index, is the Kronecker
product over the places of the one-place Kronecker products `G_{μ τ} ⊗ₖ G_{μ' τ}`. -/
private theorem prodGramMatrix_kronecker_prodGramMatrix_eq_submatrix :
    prodGramMatrix R N μ ⊗ₖ prodGramMatrix R N μ' =
      (kroneckerPi fun τ ↦ gramMatrix R (N τ) (μ τ) ⊗ₖ gramMatrix R (N τ) (μ' τ)).submatrix
        (pairEquiv N μ μ').symm (pairEquiv N μ μ').symm := by
  ext p q
  simp only [Matrix.kroneckerMap_apply, prodGramMatrix_apply, submatrix_apply, kroneckerPi_apply,
    pairEquiv, Equiv.arrowProdEquivProdArrow_symm_apply, ← Finset.prod_mul_distrib]

/-- **The multi-place multiplication matrix is a Gram isometry.** Over every commutative ring `R`,
`Cᵀ * ((G_μ ⊗ₖ G_{μ'}) * C) = G_ν` for `C = prodMulMatrix R N h`. -/
theorem transpose_prodMulMatrix_mul_prodGramMatrix_kronecker_prodGramMatrix_mul_prodMulMatrix
    (h : ∀ τ, ∀ i, (ν τ).rowLen i = (μ τ).rowLen i + (μ' τ).rowLen i) :
    (prodMulMatrix R N h)ᵀ *
        ((prodGramMatrix R N μ ⊗ₖ prodGramMatrix R N μ') * prodMulMatrix R N h) =
      prodGramMatrix R N ν := by
  set K := kroneckerPi fun τ ↦ mulMatrix R (N τ) (h τ) with hK
  -- Reduce to the one-place isometry on each factor of the Kronecker product over places.
  have hfam : (fun τ ↦ (mulMatrix R (N τ) (h τ))ᵀ *
      ((gramMatrix R (N τ) (μ τ) ⊗ₖ gramMatrix R (N τ) (μ' τ)) * mulMatrix R (N τ) (h τ))) =
      fun τ ↦ gramMatrix R (N τ) (ν τ) :=
    funext fun τ ↦ transpose_mulMatrix_mul_gramMatrix_kronecker_gramMatrix_mul_mulMatrix (h τ)
  have hplace : Kᵀ * ((kroneckerPi fun τ ↦ gramMatrix R (N τ) (μ τ) ⊗ₖ gramMatrix R (N τ) (μ' τ)) *
      K) = prodGramMatrix R N ν := by
    rw [hK, transpose_kroneckerPi, ← kroneckerPi_mul, ← kroneckerPi_mul, hfam, ← prodGramMatrix_def]
  rw [prodMulMatrix, transpose_submatrix, prodGramMatrix_kronecker_prodGramMatrix_eq_submatrix,
    submatrix_mul_equiv _ _ _ (pairEquiv N μ μ').symm _,
    submatrix_mul_equiv _ _ _ (pairEquiv N μ μ').symm _, submatrix_id_id, ← hK, hplace]

/-- Over `ℂ`, the multi-place Gram pairing `star ξ ⬝ᵥ G_μ *ᵥ ξ` equals the sum of squared norms of
the entries of `prodTensorEmbedding ℂ N μ *ᵥ ξ`; in particular it is a nonnegative real. This is the
multi-place analogue of `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_eq_sum_normSq`. -/
theorem star_dotProduct_prodGramMatrix_mulVec_eq_sum_normSq
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
    star ξ ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ ξ =
      ((∑ S, Complex.normSq ((prodTensorEmbedding ℂ N μ *ᵥ ξ) S) : ℝ) : ℂ) := by
  rw [prodGramMatrix_eq_transpose_mul_self, ← mulVec_mulVec, dotProduct_mulVec,
    ← conjTranspose_prodTensorEmbedding, ← star_mulVec, dotProduct]
  simp [Pi.star_apply, mul_comm, Complex.mul_conj, ← Complex.ofRealHom_eq_coe, ← map_sum]

/-- **Submultiplicativity of the multi-place Weyl Gram norm (coordinate form).** Over `ℂ`, if the
coordinate vectors `ξ`, `η`, `ζ` satisfy `(G_μ *ᵥ ξ ⊗ G_{μ'} *ᵥ η) ᵥ* C = G_ν *ᵥ ζ` for the
multi-place multiplication matrix `C`, then
`(star ζ ⬝ᵥ G_ν *ᵥ ζ).re ≤ (star ξ ⬝ᵥ G_μ *ᵥ ξ).re * (star η ⬝ᵥ G_{μ'} *ᵥ η).re`. -/
theorem re_star_dotProduct_prodGramMatrix_mulVec_le_mul_of_vecMul_eq
    (h : ∀ τ, ∀ i, (ν τ).rowLen i = (μ τ).rowLen i + (μ' τ).rowLen i)
    (ξ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) (η : (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ)
    (ζ : (∀ τ, BoundedSSYT (N τ) (ν τ)) → ℂ)
    (hcoord : (fun p : (∀ τ, BoundedSSYT (N τ) (μ τ)) × ∀ τ, BoundedSSYT (N τ) (μ' τ) ↦
        (prodGramMatrix ℂ N μ *ᵥ ξ) p.fst * (prodGramMatrix ℂ N μ' *ᵥ η) p.snd) ᵥ*
          prodMulMatrix ℂ N h =
      prodGramMatrix ℂ N ν *ᵥ ζ) :
    (star ζ ⬝ᵥ prodGramMatrix ℂ N ν *ᵥ ζ).re ≤
      (star ξ ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ ξ).re * (star η ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ η).re := by
  let C := prodMulMatrix ℂ N h
  let E := prodTensorEmbedding ℂ N μ ⊗ₖ prodTensorEmbedding ℂ N μ'
  let v : (∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ :=
    fun p ↦ ξ p.fst * η p.snd
  have hBE : prodGramMatrix ℂ N μ ⊗ₖ prodGramMatrix ℂ N μ' = Eᴴ * E := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      conjTranspose_prodTensorEmbedding, conjTranspose_prodTensorEmbedding,
      ← prodGramMatrix_eq_transpose_mul_self, ← prodGramMatrix_eq_transpose_mul_self]
  have hE (x y : (∀ τ, BoundedSSYT (N τ) (μ τ)) × (∀ τ, BoundedSSYT (N τ) (μ' τ)) → ℂ) :
      star (E *ᵥ x) ⬝ᵥ (E *ᵥ y) =
        star x ⬝ᵥ (prodGramMatrix ℂ N μ ⊗ₖ prodGramMatrix ℂ N μ') *ᵥ y := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← hBE]
  have hBv : (prodGramMatrix ℂ N μ ⊗ₖ prodGramMatrix ℂ N μ') *ᵥ v =
      fun p ↦ (prodGramMatrix ℂ N μ *ᵥ ξ) p.fst * (prodGramMatrix ℂ N μ' *ᵥ η) p.snd :=
    Matrix.kronecker_mulVec_mul (prodGramMatrix ℂ N μ) (prodGramMatrix ℂ N μ') ξ η
  let u := E *ᵥ (C *ᵥ ζ)
  let v' := E *ᵥ v
  have huu : star u ⬝ᵥ u = star ζ ⬝ᵥ prodGramMatrix ℂ N ν *ᵥ ζ := by
    rw [hE, star_mulVec, ← dotProduct_mulVec, conjTranspose_prodMulMatrix, mulVec_mulVec,
      mulVec_mulVec, Matrix.mul_assoc Cᵀ,
      transpose_prodMulMatrix_mul_prodGramMatrix_kronecker_prodGramMatrix_mul_prodMulMatrix h]
  have huv : star u ⬝ᵥ v' = star ζ ⬝ᵥ prodGramMatrix ℂ N ν *ᵥ ζ := by
    rw [hE, hBv, star_mulVec, ← dotProduct_mulVec, conjTranspose_prodMulMatrix, ← vecMul_transpose,
      transpose_transpose, hcoord]
  have hvv : (star v' ⬝ᵥ v').re =
      (star ξ ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ ξ).re * (star η ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ η).re := by
    have hstar : star v = fun p ↦ star ξ p.fst * star η p.snd := funext fun _ ↦ star_mul' _ _
    have h1 : star v' ⬝ᵥ v' =
        (star ξ ⬝ᵥ prodGramMatrix ℂ N μ *ᵥ ξ) * (star η ⬝ᵥ prodGramMatrix ℂ N μ' *ᵥ η) := by
      rw [hE, hBv, hstar, Matrix.mul_dotProduct_mul]
    rw [h1, star_dotProduct_prodGramMatrix_mulVec_eq_sum_normSq ξ,
      star_dotProduct_prodGramMatrix_mulVec_eq_sum_normSq η]
    simp [Complex.mul_re]
  have hnonneg : 0 ≤ (star (v' - u) ⬝ᵥ (v' - u)).re :=
    (Complex.nonneg_iff.mp (dotProduct_star_self_nonneg (v' - u))).left
  have hvu : (star v' ⬝ᵥ u).re = (star u ⬝ᵥ v').re := by
    rw [← Complex.conj_re, ← Complex.star_def, star_dotProduct, star_star, dotProduct_comm]
  rw [← hvv, ← huu]
  exact sub_nonneg.mp <| hnonneg.trans_eq <| by
    simp only [star_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re, hvu, huv, huu]; ring

end TauCeti.DualWeylModule
