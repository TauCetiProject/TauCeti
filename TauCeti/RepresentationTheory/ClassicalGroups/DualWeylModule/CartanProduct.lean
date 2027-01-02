/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.Rep
import TauCeti.Data.Matrix.Mul
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Cartan product of Weyl module vectors

Given any matrix `L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ₁ × BoundedSSYT N μ₂) R` and
rectangular matrices `g₁ : Matrix (Fin N) (Fin N₁) R`, `g₂ : Matrix (Fin N) (Fin N₂) R`,
`cartanProduct L g₁ g₂ y η` applies `L` to the pure coordinate tensor of
`schurMatrix μ₁ g₁ *ᵥ y` and `schurMatrix μ₂ g₂ *ᵥ η`. When `L` is a left inverse of a Cartan
embedding `M` and the pure tensor lies in the range of `M`, this is the unique preimage under `M`,
i.e. the Cartan product of `y` and `η`.

## Main definitions

* `TauCeti.DualWeylModule.cartanProduct`: applies `L` to the pure tensor of
  `schurMatrix μ₁ g₁ *ᵥ y` and `schurMatrix μ₂ g₂ *ᵥ η`.
* `TauCeti.DualWeylModule.prodCartanProduct`: the multi-place counterpart applying `L` to the pure
  tensor of `prodSchurMatrix μ₁ g₁ *ᵥ y` and `prodSchurMatrix μ₂ g₂ *ᵥ η`.

## Main results

* `TauCeti.DualWeylModule.map_cartanProduct`, `TauCeti.DualWeylModule.map_prodCartanProduct`:
  base change of `cartanProduct` and `prodCartanProduct` along any ring homomorphism `φ : R →+* S`.
* `TauCeti.DualWeylModule.smul_schurMatrix_mulVec_cartanProduct`: equivariance
  `c • (schurMatrix ν g *ᵥ cartanProduct L ι₁ ι₂ y η) = cartanProduct L (g * ι₁) (g' * ι₂) y η`.
* `TauCeti.DualWeylModule.star_dotProduct_gramMatrix_mulVec_cartanProduct`: multiplicativity of
  the star-Gram norm under `cartanProduct` for a star-Gram isometry `M` and `ι₁ᴴ * ι₁ = 1`,
  `ι₂ᴴ * ι₂ = 1`.

## Attribution

Adapted and generalized from `New.Rows.cartanProduct`, `New.Rows.map_cartanProduct`,
`New.Rows.weylRep_mulVec_cartanProduct`, and `New.Rows.weylNormSq_cartanProduct` in
`grh/src/Lib/GLn/Dual.lean` of grh-lean (https://github.com/lsernau/grh-lean, Apache 2.0,
Copyright 2026 Anthropic PBC), revision `72fead1`.
-/

public section

open Matrix
open scoped Kronecker

namespace TauCeti.DualWeylModule

variable {R : Type*} [CommRing R] {N N₁ N₂ : ℕ} {μ₁ μ₂ ν : YoungDiagram}

/-- Applies an arbitrary matrix `L` to the pure coordinate tensor of `schurMatrix μ₁ g₁ *ᵥ y` and
`schurMatrix μ₂ g₂ *ᵥ η`, where `g₁` and `g₂` act on `y` and `η` via their Schur matrices. When `L`
is a left inverse of a Cartan embedding `M` and the pure tensor lies in the range of `M`
(hypothesis `hM_img` in `smul_schurMatrix_mulVec_cartanProduct` and
`star_dotProduct_gramMatrix_mulVec_cartanProduct`), this is the unique preimage under `M`, i.e. the
Cartan product of `y` and `η`. -/
noncomputable def cartanProduct
    (L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ₁ × BoundedSSYT N μ₂) R)
    (g₁ : Matrix (Fin N) (Fin N₁) R) (g₂ : Matrix (Fin N) (Fin N₂) R)
    (y : BoundedSSYT N₁ μ₁ → R) (η : BoundedSSYT N₂ μ₂ → R) :
    BoundedSSYT N ν → R :=
  L *ᵥ fun p ↦ (schurMatrix μ₁ g₁ *ᵥ y) p.fst * (schurMatrix μ₂ g₂ *ᵥ η) p.snd

/-- Defining formula for `cartanProduct`. -/
theorem cartanProduct_def
    (L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ₁ × BoundedSSYT N μ₂) R)
    (g₁ : Matrix (Fin N) (Fin N₁) R) (g₂ : Matrix (Fin N) (Fin N₂) R)
    (y : BoundedSSYT N₁ μ₁ → R) (η : BoundedSSYT N₂ μ₂ → R) :
    cartanProduct L g₁ g₂ y η =
      L *ᵥ fun p ↦ (schurMatrix μ₁ g₁ *ᵥ y) p.fst * (schurMatrix μ₂ g₂ *ᵥ η) p.snd :=
  (rfl)

/-- Base change of `cartanProduct` along any ring homomorphism `φ : R →+* S`. -/
theorem map_cartanProduct {S : Type*} [CommRing S] (φ : R →+* S)
    (L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ₁ × BoundedSSYT N μ₂) R)
    (g₁ : Matrix (Fin N) (Fin N₁) R) (g₂ : Matrix (Fin N) (Fin N₂) R)
    (y : BoundedSSYT N₁ μ₁ → R) (η : BoundedSSYT N₂ μ₂ → R) :
    φ ∘ cartanProduct L g₁ g₂ y η =
      cartanProduct (L.map φ) (g₁.map φ) (g₂.map φ) (φ ∘ y) (φ ∘ η) := by
  ext i
  simp only [Function.comp_apply, cartanProduct_def, Matrix.mulVec, dotProduct, map_sum, map_mul,
    Matrix.map_apply, schurMatrix_map]

/-- Equivariance of `cartanProduct`: if `L * M = 1`,
`(schurMatrix μ₁ g ⊗ₖ schurMatrix μ₂ g') * M = c • (M * schurMatrix ν g)`, and
`M *ᵥ cartanProduct L ι₁ ι₂ y η` equals the pure tensor of `schurMatrix μ₁ ι₁ *ᵥ y` and
`schurMatrix μ₂ ι₂ *ᵥ η`, then
`c • (schurMatrix ν g *ᵥ cartanProduct L ι₁ ι₂ y η) = cartanProduct L (g * ι₁) (g' * ι₂) y η`. -/
theorem smul_schurMatrix_mulVec_cartanProduct [DecidableEq (BoundedSSYT N ν)]
    {M : Matrix (BoundedSSYT N μ₁ × BoundedSSYT N μ₂) (BoundedSSYT N ν) R}
    {L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ₁ × BoundedSSYT N μ₂) R}
    {g g' : Matrix (Fin N) (Fin N) R}
    {ι₁ : Matrix (Fin N) (Fin N₁) R} {ι₂ : Matrix (Fin N) (Fin N₂) R} {c : R}
    {y : BoundedSSYT N₁ μ₁ → R} {η : BoundedSSYT N₂ μ₂ → R}
    (hLM : L * M = 1)
    (hM_eq : (schurMatrix μ₁ g ⊗ₖ schurMatrix μ₂ g') * M = c • (M * schurMatrix ν g))
    (hM_img : M *ᵥ cartanProduct L ι₁ ι₂ y η =
      fun p ↦ (schurMatrix μ₁ ι₁ *ᵥ y) p.fst * (schurMatrix μ₂ ι₂ *ᵥ η) p.snd) :
    c • (schurMatrix ν g *ᵥ cartanProduct L ι₁ ι₂ y η) =
      cartanProduct L (g * ι₁) (g' * ι₂) y η := by
  have h_img : M *ᵥ (c • (schurMatrix ν g *ᵥ cartanProduct L ι₁ ι₂ y η)) =
      fun p ↦ (schurMatrix μ₁ (g * ι₁) *ᵥ y) p.fst * (schurMatrix μ₂ (g' * ι₂) *ᵥ η) p.snd := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.smul_mulVec, ← hM_eq,
      ← Matrix.mulVec_mulVec, hM_img, Matrix.kronecker_mulVec_mul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← schurMatrix_mul, ← schurMatrix_mul]
  calc c • (schurMatrix ν g *ᵥ cartanProduct L ι₁ ι₂ y η)
    _ = L *ᵥ (M *ᵥ (c • (schurMatrix ν g *ᵥ cartanProduct L ι₁ ι₂ y η))) := by
      rw [Matrix.mulVec_mulVec, hLM, Matrix.one_mulVec]
    _ = cartanProduct L (g * ι₁) (g' * ι₂) y η := by rw [h_img, cartanProduct_def]

/-- Multiplicativity of the star-Gram norm under `cartanProduct`: if `M` is a star-Gram isometry,
`M *ᵥ cartanProduct L ι₁ ι₂ y η` equals the pure tensor of `schurMatrix μ₁ ι₁ *ᵥ y` and
`schurMatrix μ₂ ι₂ *ᵥ η`, and `ι₁ᴴ * ι₁ = 1`, `ι₂ᴴ * ι₂ = 1`, then
`star (cartanProduct L ι₁ ι₂ y η) ⬝ᵥ gramMatrix R N ν *ᵥ cartanProduct L ι₁ ι₂ y η =
(star y ⬝ᵥ gramMatrix R N₁ μ₁ *ᵥ y) * (star η ⬝ᵥ gramMatrix R N₂ μ₂ *ᵥ η)`. -/
theorem star_dotProduct_gramMatrix_mulVec_cartanProduct [StarRing R]
    {M : Matrix (BoundedSSYT N μ₁ × BoundedSSYT N μ₂) (BoundedSSYT N ν) R}
    {L : Matrix (BoundedSSYT N ν) (BoundedSSYT N μ₁ × BoundedSSYT N μ₂) R}
    {ι₁ : Matrix (Fin N) (Fin N₁) R} {ι₂ : Matrix (Fin N) (Fin N₂) R}
    {y : BoundedSSYT N₁ μ₁ → R} {η : BoundedSSYT N₂ μ₂ → R}
    (hM_gram : Mᴴ * (gramMatrix R N μ₁ ⊗ₖ gramMatrix R N μ₂) * M = gramMatrix R N ν)
    (hM_img : M *ᵥ cartanProduct L ι₁ ι₂ y η =
      fun p ↦ (schurMatrix μ₁ ι₁ *ᵥ y) p.fst * (schurMatrix μ₂ ι₂ *ᵥ η) p.snd)
    (hι₁ : ι₁ᴴ * ι₁ = 1) (hι₂ : ι₂ᴴ * ι₂ = 1) :
    star (cartanProduct L ι₁ ι₂ y η) ⬝ᵥ gramMatrix R N ν *ᵥ cartanProduct L ι₁ ι₂ y η =
      (star y ⬝ᵥ gramMatrix R N₁ μ₁ *ᵥ y) * (star η ⬝ᵥ gramMatrix R N₂ μ₂ *ᵥ η) := by
  have hstar : star (M *ᵥ cartanProduct L ι₁ ι₂ y η) =
      fun p ↦ star (schurMatrix μ₁ ι₁ *ᵥ y) p.fst * star (schurMatrix μ₂ ι₂ *ᵥ η) p.snd := by
    rw [hM_img]
    ext p
    simp [star_mul']
  calc star (cartanProduct L ι₁ ι₂ y η) ⬝ᵥ gramMatrix R N ν *ᵥ cartanProduct L ι₁ ι₂ y η
    _ = star (M *ᵥ cartanProduct L ι₁ ι₂ y η) ⬝ᵥ
        (gramMatrix R N μ₁ ⊗ₖ gramMatrix R N μ₂) *ᵥ (M *ᵥ cartanProduct L ι₁ ι₂ y η) := by
      rw [← hM_gram, Matrix.mul_assoc, Matrix.star_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    _ = (star (schurMatrix μ₁ ι₁ *ᵥ y) ⬝ᵥ gramMatrix R N μ₁ *ᵥ (schurMatrix μ₁ ι₁ *ᵥ y)) *
        (star (schurMatrix μ₂ ι₂ *ᵥ η) ⬝ᵥ gramMatrix R N μ₂ *ᵥ (schurMatrix μ₂ ι₂ *ᵥ η)) := by
      rw [hstar, hM_img, Matrix.mul_dotProduct_kronecker_mulVec_mul]
    _ = (star y ⬝ᵥ gramMatrix R N₁ μ₁ *ᵥ y) * (star η ⬝ᵥ gramMatrix R N₂ μ₂ *ᵥ η) := by
      rw [star_dotProduct_gramMatrix_mulVec_schurMatrix_mulVec hι₁,
        star_dotProduct_gramMatrix_mulVec_schurMatrix_mulVec hι₂]

section Prod

variable {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N N₁ N₂ : Φ → ℕ} {μ₁ μ₂ ν : Φ → YoungDiagram}

/-- Multi-place Cartan product: applies `L` to the pure coordinate tensor of
`prodSchurMatrix μ₁ g₁ *ᵥ y` and `prodSchurMatrix μ₂ g₂ *ᵥ η`. -/
noncomputable def prodCartanProduct
    (L : Matrix (∀ τ, BoundedSSYT (N τ) (ν τ))
      ((∀ τ, BoundedSSYT (N τ) (μ₁ τ)) × (∀ τ, BoundedSSYT (N τ) (μ₂ τ))) R)
    (g₁ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₁ τ)) R)
    (g₂ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₂ τ)) R)
    (y : (∀ τ, BoundedSSYT (N₁ τ) (μ₁ τ)) → R)
    (η : (∀ τ, BoundedSSYT (N₂ τ) (μ₂ τ)) → R) :
    (∀ τ, BoundedSSYT (N τ) (ν τ)) → R :=
  L *ᵥ fun p ↦ (prodSchurMatrix μ₁ g₁ *ᵥ y) p.1 * (prodSchurMatrix μ₂ g₂ *ᵥ η) p.2

/-- Defining formula for `prodCartanProduct`. -/
theorem prodCartanProduct_def
    (L : Matrix (∀ τ, BoundedSSYT (N τ) (ν τ))
      ((∀ τ, BoundedSSYT (N τ) (μ₁ τ)) × (∀ τ, BoundedSSYT (N τ) (μ₂ τ))) R)
    (g₁ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₁ τ)) R)
    (g₂ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₂ τ)) R)
    (y : (∀ τ, BoundedSSYT (N₁ τ) (μ₁ τ)) → R)
    (η : (∀ τ, BoundedSSYT (N₂ τ) (μ₂ τ)) → R) :
    prodCartanProduct L g₁ g₂ y η =
      L *ᵥ fun p ↦ (prodSchurMatrix μ₁ g₁ *ᵥ y) p.1 * (prodSchurMatrix μ₂ g₂ *ᵥ η) p.2 :=
  (rfl)

/-- Base change of `prodCartanProduct` along any ring homomorphism `φ : R →+* S`. -/
theorem map_prodCartanProduct {S : Type*} [CommRing S] (φ : R →+* S)
    (L : Matrix (∀ τ, BoundedSSYT (N τ) (ν τ))
      ((∀ τ, BoundedSSYT (N τ) (μ₁ τ)) × (∀ τ, BoundedSSYT (N τ) (μ₂ τ))) R)
    (g₁ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₁ τ)) R)
    (g₂ : ∀ τ, Matrix (Fin (N τ)) (Fin (N₂ τ)) R)
    (y : (∀ τ, BoundedSSYT (N₁ τ) (μ₁ τ)) → R)
    (η : (∀ τ, BoundedSSYT (N₂ τ) (μ₂ τ)) → R) :
    φ ∘ prodCartanProduct L g₁ g₂ y η =
      prodCartanProduct (L.map φ) (fun τ ↦ (g₁ τ).map φ) (fun τ ↦ (g₂ τ).map φ)
        (φ ∘ y) (φ ∘ η) := by
  rw [prodCartanProduct_def, prodCartanProduct_def, ← NonUnitalRingHomClass.map_mulVec_comp]
  congr 1
  funext p
  simp only [Function.comp_apply, map_mul, ← prodSchurMatrix_map,
    NonUnitalRingHomClass.map_mulVec_comp]

end Prod

end TauCeti.DualWeylModule
