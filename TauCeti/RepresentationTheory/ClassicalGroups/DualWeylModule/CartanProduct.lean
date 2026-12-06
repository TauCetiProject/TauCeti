/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram

/-!
# Cartan product of Weyl module vectors

Given a left inverse `L` of an embedding `M` of the Weyl module of shape `ν` into the tensor
product of the Weyl modules of shapes `μ₁` and `μ₂`, and rectangular matrices
`g₁ : Matrix (Fin N) (Fin N₁) R`, `g₂ : Matrix (Fin N) (Fin N₂) R`, the **Cartan product**
`cartanProduct L g₁ g₂ y η` sends `y : BoundedSSYT N₁ μ₁ → R` and `η : BoundedSSYT N₂ μ₂ → R`
to `L *ᵥ (fun p ↦ (schurMatrix μ₁ g₁ *ᵥ y) p.fst * (schurMatrix μ₂ g₂ *ᵥ η) p.snd)`.

## Main definitions

* `TauCeti.DualWeylModule.cartanProduct`: the Cartan product of two Weyl module vectors through
  a left inverse `L` and rectangular matrices `g₁`, `g₂`.

## Main results

* `TauCeti.DualWeylModule.map_cartanProduct`: base change of `cartanProduct` along any ring
  homomorphism `φ : R →+* S`.
* `TauCeti.DualWeylModule.conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix`: over a
  commutative star ring, `(schurMatrix μ w)ᴴ * gramMatrix R N μ * schurMatrix μ z =
  gramMatrix R N₁ μ * schurMatrix μ (wᴴ * z)`.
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

variable {R : Type*} [CommRing R] {N N₁ N₂ : ℕ} {μ μ₁ μ₂ ν : YoungDiagram}

/-- The Cartan product of Weyl module vectors `y` and `η` via a left inverse `L` and rectangular
matrices `g₁`, `g₂`. -/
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

/-- Adjoint formula for rectangular Schur matrices over a commutative star ring:
`(schurMatrix μ w)ᴴ * gramMatrix R N μ * schurMatrix μ z =
gramMatrix R N₁ μ * schurMatrix μ (wᴴ * z)`. -/
theorem conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix [StarRing R]
    (w : Matrix (Fin N) (Fin N₁) R) (z : Matrix (Fin N) (Fin N₂) R) :
    (schurMatrix μ w)ᴴ * gramMatrix R N μ * schurMatrix μ z =
      gramMatrix R N₁ μ * schurMatrix μ (wᴴ * z) := by
  have hw : (schurMatrix μ w)ᴴ = (schurMatrix μ (w.map star))ᵀ := by
    rw [Matrix.conjTranspose, Matrix.transpose_map]
    exact congrArg Matrix.transpose (schurMatrix_map μ (starRingEnd R) w).symm
  have hG : (schurMatrix μ (w.map star))ᵀ * gramMatrix R N μ =
      gramMatrix R N₁ μ * schurMatrix μ wᴴ := by
    simpa [Matrix.conjTranspose, Matrix.transpose_map, Matrix.transpose_transpose] using
      (gramMatrix_mul_schurMatrix (R := R) (μ := μ) wᴴ).symm
  rw [hw, hG, Matrix.mul_assoc, schurMatrix_mul]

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
      ← Matrix.mulVec_mulVec, hM_img]
    ext ⟨i₁, i₂⟩
    rw [schurMatrix_mul, schurMatrix_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    set a := schurMatrix μ₁ ι₁ *ᵥ y
    set b := schurMatrix μ₂ ι₂ *ᵥ η
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    ring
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
  classical
  have h_norm : ∀ {k : ℕ} {κ : YoungDiagram} (ι : Matrix (Fin N) (Fin k) R)
      (v : BoundedSSYT k κ → R), ιᴴ * ι = 1 →
      star (schurMatrix κ ι *ᵥ v) ⬝ᵥ gramMatrix R N κ *ᵥ (schurMatrix κ ι *ᵥ v) =
        star v ⬝ᵥ gramMatrix R k κ *ᵥ v := by
    intro k κ ι v hι
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      conjTranspose_schurMatrix_mul_gramMatrix_mul_schurMatrix, hι, schurMatrix_one, Matrix.mul_one]
  set a := schurMatrix μ₁ ι₁ *ᵥ y
  set b := schurMatrix μ₂ ι₂ *ᵥ η
  calc star (cartanProduct L ι₁ ι₂ y η) ⬝ᵥ gramMatrix R N ν *ᵥ cartanProduct L ι₁ ι₂ y η
    _ = star (M *ᵥ cartanProduct L ι₁ ι₂ y η) ⬝ᵥ
        (gramMatrix R N μ₁ ⊗ₖ gramMatrix R N μ₂) *ᵥ (M *ᵥ cartanProduct L ι₁ ι₂ y η) := by
      rw [← hM_gram, Matrix.mul_assoc, Matrix.star_mulVec, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    _ = (star a ⬝ᵥ gramMatrix R N μ₁ *ᵥ a) * (star b ⬝ᵥ gramMatrix R N μ₂ *ᵥ b) := by
      rw [hM_img]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type,
        Matrix.kroneckerMap_apply, star_mul', Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
      rw [← mul_mul_mul_comm]
      congr 1
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
      ring
    _ = (star y ⬝ᵥ gramMatrix R N₁ μ₁ *ᵥ y) * (star η ⬝ᵥ gramMatrix R N₂ μ₂ *ᵥ η) := by
      rw [h_norm ι₁ y hι₁, h_norm ι₂ η hι₂]

end TauCeti.DualWeylModule
