/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AdelicFrame.RationalVectors
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrthogonalSum
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.SignedSpace

/-!
# Rational vectors of an orthogonal sum

Let `V₁` and `V₂` be hermitian spaces with an adelic frame over a CM field `E`, and `V₁ ⊕ V₂`
their orthogonal sum (`TauCeti.FramedHermitianSpace.sum`). The frame of `V₁ ⊕ V₂` is block
diagonal, so the rational vectors of `V₁ ⊕ V₂` are those of `V₁` and of `V₂`, joined along the
splitting `𝔸^{n₁} × 𝔸^{n₂} ≃ 𝔸^{n₁ ⊕ n₂}` (`TauCeti.adelicSplitEquiv`). The same coordinatewise
splitting holds for the signed spaces `FramedHermitianSpace.signed E ν hν s` along any bijection
`e : n₁ ⊕ n₂ ≃ n` with `s ∘ e = Sum.elim s₁ s₂`.

## Main results

* `TauCeti.FramedHermitianSpace.rationalVectors_sum`: the rational vectors of `V₁ ⊕ V₂` split as
  those of `V₁` and `V₂`.
* `TauCeti.FramedHermitianSpace.rationalVectors_signed_split`: coordinatewise splitting of the
  rational vectors of `FramedHermitianSpace.signed E ν hν s`.
-/

public section

open Matrix NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {n₁ n₂ : Type*} [Fintype n₁] [DecidableEq n₁] [Fintype n₂] [DecidableEq n₂]
  {s₁ : n₁ → ℤˣ} {s₂ : n₂ → ℤˣ} (V₁ : FramedHermitianSpace E s₁) (V₂ : FramedHermitianSpace E s₂)

/-- **The rational vectors of an orthogonal sum split**: the rational vector of `Sum.elim γ₁ γ₂`
for `V₁ ⊕ V₂` joins the rational vectors of `γ₁` for `V₁` and of `γ₂` for `V₂` along the
splitting `𝔸^{n₁} × 𝔸^{n₂} ≃ 𝔸^{n₁ ⊕ n₂}`. -/
theorem rationalVectors_sum (γ₁ : n₁ → E) (γ₂ : n₂ → E) :
    (V₁.sum V₂).rationalVectors (Sum.elim γ₁ γ₂) =
      adelicSplitEquiv E (Equiv.refl _) (V₁.rationalVectors γ₁, V₂.rationalVectors γ₂) := by
  ext (i | i) <;> simp [rationalVectors_apply, ← map_inv, coe_fromBlocksGL,
    Matrix.fromBlocks_mulVec, Function.comp_def]

/-- **The rational vectors of a signed space split coordinatewise** along any bijection
`e : n₁ ⊕ n₂ ≃ n` with `s ∘ e = Sum.elim s₁ s₂`. -/
theorem rationalVectors_signed_split {n : Type*} [Fintype n] [DecidableEq n] {ν : 𝔸ᶠ[E]}
    (hν : star ν * ν = -1) {s : n → ℤˣ} (e : n₁ ⊕ n₂ ≃ n) (hs : s ∘ e = Sum.elim s₁ s₂)
    (p : (n₁ → E) × (n₂ → E)) :
    (signed E ν hν s).rationalVectors
        (((Equiv.sumArrowEquivProdArrow n₁ n₂ E).symm.trans (Equiv.arrowCongr e (Equiv.refl E)))
          p) =
      adelicSplitEquiv E e
        ((signed E ν hν s₁).rationalVectors p.1, (signed E ν hν s₂).rationalVectors p.2) := by
  have hinv_s (γ : n → E) (i : n) :
      ((signed E ν hν s).rationalVectors γ).2 i =
        (star (if s i = 1 then (1 : 𝔸ᶠ[E]) else ν) * ((s i : ℤ) : 𝔸ᶠ[E])) *
          algebraMap E 𝔸ᶠ[E] (γ i) := by
    have hstar := congrArg star (signed E ν hν s).star_inv_frame_snd
    rw [star_star, star_mul, gram_signed, val_frame_snd_signed, diagonal_map (map_zero _),
      Matrix.star_eq_conjTranspose, diagonal_conjTranspose, Matrix.star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal] at hstar
    rw [rationalVectors_apply, hstar]
    dsimp only
    rw [mulVec_diagonal]
    simp [map_intCast]
  have hinv₁ (γ : n₁ → E) (i : n₁) :
      ((signed E ν hν s₁).rationalVectors γ).2 i =
        (star (if s₁ i = 1 then (1 : 𝔸ᶠ[E]) else ν) * ((s₁ i : ℤ) : 𝔸ᶠ[E])) *
          algebraMap E 𝔸ᶠ[E] (γ i) := by
    have hstar := congrArg star (signed E ν hν s₁).star_inv_frame_snd
    rw [star_star, star_mul, gram_signed, val_frame_snd_signed, diagonal_map (map_zero _),
      Matrix.star_eq_conjTranspose, diagonal_conjTranspose, Matrix.star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal] at hstar
    rw [rationalVectors_apply, hstar]
    dsimp only
    rw [mulVec_diagonal]
    simp [map_intCast]
  have hinv₂ (γ : n₂ → E) (i : n₂) :
      ((signed E ν hν s₂).rationalVectors γ).2 i =
        (star (if s₂ i = 1 then (1 : 𝔸ᶠ[E]) else ν) * ((s₂ i : ℤ) : 𝔸ᶠ[E])) *
          algebraMap E 𝔸ᶠ[E] (γ i) := by
    have hstar := congrArg star (signed E ν hν s₂).star_inv_frame_snd
    rw [star_star, star_mul, gram_signed, val_frame_snd_signed, diagonal_map (map_zero _),
      Matrix.star_eq_conjTranspose, diagonal_conjTranspose, Matrix.star_eq_conjTranspose,
      diagonal_conjTranspose, diagonal_mul_diagonal] at hstar
    rw [rationalVectors_apply, hstar]
    dsimp only
    rw [mulVec_diagonal]
    simp [map_intCast]
  rcases p with ⟨p₁, p₂⟩
  rw [adelicSplitEquiv_apply]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
  · obtain ⟨j, rfl⟩ := e.surjective i
    cases j <;> simp [rationalVectors_apply, frame_fst_signed,
      Equiv.sumArrowEquivProdArrow_symm_apply_inl, Equiv.sumArrowEquivProdArrow_symm_apply_inr]
  · obtain ⟨j, rfl⟩ := e.surjective i
    have hsj : s (e j) = Sum.elim s₁ s₂ j := congrFun hs j
    cases j with
    | inl i₁ =>
      simp [hinv_s, hinv₁, hsj, Equiv.sumArrowEquivProdArrow_symm_apply_inl]
    | inr i₂ =>
      simp [hinv_s, hinv₂, hsj, Equiv.sumArrowEquivProdArrow_symm_apply_inr]

end TauCeti.FramedHermitianSpace
