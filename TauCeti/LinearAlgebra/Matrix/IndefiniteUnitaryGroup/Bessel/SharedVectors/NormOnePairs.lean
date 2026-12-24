/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors.Basic
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.FramePerp

/-!
# Norm-one pairs under base change and diagonal conjugation

Norm-one pairs occur for `γ` from `j` (`TauCeti.BesselNormOnePairOccursFrom`) when the frame
`f = (e₀, …, e_{ϱ-1}, z)` and its image `γ f` share vectors `f x = γ f x'` with prescribed leading
coefficients `x b = c`, `x' b = 1` (`c * star c = 1`) for every `b ≥ j`
(`TauCeti.besselNormOnePairOccursFrom_iff_exists`). This property survives a ring map commuting with
the involutions (`TauCeti.BesselNormOnePairOccursFrom.map`) and conjugation `d⁻¹ γ d` by an
invertible diagonal matrix (`TauCeti.BesselNormOnePairOccursFrom.diagonal_inv_mul_mul_diagonal`).
Together they carry norm-one pairs of a rational point to its images at the infinite places,
rescaled by a diagonal change of basis.

## References

* `New.NormOnePairOccursFrom.ratToInf` (`src/New/Spanning/Unfolding/Terms.lean`) of
  leanprover-community/riemann-hypothesis at `bc0e48a9c6`
  (https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, Copyright 2026
  Anthropic, PBC, descended from https://github.com/lsernau/grh-lean).
-/

public section

open Matrix

namespace TauCeti

variable {ϱ : ℕ} {κ : Type*} [DecidableEq κ]

/-- Norm-one pairs survive a ring map commuting with the involutions. -/
theorem BesselNormOnePairOccursFrom.map {R S : Type*} [CommRing R] [StarRing R] [CommRing S]
    [StarRing S] {j : ℕ} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
    (hγ : BesselNormOnePairOccursFrom j γ) (f : R →+* S) (hf : ∀ r, f (star r) = star (f r)) :
    BesselNormOnePairOccursFrom j (γ.map f) := by
  obtain ⟨c, hc, h⟩ := besselNormOnePairOccursFrom_iff_exists.1 hγ
  refine besselNormOnePairOccursFrom_iff_exists.2
    ⟨f c, by rw [← hf, ← map_mul, hc, map_one], fun b hb ↦ ?_⟩
  obtain ⟨x, x', hxx', hxb, hx'b, habove⟩ := h b hb
  refine ⟨f ∘ x, f ∘ x', ?_, by simp [hxb], by simp [hx'b],
    fun a ha ↦ by simp [(habove a ha).1, (habove a ha).2]⟩
  have hF : ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame).map f =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) S).submatrix id besselFrame := by
    rw [← Matrix.submatrix_map, Matrix.map_one f (map_zero f) (map_one f)]
  ext i
  have h1 := RingHom.map_mulVec f
    ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame) x i
  have h2 := RingHom.map_mulVec f (γ.submatrix id besselFrame) x' i
  rw [hxx', hF] at h1
  rw [← h1, h2, Matrix.submatrix_map]

section Field

variable [Fintype κ] {K : Type*} [Field K]

/-- The frame columns of `d⁻¹ γ d` applied to `y` are `d⁻¹` times the frame columns of `γ` applied
to `y` rescaled by `d` at the frame indices. -/
private theorem submatrix_diagonal_inv_mul_mul_diagonal_mulVec
    (γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) (d : BesselIndex ϱ κ → K)
    (y : Fin (ϱ + 1) → K) :
    (diagonal d⁻¹ * γ * diagonal d).submatrix id besselFrame *ᵥ y =
      diagonal d⁻¹ *ᵥ (γ.submatrix id besselFrame *ᵥ fun i ↦ d (besselFrame i) * y i) := by
  have hD : diagonal (d ∘ besselFrame) *ᵥ y = fun i ↦ d (besselFrame i) * y i :=
    funext fun i ↦ mulVec_diagonal _ _ i
  rw [← mul_besselFrameMatrix, ← mul_besselFrameMatrix, Matrix.mul_assoc,
    diagonal_mul_besselFrameMatrix, ← hD, mulVec_mulVec, mulVec_mulVec]
  simp only [Matrix.mul_assoc]

/-- Norm-one pairs from `j` survive the conjugation `d⁻¹ γ d` by an invertible diagonal matrix. -/
theorem BesselNormOnePairOccursFrom.diagonal_inv_mul_mul_diagonal [StarRing K] {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (hγ : BesselNormOnePairOccursFrom j γ)
    {d : BesselIndex ϱ κ → K} (hd : ∀ i, d i ≠ 0) :
    BesselNormOnePairOccursFrom j (diagonal d⁻¹ * γ * diagonal d) := by
  obtain ⟨c, hc, h⟩ := besselNormOnePairOccursFrom_iff_exists.1 hγ
  refine besselNormOnePairOccursFrom_iff_exists.2 ⟨c, hc, fun b hb ↦ ?_⟩
  obtain ⟨x, x', hxx', hxb, hx'b, habove⟩ := h b hb
  have ht : ∀ i, d (besselFrame i) ≠ 0 := fun i ↦ hd _
  -- The coefficients are rescaled by `d (f b) / d (f i)`, so that `d` brings them back to
  -- `d (f b)` times the old ones.
  have hscale (z : Fin (ϱ + 1) → K) :
      (fun i ↦ d (besselFrame i) * (d (besselFrame b) * (d (besselFrame i))⁻¹ * z i)) =
        d (besselFrame b) • z := by
    ext i
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp [ht i]
  have h_one : diagonal d⁻¹ * 1 * diagonal d = (1 : Matrix (BesselIndex ϱ κ) _ K) := by
    rw [Matrix.mul_one, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun i ↦ inv_mul_cancel₀ (hd i))
  refine ⟨fun i ↦ d (besselFrame b) * (d (besselFrame i))⁻¹ * x i,
    fun i ↦ d (besselFrame b) * (d (besselFrame i))⁻¹ * x' i, ?_, by simp [hxb, ht b],
    by simp [hx'b, ht b], fun a ha ↦ by simp [(habove a ha).1, (habove a ha).2]⟩
  -- Both sides are `d⁻¹` times `d (f b)` times the shared vector of `γ`.
  conv_lhs => rw [← h_one]
  rw [submatrix_diagonal_inv_mul_mul_diagonal_mulVec,
    submatrix_diagonal_inv_mul_mul_diagonal_mulVec, hscale, hscale,
    mulVec_smul ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame), hxx',
    ← mulVec_smul]

end Field

end TauCeti
