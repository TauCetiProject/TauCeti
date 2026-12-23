/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Bessel.SharedVectors

/-!
# Norm-one pairs under base change and diagonal conjugation

Norm-one pairs occur for `γ` from `j` (`TauCeti.BesselNormOnePairOccursFrom`) when the frame
`f = (e₀, …, e_{ϱ-1}, z)` and its image `γ f` share vectors `f x = γ f x'` with prescribed leading
coefficients `x b = c`, `x' b = 1` (`c * star c = 1`) for every `b ≥ j`
(`TauCeti.besselNormOnePairOccursFrom_iff_exists`). This property survives a ring map commuting with
the involutions (`TauCeti.BesselNormOnePairOccursFrom.map`) and conjugation `d⁻¹ γ d` by an
invertible diagonal matrix (`TauCeti.BesselNormOnePairOccursFrom.diagonal_mul_mul`). Together they
carry norm-one pairs of a rational point to its images at the infinite places, rescaled by a
diagonal change of basis.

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

section CommRing

variable {R : Type*} [CommRing R] [StarRing R]

/-- Unfolding `BesselNormOnePairOccursFrom` into shared vectors with prescribed leading
coefficients. -/
theorem besselNormOnePairOccursFrom_iff_exists {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R} :
    BesselNormOnePairOccursFrom j γ ↔ ∃ c : R, c * star c = 1 ∧ ∀ b : Fin (ϱ + 1), j ≤ b →
      ∃ x x' : Fin (ϱ + 1) → R,
        (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame *ᵥ x =
          γ.submatrix id besselFrame *ᵥ x' ∧ x b = c ∧
        x' b = 1 ∧ ∀ a, ¬ a ≤ b → x a = 0 ∧ x' a = 0 := by
  rw [besselNormOnePairOccursFrom_iff]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ forall₂_congr fun b _ ↦ ?_
  refine pairOccursInColumnsAt_iff_exists_sum_eq.trans ?_
  simp only [mulVec_eq_sum, op_smul_eq_smul]

end CommRing

variable {R S : Type*} [CommRing R] [StarRing R] [CommRing S] [StarRing S]

/-- Norm-one pairs survive a ring map commuting with the involutions. -/
theorem BesselNormOnePairOccursFrom.map {j : ℕ} {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R}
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
    ext k l
    simp [Matrix.one_apply, apply_ite f]
  ext i
  have h1 := RingHom.map_mulVec f
    ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) R).submatrix id besselFrame) x i
  have h2 := RingHom.map_mulVec f (γ.submatrix id besselFrame) x' i
  rw [hxx', hF] at h1
  rw [← h1, h2, Matrix.submatrix_map]

section Field

variable [Fintype κ] {K : Type*} [Field K]

private theorem submatrix_besselFrame_eq_mul (M : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K) :
    M.submatrix id besselFrame = M * (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id
      besselFrame := by
  ext r i
  simp [Matrix.mul_apply, Matrix.one_apply]

private theorem diagonal_mulVec_besselFrame (d : BesselIndex ϱ κ → K) (z : Fin (ϱ + 1) → K) :
    diagonal d *ᵥ
        ((1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ z) =
      (1 : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K).submatrix id besselFrame *ᵥ
        fun i ↦ d (besselFrame i) * z i := by
  ext r
  rw [mulVec_diagonal]
  simp only [mulVec, dotProduct, submatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : r = besselFrame i
  · subst h
    simp [Matrix.one_apply]
  · simp [h]

/-- Norm-one pairs from `j` survive conjugation by an invertible diagonal matrix. -/
theorem BesselNormOnePairOccursFrom.diagonal_mul_mul [StarRing K] {j : ℕ}
    {γ : Matrix (BesselIndex ϱ κ) (BesselIndex ϱ κ) K} (hγ : BesselNormOnePairOccursFrom j γ)
    {d : BesselIndex ϱ κ → K} (hd : ∀ i, d i ≠ 0) :
    BesselNormOnePairOccursFrom j (diagonal d⁻¹ * γ * diagonal d) := by
  obtain ⟨c, hc, h⟩ := besselNormOnePairOccursFrom_iff_exists.1 hγ
  refine besselNormOnePairOccursFrom_iff_exists.2 ⟨c, hc, fun b hb ↦ ?_⟩
  obtain ⟨x, x', hxx', hxb, hx'b, habove⟩ := h b hb
  have ht : ∀ i, d (besselFrame i) ≠ 0 := fun i ↦ hd _
  refine ⟨fun i ↦ d (besselFrame b) * (d (besselFrame i))⁻¹ * x i,
    fun i ↦ d (besselFrame b) * (d (besselFrame i))⁻¹ * x' i, ?_, by simp [hxb, ht b],
    by simp [hx'b, ht b], fun a ha ↦ by simp [(habove a ha).1, (habove a ha).2]⟩
  rw [submatrix_besselFrame_eq_mul (diagonal d⁻¹ * γ * diagonal d), ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, diagonal_mulVec_besselFrame]
  have hx'' :
      (fun i ↦ d (besselFrame i) * (d (besselFrame b) * (d (besselFrame i))⁻¹ * x' i)) =
      d (besselFrame b) • x' := by
    ext i
    field_simp [ht i]
    simp
  rw [hx'', mulVec_smul, mulVec_smul, mulVec_mulVec (M := γ), ← submatrix_besselFrame_eq_mul,
    ← hxx', ← mulVec_smul, diagonal_mulVec_besselFrame]
  congr 1
  ext i
  simp only [Pi.inv_apply, Pi.smul_apply, smul_eq_mul]
  ring

end Field

end TauCeti
