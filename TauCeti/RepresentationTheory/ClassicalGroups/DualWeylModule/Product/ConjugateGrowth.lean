/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.ConjugateGrowth
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.InnerProduct
public import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Product.CoefficientPoly
import TauCeti.Analysis.SpecialFunctions.Exp.FiniteProduct
import TauCeti.RepresentationTheory.ClassicalGroups.DualWeylModule.Gram.Norm

/-!
# Conjugate growth of Schur coefficient polynomials

For a finite family `μ : Φ → YoungDiagram` of Young diagrams and ranks `N`, `N'`, the Schur
coefficient polynomial `P_{A,ξ} = A ⬝ᵥ S_μ(X) *ᵥ ξ` (`TauCeti.DualWeylModule.prodSchurCoeffPoly`)
is a polynomial in the entries of `N' × N` matrices `X_τ`, one for each `τ : Φ`. When the
covector `A` has dual norm at most `1` for the Weyl Gram norm on `σ`-conjugates, the singular-value
bound for multi-place Schur matrices
(`TauCeti.DualWeylModule.exists_norm_ofCoords_prodSchurMatrix_mulVec_le`)
and the factorial power-product estimate (`Finset.sqrt_prod_pow_le_exp_of_sum_le`) give a conjugate
growth bound (`MvPolynomial.HasConjugateGrowth`) for `P_{A,ξ}` at any positive rate `L` and
logarithmic scale `u`, with exponent `schurGrowthExponent N μ L u` determined by the first `N`
row lengths of `μ`.

Combined with
`RingEquiv.norm_ofCoords_comp_le_of_forall_norm_map_dotProduct_le`,
which recovers the Weyl Gram norm of a conjugated vector from its pairings with dual-unit
covectors, this passes archimedean bounds on scalar jets of theta functions to operator norm bounds
on Schur jet matrices.

## Main definitions

* `TauCeti.DualWeylModule.schurGrowthExponent`: half the sum over `τ : Φ` and `i : Fin N` of
  `(μ τ).rowLen i / L + log ((μ τ).rowLen i)! + (μ τ).rowLen i * u`.

## Main results

* `TauCeti.DualWeylModule.hasConjugateGrowth_prodSchurCoeffPoly`: conjugate growth of
  `prodSchurCoeffPoly μ A ξ` in terms of `schurGrowthExponent` and `‖WeylCoord.ofCoords (σ ∘ ξ)‖`.

## Provenance

Adapted from `New.schurGrowthExponent` and `New.Parameters.hasConjugateGrowth_schurCoeffPoly` in
`src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) (Apache 2.0, Copyright 2026 Anthropic, PBC)
at revision `72fead102f663d5c7a407964a13dc0cf9d977207`. There the diagrams are given by column
counts of a lift weight and the places are those of a fixed CM field; here the index type and
diagrams are arbitrary, and no row-count bound on `μ` is assumed.
-/

public section
noncomputable section

open Finset Matrix MvPolynomial Real

namespace TauCeti.DualWeylModule

/-- The growth exponent `(∑ τ, ∑ i : Fin N, (l / L + log l! + l * u)) / 2` for the Schur
coefficient polynomials of shapes `μ : Φ → YoungDiagram` in source rank `N`, where
`l = (μ τ).rowLen i` is the length of row `i` at `τ`. -/
def schurGrowthExponent {Φ : Type*} [Fintype Φ] (N : ℕ) (μ : Φ → YoungDiagram) (L : ℕ)
    (u : ℝ) : ℝ :=
  (∑ τ : Φ, ∑ i : Fin N,
    (((μ τ).rowLen i : ℝ) / L + Real.log ((μ τ).rowLen i).factorial +
      (μ τ).rowLen i * u)) / 2

/-- Defining formula of `schurGrowthExponent`. -/
theorem schurGrowthExponent_def {Φ : Type*} [Fintype Φ] (N : ℕ) (μ : Φ → YoungDiagram) (L : ℕ)
    (u : ℝ) :
    schurGrowthExponent N μ L u =
      (∑ τ : Φ, ∑ i : Fin N,
        (((μ τ).rowLen i : ℝ) / L + Real.log ((μ τ).rowLen i).factorial +
          (μ τ).rowLen i * u)) / 2 :=
  (rfl)

/-- In rank `0` the Schur growth exponent is `0`. -/
@[simp]
theorem schurGrowthExponent_zero {Φ : Type*} [Fintype Φ] (μ : Φ → YoungDiagram) (L : ℕ) (u : ℝ) :
    schurGrowthExponent 0 μ L u = 0 := by
  simp [schurGrowthExponent_def]

/-- For the empty diagram at every place, the Schur growth exponent is `0`. -/
@[simp]
theorem schurGrowthExponent_bot {Φ : Type*} [Fintype Φ] (N : ℕ) (L : ℕ) (u : ℝ) :
    schurGrowthExponent N (fun _ : Φ ↦ ⊥) L u = 0 := by
  simp [schurGrowthExponent_def]

/-- **Conjugate growth of Schur coefficient polynomials.** If `A` has dual norm at most `1` for
the Weyl Gram norm on `σ`-conjugates, then for any positive rate `L` and logarithmic scale `u`,
the Schur coefficient polynomial `prodSchurCoeffPoly μ A ξ` has conjugate growth
`(exp u, L, schurGrowthExponent N μ L u, ‖WeylCoord.ofCoords (σ ∘ ξ)‖)` for `σ`. -/
theorem hasConjugateGrowth_prodSchurCoeffPoly {Φ : Type*} [Fintype Φ] [DecidableEq Φ]
    {N N' : ℕ} (μ : Φ → YoungDiagram) (σ : ℂ →+* ℂ)
    {A : (∀ τ, BoundedSSYT N' (μ τ)) → ℂ}
    (hA : ∀ η : (∀ τ, BoundedSSYT N' (μ τ)) → ℂ,
      ‖σ (A ⬝ᵥ η)‖ ≤ ‖WeylCoord.ofCoords (N := fun _ ↦ N') (σ ∘ η)‖)
    (ξ : (∀ τ, BoundedSSYT N (μ τ)) → ℂ) {L : ℕ} (hL : 0 < L) (u : ℝ) :
    (prodSchurCoeffPoly μ A ξ).HasConjugateGrowth σ (Real.exp u) L
      (schurGrowthExponent N μ L u) ‖WeylCoord.ofCoords (N := fun _ ↦ N) (σ ∘ ξ)‖ := by
  rw [hasConjugateGrowth_iff]
  intro z R hz
  let Z : Φ → Matrix (Fin N') (Fin N) ℂ := fun τ ↦ Matrix.of fun j i ↦ z (τ, j, i)
  let Zσ : Φ → Matrix (Fin N') (Fin N) ℂ := fun τ ↦ (Z τ).map σ
  have hmap : σ ∘ (prodSchurMatrix μ Z *ᵥ ξ) = prodSchurMatrix μ Zσ *ᵥ (σ ∘ ξ) := by
    funext T
    simpa only [Function.comp_apply, prodSchurMatrix_map, Zσ] using
      RingHom.map_mulVec σ (prodSchurMatrix μ Z) ξ T
  obtain ⟨ρ, hρ_nn, _, hρ_sum, hρ_le⟩ := exists_norm_ofCoords_prodSchurMatrix_mulVec_le μ Zσ
  have hsum : ∑ p : Φ × Fin N, ρ p.1 p.2 ≤ Real.exp u * (2 * L + 2) * R := by
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun τ _ ↦ hρ_sum τ).trans_le ?_
    simpa only [Zσ, Z, Matrix.map_apply, Matrix.of_apply, Fintype.sum_prod_type] using hz
  have hprod := Finset.sqrt_prod_pow_le_exp_of_sum_le (Finset.univ : Finset (Φ × Fin N))
    (fun p ↦ ρ p.1 p.2) (fun p ↦ (μ p.1).rowLen p.2) (Nat.cast_pos.mpr hL)
    (fun p _ ↦ hρ_nn p.1 p.2) hsum
  rw [Fintype.prod_prod_type, Fintype.sum_prod_type] at hprod
  calc ‖σ (eval z (prodSchurCoeffPoly μ A ξ))‖
      = ‖σ (A ⬝ᵥ prodSchurMatrix μ Z *ᵥ ξ)‖ := by rw [eval_prodSchurCoeffPoly]
    _ ≤ ‖WeylCoord.ofCoords (N := fun _ ↦ N') (prodSchurMatrix μ Zσ *ᵥ (σ ∘ ξ))‖ := by
          simpa only [hmap] using hA (prodSchurMatrix μ Z *ᵥ ξ)
    _ ≤ √(∏ τ, ∏ i : Fin N, ρ τ i ^ (μ τ).rowLen i) *
          ‖WeylCoord.ofCoords (N := fun _ ↦ N) (σ ∘ ξ)‖ := hρ_le (σ ∘ ξ)
    _ ≤ Real.exp (schurGrowthExponent N μ L u + L * R) *
          ‖WeylCoord.ofCoords (N := fun _ ↦ N) (σ ∘ ξ)‖ :=
          mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
    _ = ‖WeylCoord.ofCoords (N := fun _ ↦ N) (σ ∘ ξ)‖ *
          Real.exp (schurGrowthExponent N μ L u + L * R) := mul_comm _ _

end TauCeti.DualWeylModule
