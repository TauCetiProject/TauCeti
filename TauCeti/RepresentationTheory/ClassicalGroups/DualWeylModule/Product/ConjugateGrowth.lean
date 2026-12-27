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
(`TauCeti.DualWeylModule.exists_re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_submatrix_schurMatrix_le`)
and the factorial power-product estimate (`Finset.sqrt_prod_pow_le_exp_of_sum_le`) give a conjugate
growth bound (`MvPolynomial.HasConjugateGrowth`) for `P_{A,ξ}` at any positive rate `L` and
logarithmic scale `u`, with exponent `schurGrowthExponent N μ L u` determined by the first `N`
row lengths of `μ`.

Combined with
`TauCeti.DualWeylModule.WeylCoord.norm_ofCoords_comp_le_of_forall_norm_map_dotProduct_le`,
which recovers the Weyl Gram norm of a conjugated vector from its pairings with dual-unit
covectors, this passes archimedean bounds on scalar jets of theta functions to operator norm bounds
on Schur jet matrices.

## Main definitions

* `TauCeti.DualWeylModule.schurGrowthExponent`: half the sum over `τ : Φ` and `i : Fin N` of
  `(μ τ).rowLen i / L + log ((μ τ).rowLen i)! + (μ τ).rowLen i * u`.

## Main results

* `TauCeti.DualWeylModule.WeylCoord.norm_ofCoords_comp_le_of_forall_norm_map_dotProduct_le`:
  recovering `‖WeylCoord.ofCoords (σ ∘ ζ)‖` from pairings `σ (A ⬝ᵥ ζ)` with dual-unit covectors.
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
open scoped InnerProductSpace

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

/-- **Dual characterization of the Weyl Gram norm on conjugates.** If every covector `A` of dual
norm at most `1` on `σ`-conjugates satisfies `‖σ (A ⬝ᵥ ζ)‖ ≤ K`, then
`‖WeylCoord.ofCoords (σ ∘ ζ)‖ ≤ K`. -/
theorem WeylCoord.norm_ofCoords_comp_le_of_forall_norm_map_dotProduct_le
    {Φ : Type*} [Fintype Φ] [DecidableEq Φ] {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    (σ : ℂ ≃+* ℂ) (ζ : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) {K : ℝ}
    (hζ : ∀ A : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ,
      (∀ η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ,
        ‖σ (A ⬝ᵥ η)‖ ≤ ‖WeylCoord.ofCoords (N := N) (σ ∘ η)‖) →
      ‖σ (A ⬝ᵥ ζ)‖ ≤ K) :
    ‖WeylCoord.ofCoords (N := N) (σ ∘ ζ)‖ ≤ K := by
  set u : WeylCoord N μ := WeylCoord.ofCoords (σ ∘ ζ)
  by_cases hu : u = 0
  · rw [hu, norm_zero]
    simpa only [zero_dotProduct, map_zero, norm_zero] using
      hζ 0 fun _ ↦ by simp only [zero_dotProduct, map_zero, norm_zero, norm_nonneg]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let A : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ :=
      σ.symm ∘ ((‖u‖ : ℂ)⁻¹ • (star u.coords ᵥ* prodGramMatrix ℂ N μ))
    have hA_dot (η : (∀ τ, BoundedSSYT (N τ) (μ τ)) → ℂ) :
        σ (A ⬝ᵥ η) = (‖u‖ : ℂ)⁻¹ * ⟪u, WeylCoord.ofCoords (σ ∘ η)⟫_ℂ := by
      have hσA : σ ∘ A = (‖u‖ : ℂ)⁻¹ • (star u.coords ᵥ* prodGramMatrix ℂ N μ) := by
        funext i
        exact σ.apply_symm_apply _
      rw [show σ (A ⬝ᵥ η) = (σ ∘ A) ⬝ᵥ (σ ∘ η) by
            simp only [dotProduct, map_sum, map_mul, Function.comp_apply],
        hσA, smul_dotProduct, smul_eq_mul, ← dotProduct_mulVec, WeylCoord.inner_eq,
        WeylCoord.toCoords_apply, WeylCoord.toCoords_apply]
    have hA : ∀ η, ‖σ (A ⬝ᵥ η)‖ ≤ ‖WeylCoord.ofCoords (N := N) (σ ∘ η)‖ := fun η ↦ by
      rw [hA_dot η, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      calc ‖u‖⁻¹ * ‖⟪u, WeylCoord.ofCoords (N := N) (σ ∘ η)⟫_ℂ‖
          ≤ ‖u‖⁻¹ * (‖u‖ * ‖WeylCoord.ofCoords (N := N) (σ ∘ η)‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (inv_nonneg.mpr hu_pos.le)
        _ = ‖WeylCoord.ofCoords (N := N) (σ ∘ η)‖ := inv_mul_cancel_left₀ hu_pos.ne' _
    have hK := hζ A hA
    rw [hA_dot ζ, inner_self_eq_norm_sq_to_K, norm_mul, norm_inv, norm_pow,
      Complex.norm_real, RCLike.norm_ofReal, Real.norm_of_nonneg hu_pos.le,
      abs_of_nonneg hu_pos.le, sq, inv_mul_cancel_left₀ hu_pos.ne'] at hK
    exact hK

-- Specialize the multi-place singular-value bound to `d = 0` and express it in `WeylCoord` norm.
private theorem exists_norm_ofCoords_prodSchurMatrix_mulVec_le {Φ : Type*} [Fintype Φ]
    [DecidableEq Φ] {N N' : ℕ} (μ : Φ → YoungDiagram) (hμ : ∀ τ, (μ τ).colLen 0 ≤ N)
    (Z : Φ → Matrix (Fin N') (Fin N) ℂ) :
    ∃ ρ : Φ → Fin N → ℝ, (∀ τ i, 0 ≤ ρ τ i) ∧
      (∀ τ, ∑ i, ρ τ i = ∑ a, ∑ b, ‖Z τ a b‖ ^ 2) ∧
      ∀ ξ : (∀ τ, BoundedSSYT N (μ τ)) → ℂ,
        ‖WeylCoord.ofCoords (N := fun _ ↦ N') (prodSchurMatrix μ Z *ᵥ ξ)‖ ≤
          √(∏ p : Φ × Fin N, ρ p.1 p.2 ^ (μ p.1).rowLen p.2) *
            ‖WeylCoord.ofCoords (N := fun _ ↦ N) ξ‖ := by
  obtain ⟨ρ, hρ_nn, _, hρ_sum, hρ_le⟩ :=
    exists_re_star_dotProduct_kroneckerPi_gramMatrix_mulVec_submatrix_schurMatrix_le
      (N := fun _ ↦ N) (N' := fun _ ↦ N') (μ := μ) (ν := μ) (d := fun _ ↦ 0)
      hμ hμ (fun _ _ _ ↦ (Nat.add_zero _).symm) Z
  have hsub (τ : Φ) : (schurMatrix (μ τ) (Z τ)).submatrix id
      (BoundedSSYT.fullColumnsEquiv (hμ τ) (hμ τ) (fun _ _ ↦ (Nat.add_zero _).symm)).symm =
      schurMatrix (μ τ) (Z τ) := by
    ext T U
    have hU : (BoundedSSYT.fullColumnsEquiv (hμ τ) (hμ τ)
        (fun _ _ ↦ (Nat.add_zero _).symm)).symm U = U := by
      apply Subtype.ext
      ext i j
      simp [BoundedSSYT.fullColumnsEquiv_symm_apply_val]
    simp [hU]
  refine ⟨ρ, hρ_nn, hρ_sum, fun ξ ↦ ?_⟩
  have hle := hρ_le ξ
  simp only [hsub, ← prodSchurMatrix_def, ← prodGramMatrix_def] at hle
  have hsq : ‖WeylCoord.ofCoords (N := fun _ ↦ N') (prodSchurMatrix μ Z *ᵥ ξ)‖ ^ 2 ≤
      (∏ p : Φ × Fin N, ρ p.1 p.2 ^ (μ p.1).rowLen p.2) *
        ‖WeylCoord.ofCoords (N := fun _ ↦ N) ξ‖ ^ 2 := by
    simpa only [WeylCoord.norm_sq_eq, WeylCoord.toCoords_apply, Fintype.prod_prod_type] using hle
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Finset.prod_nonneg fun p _ ↦
    pow_nonneg (hρ_nn p.1 p.2) _), Real.sqrt_sq (norm_nonneg _)] at h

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
  by_cases hμ : ∀ τ, (μ τ).colLen 0 ≤ N
  · let Z : Φ → Matrix (Fin N') (Fin N) ℂ := fun τ ↦ Matrix.of fun j i ↦ z (τ, j, i)
    let Zσ : Φ → Matrix (Fin N') (Fin N) ℂ := fun τ ↦ (Z τ).map σ
    have hmap : σ ∘ (prodSchurMatrix μ Z *ᵥ ξ) = prodSchurMatrix μ Zσ *ᵥ (σ ∘ ξ) := by
      funext T
      simpa only [Function.comp_apply, prodSchurMatrix_map, Zσ] using
        RingHom.map_mulVec σ (prodSchurMatrix μ Z) ξ T
    obtain ⟨ρ, hρ_nn, hρ_sum, hρ_le⟩ := exists_norm_ofCoords_prodSchurMatrix_mulVec_le μ hμ Zσ
    have hsum : ∑ p : Φ × Fin N, ρ p.1 p.2 ≤ Real.exp u * (2 * L + 2) * R := by
      rw [Fintype.sum_prod_type]
      refine (Finset.sum_congr rfl fun τ _ ↦ hρ_sum τ).trans_le ?_
      simpa only [Zσ, Z, Matrix.map_apply, Matrix.of_apply, Fintype.sum_prod_type] using hz
    have hprod := Finset.sqrt_prod_pow_le_exp_of_sum_le (Finset.univ : Finset (Φ × Fin N))
      (fun p ↦ ρ p.1 p.2) (fun p ↦ (μ p.1).rowLen p.2) (Nat.cast_pos.mpr hL)
      (fun p _ ↦ hρ_nn p.1 p.2) hsum
    rw [Fintype.sum_prod_type] at hprod
    calc ‖σ (eval z (prodSchurCoeffPoly μ A ξ))‖
        = ‖σ (A ⬝ᵥ prodSchurMatrix μ Z *ᵥ ξ)‖ := by rw [eval_prodSchurCoeffPoly]
      _ ≤ ‖WeylCoord.ofCoords (N := fun _ ↦ N') (prodSchurMatrix μ Zσ *ᵥ (σ ∘ ξ))‖ := by
            simpa only [hmap] using hA (prodSchurMatrix μ Z *ᵥ ξ)
      _ ≤ √(∏ p : Φ × Fin N, ρ p.1 p.2 ^ (μ p.1).rowLen p.2) *
            ‖WeylCoord.ofCoords (N := fun _ ↦ N) (σ ∘ ξ)‖ := hρ_le (σ ∘ ξ)
      _ ≤ Real.exp (schurGrowthExponent N μ L u + L * R) *
            ‖WeylCoord.ofCoords (N := fun _ ↦ N) (σ ∘ ξ)‖ :=
            mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      _ = ‖WeylCoord.ofCoords (N := fun _ ↦ N) (σ ∘ ξ)‖ *
            Real.exp (schurGrowthExponent N μ L u + L * R) := mul_comm _ _
  · have : IsEmpty (∀ τ, BoundedSSYT N (μ τ)) :=
      BoundedSSYT.isEmpty_pi_of_not_forall_colLen_le hμ
    have hzero : prodSchurCoeffPoly μ A ξ = 0 := by
      simp [prodSchurCoeffPoly_eq_sum]
    rw [hzero, map_zero, map_zero, norm_zero]
    positivity

end TauCeti.DualWeylModule
