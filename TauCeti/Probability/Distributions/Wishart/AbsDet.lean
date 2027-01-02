/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Wishart.Agreement
public import TauCeti.Probability.Distributions.Wishart.HasLaw

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.Probability.HasLaw

/-!
# The mean absolute determinant of a square Gaussian matrix

Let `Z` be the random `p × p` matrix whose rows `X 0, …, X (p - 1)` are independent centred
Gaussian vectors with a common positive-semidefinite covariance `S`. This file computes

`E |det Z| = √(2 ^ p * det S) * Γ((p + 1) / 2) / √π`.

Since `Γ(1 / 2) = √π`, this is the classical `2 ^ (p / 2) * √(det S) * Γ((p + 1) / 2) / Γ(1 / 2)`.
For standard normal entries (`S = 1`) it is `√(2 / π)`, `1`, `2 √(2 / π)` and `3` in dimensions
`1` to `4`.

The Gram sum `Zᵀ Z = ∑ r, X r (X r)ᵀ` has the Gaussian-Gram Wishart law of degree `p` and scale
`S`, and `|det Z| = (det (Zᵀ Z)) ^ (1 / 2)`. For a positive-definite `S` that law is the nonsingular
Wishart law, whose determinant moment of order `1 / 2` is
`2 ^ (p / 2) * (det S) ^ (1 / 2) * Γ_p((p + 1) / 2) / Γ_p(p / 2)`; the ratio of multivariate Gamma
values telescopes to `Γ((p + 1) / 2) / Γ(1 / 2)`
(`TauCeti.multivariateGamma_add_half_mul_Gamma`). For a singular `S` the Gram sum has rank below
`p` almost surely, so both sides vanish.

The mean absolute determinant is the conditional mean of the Jacobian in the Kac–Rice formula for
the common zeros of `p` independent, identically distributed centred Gaussian functions of `p`
variables: after regression on the values, the rows of the derivative matrix are independent centred
Gaussian vectors with a common covariance, and this is the factor that turns the Kac–Rice integrand
into the Edelman–Kostlan density for systems.

## Main results

* `TauCeti.Probability.integral_abs_det_gaussian` — the mean absolute determinant.
* `TauCeti.Probability.integral_abs_det_stdGaussian` — the same for standard normal entries.
* `TauCeti.Probability.integrable_abs_det_gaussian` — the absolute determinant is integrable.
* `TauCeti.Probability.lintegral_abs_det_gaussian` — the same mean as a lower integral.
* `TauCeti.Probability.lintegral_abs_det_gaussian_smul` — the lower integral for rows with
  proportional covariances `c r • S`.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Section 3.2, for the
  moments of the determinant of a Wishart matrix.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real

namespace TauCeti.Probability

variable {p : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {S : Matrix (Fin p) (Fin p) ℝ} {X : Fin p → Ω → EuclideanSpace ℝ (Fin p)}

/-- The absolute determinant of a square family is the square root of the determinant of its Gram
sum. -/
private theorem abs_det_eq_sqrt_det_wishartGram (x : Fin p → EuclideanSpace ℝ (Fin p)) :
    |(Matrix.of fun r i ↦ x r i).det| = √(wishartGram x : Matrix (Fin p) (Fin p) ℝ).det := by
  rw [det_coe_wishartGram, Real.sqrt_sq_eq_abs]

/-- The nondegenerate case: through the nonsingular Wishart law of the Gram sum. -/
private theorem integral_abs_det_gaussian_of_posDef (hS : S.PosDef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian 0 S) P) (hindep : iIndepFun X P) :
    ∫ ω, |(Matrix.of fun r i ↦ X r ω i).det| ∂P =
      √(2 ^ p * S.det) * Real.Gamma ((p + 1) / 2) / √π := by
  have hmom := (hasLaw_wishartGram_gaussian_nonsingularWishartMeasure hS le_rfl hX
    hindep).integral_rpow_det_nonsingularWishartMeasure hS (by linarith)
    (q := 1 / 2) (by linarith)
  have hΓ := multivariateGamma_add_half_mul_Gamma p (p / 2)
  rw [show (p : ℝ) / 2 - ((p : ℝ) - 1) / 2 = 1 / 2 by ring, Gamma_one_half_eq,
    Real.sqrt_eq_rpow] at hΓ
  have hne : multivariateGamma p ((p : ℝ) / 2) ≠ 0 := multivariateGamma_ne_zero (by linarith)
  simp_rw [abs_det_eq_sqrt_det_wishartGram, Real.sqrt_eq_rpow, hmom]
  rw [Real.mul_rpow (by positivity) hS.det_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
    show ((p : ℝ) + 1) / 2 = p / 2 + 1 / 2 by ring, div_eq_div_iff hne (by positivity)]
  linear_combination 2 ^ ((p : ℝ) * (1 / 2)) * S.det ^ (1 / 2 : ℝ) * hΓ

/-- The degenerate case: if `S` is not positive definite, the Gram sum is almost surely singular,
so `det Z = 0` almost surely. -/
private theorem ae_det_eq_zero_of_not_posDef (hpd : ¬ S.PosDef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian 0 S) P) (hindep : iIndepFun X P) :
    ∀ᵐ ω ∂P, (Matrix.of fun r i ↦ X r ω i).det = 0 := by
  have hW := hasLaw_wishartGram_gaussian hX hindep
  by_cases hpsd : S.PosSemidef
  · have hdet : S.det = 0 := not_not.1 fun hne ↦ hpd (hpsd.posDef_iff_det_ne_zero.2 hne)
    have hS : S.rank < p := lt_of_le_of_ne S.rank_le_width fun h ↦
      (S.rank_eq_card_iff_det_ne_zero.1 (h.trans (Fintype.card_fin p).symm)) hdet
    filter_upwards [hW.ae (ae_rank_le_wishartGramMeasure p S)] with ω hω
    have hgram : (wishartGram fun r ↦ X r ω : Matrix (Fin p) (Fin p) ℝ).det = 0 :=
      not_not.1 fun hne ↦ (hω.trans_lt ((min_le_right _ _).trans_lt hS)).ne
        (((Matrix.rank_eq_card_iff_det_ne_zero _).2 hne).trans (Fintype.card_fin p))
    rwa [det_coe_wishartGram, sq_eq_zero_iff] at hgram
  · have : Nonempty (Fin p) := not_isEmpty_iff.1 fun _ ↦
      hpsd (Subsingleton.elim S 0 ▸ Matrix.PosSemidef.zero)
    have h0 : ∀ᵐ A ∂wishartGramMeasure p S, A = 0 := by
      rw [wishartGramMeasure_of_not_posSemidef p hpsd, ae_dirac_eq]
      exact Filter.eventually_pure.2 rfl
    filter_upwards [hW.ae h0] with ω hω
    have hgram := det_coe_wishartGram fun r ↦ X r ω
    rwa [hω, ZeroMemClass.coe_zero, Matrix.det_zero, eq_comm, sq_eq_zero_iff] at hgram

/-- **The mean absolute determinant of a square Gaussian matrix.** If the rows `X 0, …, X (p - 1)`
of a random `p × p` matrix are independent centred Gaussian vectors with a common
positive-semidefinite covariance `S`, then
`E |det Z| = √(2 ^ p * det S) * Γ((p + 1) / 2) / √π`. Both sides vanish when `S` is singular. -/
theorem integral_abs_det_gaussian (hS : S.PosSemidef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian 0 S) P) (hindep : iIndepFun X P) :
    ∫ ω, |(Matrix.of fun r i ↦ X r ω i).det| ∂P =
      √(2 ^ p * S.det) * Real.Gamma ((p + 1) / 2) / √π := by
  by_cases hpd : S.PosDef
  · exact integral_abs_det_gaussian_of_posDef hpd hX hindep
  · have hdet : S.det = 0 := by
      by_contra hne
      exact hpd (hS.posDef_iff_det_ne_zero.2 hne)
    rw [hdet, mul_zero, Real.sqrt_zero, zero_mul, zero_div]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_det_eq_zero_of_not_posDef hpd hX hindep] with ω hω
    simp [hω]

/-- **The mean absolute determinant of a standard Gaussian matrix.** If the rows
`X 0, …, X (p - 1)` of a random `p × p` matrix are independent with law `stdGaussian`, that is, its
entries are independent standard normal variables, then
`E |det Z| = √(2 ^ p) * Γ((p + 1) / 2) / √π`. -/
theorem integral_abs_det_stdGaussian
    (hX : ∀ r, HasLaw (X r) (stdGaussian (EuclideanSpace ℝ (Fin p))) P) (hindep : iIndepFun X P) :
    ∫ ω, |(Matrix.of fun r i ↦ X r ω i).det| ∂P = √(2 ^ p) * Real.Gamma ((p + 1) / 2) / √π := by
  simpa using integral_abs_det_gaussian (S := 1) Matrix.PosSemidef.one (by simpa using hX) hindep

/-- The absolute determinant of a square matrix with independent centred Gaussian rows of a common
covariance is integrable. -/
theorem integrable_abs_det_gaussian
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian 0 S) P) (hindep : iIndepFun X P) :
    Integrable (fun ω ↦ |(Matrix.of fun r i ↦ X r ω i).det|) P := by
  by_cases hpd : S.PosDef
  · refine Integrable.of_integral_ne_zero ?_
    rw [integral_abs_det_gaussian hpd.posSemidef hX hindep]
    have : 0 < Real.Gamma ((p + 1) / 2) := Real.Gamma_pos_of_pos (by positivity)
    have : 0 < S.det := hpd.det_pos
    positivity
  · refine (integrable_zero Ω ℝ P).congr ?_
    filter_upwards [ae_det_eq_zero_of_not_posDef hpd hX hindep] with ω hω
    simp [hω]

/-- **The mean absolute determinant of a square Gaussian matrix, as a lower integral.** This is
`TauCeti.Probability.integral_abs_det_gaussian` for the `ℝ≥0∞`-valued mean, the form in which the
Kac–Rice formula takes the conditional mean of the Jacobian. -/
theorem lintegral_abs_det_gaussian (hS : S.PosSemidef)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian 0 S) P) (hindep : iIndepFun X P) :
    ∫⁻ ω, ENNReal.ofReal |(Matrix.of fun r i ↦ X r ω i).det| ∂P =
      ENNReal.ofReal (√(2 ^ p * S.det) * Real.Gamma ((p + 1) / 2) / √π) := by
  rw [← integral_abs_det_gaussian hS hX hindep, ofReal_integral_eq_lintegral_ofReal
    (integrable_abs_det_gaussian hX hindep) (ae_of_all _ fun _ ↦ abs_nonneg _)]

/-- **The mean absolute determinant for rows with proportional covariances.** If the rows
`X 0, …, X (p - 1)` are independent centred Gaussian vectors, `X r` with covariance `c r • S` for
`c r ≥ 0` and a positive-semidefinite `S`, then
`E |det Z| = √(2 ^ p * ((∏ r, c r) * det S)) * Γ((p + 1) / 2) / √π`. -/
theorem lintegral_abs_det_gaussian_smul (hS : S.PosSemidef) {c : Fin p → ℝ} (hc : ∀ r, 0 ≤ c r)
    (hX : ∀ r, HasLaw (X r) (multivariateGaussian 0 (c r • S)) P) (hindep : iIndepFun X P) :
    ∫⁻ ω, ENNReal.ofReal |(Matrix.of fun r i ↦ X r ω i).det| ∂P =
      ENNReal.ofReal (√(2 ^ p * ((∏ r, c r) * S.det)) * Real.Gamma ((p + 1) / 2) / √π) := by
  -- the rows have the joint law of `√(c r) • Y r` for independent rows `Y r` of covariance `S`
  let ν := Measure.pi fun _ : Fin p ↦ multivariateGaussian 0 S
  have hY (r : Fin p) : HasLaw (fun y : Fin p → EuclideanSpace ℝ (Fin p) ↦ y r)
      (multivariateGaussian 0 S) ν :=
    (measurePreserving_eval (fun _ ↦ multivariateGaussian 0 S) r).hasLaw
  have hYind : iIndepFun (fun r (y : Fin p → EuclideanSpace ℝ (Fin p)) ↦ y r) ν :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hcY : HasLaw (fun (y : Fin p → EuclideanSpace ℝ (Fin p)) r ↦ √(c r) • y r)
      (Measure.pi fun r ↦ multivariateGaussian 0 (c r • S)) ν :=
    (hYind.comp (fun r x ↦ √(c r) • x) fun _ ↦ by fun_prop).hasLaw_pi fun r ↦ by
      simpa [Function.comp_def, Real.sq_sqrt (hc r)] using
        (hY r).add_smul_multivariateGaussian 0 √(c r)
  have hm : Measurable fun z : Fin p → EuclideanSpace ℝ (Fin p) ↦
      ENNReal.ofReal |(Matrix.of fun r i ↦ z r i).det| := by
    refine (Continuous.abs (Continuous.matrix_det (continuous_matrix fun r i ↦ ?_))).measurable
      |>.ennreal_ofReal
    simp only [Matrix.of_apply]
    fun_prop
  have hdet (y : Fin p → EuclideanSpace ℝ (Fin p)) :
      ENNReal.ofReal |(Matrix.of fun r i ↦ (√(c r) • y r) i).det| =
        ENNReal.ofReal √(∏ r, c r) * ENNReal.ofReal |(Matrix.of fun r i ↦ y r i).det| := by
    have h := Matrix.det_mul_column (fun r ↦ √(c r)) (Matrix.of fun r i ↦ y r i)
    simp only [Matrix.of_apply] at h
    simp only [PiLp.smul_apply, smul_eq_mul]
    rw [h, abs_mul, ← Real.sqrt_prod _ fun r _ ↦ hc r, abs_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rw [(hindep.hasLaw_pi hX).lintegral_comp (f := fun z ↦
      ENNReal.ofReal |(Matrix.of fun r i ↦ z r i).det|) hm.aemeasurable,
    ← hcY.lintegral_comp hm.aemeasurable]
  simp_rw [hdet]
  rw [lintegral_const_mul _ hm, lintegral_abs_det_gaussian hS hY hYind,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_left_comm (2 ^ p : ℝ),
    Real.sqrt_mul (Finset.prod_nonneg fun r _ ↦ hc r)]
  ring_nf

end TauCeti.Probability
