/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Exp.ENNReal.Series
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.Probability.Moments.IntegrableExpMul

/-!
# Exponential square moments from the growth of even moments

For a random vector `Z` and `0 ≤ δ`, the exponential square moment `𝔼 exp (δ ‖Z‖²)` is the sum
of the even moments `δ ^ k 𝔼 ‖Z‖ ^ (2k) / k!`. Hence factorial growth `𝔼 ‖Z‖ ^ (2k) ≤ k! c ^ k`
of the even moments bounds it by the geometric series `(1 - δ c)⁻¹` for `0 ≤ δ` with `δ c < 1`.

The main application is to random vectors with hypercontractive moments
`‖Z‖_{2k} ≤ √(2k - 1) ‖Z‖₂`, such as finite sums with independent real Rademacher or standard
Gaussian coefficients. Since `(2k - 1) ^ k ≤ (2e) ^ k k!`, the even moments of such a vector grow
factorially with `c = 2e ‖Z‖₂²`. Therefore `exp (δ ‖Z‖²)` is integrable for every real `δ` with
`2e δ ‖Z‖₂² < 1` (for `δ ≤ 0` because the integrand is at most `1`), and
`𝔼 exp (δ ‖Z‖²) ≤ (1 - 2e δ ‖Z‖₂²)⁻¹` when in addition `0 ≤ δ`.

## Main results

* `AEMeasurable.lintegral_ofReal_exp_mul_norm_sq_le_of_lintegral_pow_le`: factorial growth of the
  even moments bounds the exponential square moment.
* `MeasureTheory.AEStronglyMeasurable.integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt`,
  `MeasureTheory.AEStronglyMeasurable.integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt`: the
  exponential square bound for a random vector with hypercontractive moments.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.2.7, p. 24.
-/

public section

open MeasureTheory Real
open scoped ENNReal NNReal Nat

variable {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SeminormedAddCommGroup E]
  {Z : Ω → E}

/-- The exponential series of `exp (δ ‖z‖²)` in `ℝ≥0∞`. -/
private theorem ofReal_exp_mul_norm_sq_eq_tsum {δ : ℝ} (hδ : 0 ≤ δ) (z : E) :
    ENNReal.ofReal (exp (δ * ‖z‖ ^ 2)) =
      ∑' k : ℕ, ENNReal.ofReal (δ ^ k / k !) * ‖z‖ₑ ^ (2 * k) := by
  rw [← ENNReal.tsum_ofReal_pow_div_factorial (by positivity)]
  refine tsum_congr fun k ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  ring

namespace AEMeasurable

/-- **Exponential square moments from factorial growth of the even moments.** If
`𝔼 ‖Z‖ ^ (2k) ≤ k! c ^ k` for every `k`, then `𝔼 exp (δ ‖Z‖²) ≤ (1 - δ c)⁻¹` for every
`0 ≤ δ` with `δ c < 1`. -/
theorem lintegral_ofReal_exp_mul_norm_sq_le_of_lintegral_pow_le
    (hZ : AEMeasurable (fun ω ↦ ‖Z ω‖ₑ) μ)
    {δ c : ℝ} (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hδc : δ * c < 1)
    (hmom : ∀ k : ℕ, ∫⁻ ω, ‖Z ω‖ₑ ^ (2 * k) ∂μ ≤ ENNReal.ofReal (k ! * c ^ k)) :
    ∫⁻ ω, ENNReal.ofReal (exp (δ * ‖Z ω‖ ^ 2)) ∂μ ≤ ENNReal.ofReal (1 - δ * c)⁻¹ := by
  have hmeas (k : ℕ) : AEMeasurable (fun ω ↦ ‖Z ω‖ₑ ^ (2 * k)) μ := hZ.pow_const _
  have hgeom := summable_geometric_of_lt_one (mul_nonneg hδ hc) hδc
  calc ∫⁻ ω, ENNReal.ofReal (exp (δ * ‖Z ω‖ ^ 2)) ∂μ
      = ∑' k : ℕ, ENNReal.ofReal (δ ^ k / k !) * ∫⁻ ω, ‖Z ω‖ₑ ^ (2 * k) ∂μ := by
        simp_rw [ofReal_exp_mul_norm_sq_eq_tsum hδ]
        rw [lintegral_tsum fun k ↦ (hmeas k).const_mul _]
        exact tsum_congr fun k ↦ lintegral_const_mul'' _ (hmeas k)
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((δ * c) ^ k) := by
        refine tsum_le_tsum fun k ↦ ?_
        grw [hmom k, ← ENNReal.ofReal_mul (by positivity)]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        field_simp
        ring
    _ = ENNReal.ofReal (1 - δ * c)⁻¹ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hgeom,
          tsum_geometric_of_lt_one (mul_nonneg hδ hc) hδc]

end AEMeasurable

/-- The elementary bound `(2k - 1) ^ k ≤ (2e) ^ k k!`, from `k ^ k ≤ k! e ^ k`. -/
private theorem two_mul_sub_one_pow_le (k : ℕ) :
    (2 * k - 1 : ℝ) ^ k ≤ k ! * (2 * exp 1) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  calc (2 * k - 1 : ℝ) ^ k ≤ (2 * k : ℝ) ^ k := by
        gcongr
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
          linarith
        · linarith
    _ = 2 ^ k * (k : ℝ) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (k ! * exp 1 ^ k) := by gcongr; exact TauCeti.pow_le_factorial_mul_exp_one_pow k
    _ = k ! * (2 * exp 1) ^ k := by ring

namespace MeasureTheory.AEStronglyMeasurable

/-- Hypercontractive moments `‖Z‖_{2k} ≤ √(2k - 1) ‖Z‖₂` give factorial growth
`𝔼 ‖Z‖ ^ (2k) ≤ k! (2e ‖Z‖₂²) ^ k` of the even moments. -/
private theorem lintegral_pow_le_of_eLpNorm_le_sqrt (hZ : AEStronglyMeasurable Z μ)
    (hμ : μ Set.univ ≤ 1) (h2 : eLpNorm Z 2 μ ≠ ∞)
    (hmom : ∀ k : ℕ, 1 ≤ k →
      eLpNorm Z (2 * k) μ ≤ ENNReal.ofReal √(2 * k - 1) * eLpNorm Z 2 μ) (k : ℕ) :
    ∫⁻ ω, ‖Z ω‖ₑ ^ (2 * k) ∂μ ≤
      ENNReal.ofReal (k ! * (2 * exp 1 * (eLpNorm Z 2 μ).toReal ^ 2) ^ k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hμ
  set v := (eLpNorm Z 2 μ).toReal
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [TauCeti.lintegral_enorm_pow_eq_eLpNorm_pow (n := 2 * k) (by omega) hZ, Nat.cast_mul,
    Nat.cast_ofNat]
  calc (eLpNorm Z (2 * k) μ) ^ (2 * k)
      ≤ (ENNReal.ofReal √(2 * k - 1) * ENNReal.ofReal v) ^ (2 * k) := by
        rw [ENNReal.ofReal_toReal h2]
        gcongr
        exact hmom k hk
    _ = ENNReal.ofReal ((2 * k - 1 : ℝ) ^ k * (v ^ 2) ^ k) := by
        rw [← ENNReal.ofReal_mul (sqrt_nonneg _), ← ENNReal.ofReal_pow (by positivity), mul_pow,
          ← Real.pow_eq_sqrt_pow_two_mul (by linarith) k, ← pow_mul, mul_comm 2 k, pow_mul]
    _ ≤ ENNReal.ofReal (k ! * (2 * exp 1 * v ^ 2) ^ k) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [mul_pow, ← mul_assoc]
        gcongr
        exact two_mul_sub_one_pow_le k

/-- The exponential square moment of a random vector with hypercontractive moments, in `ℝ≥0∞`. -/
private theorem lintegral_ofReal_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt
    (hZ : AEStronglyMeasurable Z μ) (hμ : μ Set.univ ≤ 1) (h2 : eLpNorm Z 2 μ ≠ ∞)
    (hmom : ∀ k : ℕ, 1 ≤ k →
      eLpNorm Z (2 * k) μ ≤ ENNReal.ofReal √(2 * k - 1) * eLpNorm Z 2 μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : 2 * exp 1 * δ * (eLpNorm Z 2 μ).toReal ^ 2 < 1) :
    ∫⁻ ω, ENNReal.ofReal (exp (δ * ‖Z ω‖ ^ 2)) ∂μ ≤
      ENNReal.ofReal (1 - 2 * exp 1 * δ * (eLpNorm Z 2 μ).toReal ^ 2)⁻¹ := by
  have hc : δ * (2 * exp 1 * (eLpNorm Z 2 μ).toReal ^ 2) =
      2 * exp 1 * δ * (eLpNorm Z 2 μ).toReal ^ 2 := by ring
  have h := hZ.eNorm.lintegral_ofReal_exp_mul_norm_sq_le_of_lintegral_pow_le hδ (by positivity)
    (hc ▸ hsmall) (lintegral_pow_le_of_eLpNorm_le_sqrt hZ hμ h2 hmom)
  rwa [hc] at h

/-- **Exponential square integrability under hypercontractive moments.** Let `μ` have total mass
at most `1`. If `‖Z‖_{2k} ≤ √(2k - 1) ‖Z‖₂ < ∞` for every `k ≥ 1`, then `exp (δ ‖Z‖²)` is
integrable for every real `δ` with `2e δ ‖Z‖₂² < 1`. -/
theorem integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt (hZ : AEStronglyMeasurable Z μ)
    (hμ : μ Set.univ ≤ 1) (h2 : eLpNorm Z 2 μ ≠ ∞)
    (hmom : ∀ k : ℕ, 1 ≤ k →
      eLpNorm Z (2 * k) μ ≤ ENNReal.ofReal √(2 * k - 1) * eLpNorm Z 2 μ)
    {δ : ℝ} (hsmall : 2 * exp 1 * δ * (eLpNorm Z 2 μ).toReal ^ 2 < 1) :
    Integrable (fun ω ↦ exp (δ * ‖Z ω‖ ^ 2)) μ := by
  have : IsFiniteMeasure μ := ⟨hμ.trans_lt ENNReal.one_lt_top⟩
  rcases le_or_gt 0 δ with hδ | hδ
  · refine ⟨continuous_exp.comp_aestronglyMeasurable ((hZ.norm.pow 2).const_mul δ),
      (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (exp_pos _).le)).2 ?_⟩
    exact (lintegral_ofReal_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt hZ hμ h2 hmom hδ
      hsmall).trans_lt ENNReal.ofReal_lt_top
  · exact TauCeti.integrable_exp_mul_of_ge δ 0 hδ.le (hZ.norm.pow 2).aemeasurable
      (.of_forall fun _ ↦ sq_nonneg _)

/-- **Exponential square bound under hypercontractive moments.** Let `μ` have total mass at most
`1`. If `‖Z‖_{2k} ≤ √(2k - 1) ‖Z‖₂ < ∞` for every `k ≥ 1`, then
`𝔼 exp (δ ‖Z‖²) ≤ (1 - 2e δ ‖Z‖₂²)⁻¹` for every `0 ≤ δ` with `2e δ ‖Z‖₂² < 1`. -/
theorem integral_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt (hZ : AEStronglyMeasurable Z μ)
    (hμ : μ Set.univ ≤ 1) (h2 : eLpNorm Z 2 μ ≠ ∞)
    (hmom : ∀ k : ℕ, 1 ≤ k →
      eLpNorm Z (2 * k) μ ≤ ENNReal.ofReal √(2 * k - 1) * eLpNorm Z 2 μ)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : 2 * exp 1 * δ * (eLpNorm Z 2 μ).toReal ^ 2 < 1) :
    ∫ ω, exp (δ * ‖Z ω‖ ^ 2) ∂μ ≤ (1 - 2 * exp 1 * δ * (eLpNorm Z 2 μ).toReal ^ 2)⁻¹ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (inv_nonneg.2 (sub_pos.2 hsmall).le),
    ofReal_integral_eq_lintegral_ofReal
      (hZ.integrable_exp_mul_norm_sq_of_eLpNorm_le_sqrt hμ h2 hmom hsmall)
      (.of_forall fun _ ↦ (exp_pos _).le)]
  exact lintegral_ofReal_exp_mul_norm_sq_le_of_eLpNorm_le_sqrt hZ hμ h2 hmom hδ hsmall

end MeasureTheory.AEStronglyMeasurable
