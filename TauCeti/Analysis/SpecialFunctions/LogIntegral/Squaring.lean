/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# Logarithmic-integral main terms at a cutoff and its square

When a prime count has an exceptional-zero correction, the subtraction can make its
main term much smaller than the logarithmic integral alone. Comparing the corrected
main terms at `x` and `x²` avoids losing the saving as the zero tends to `1`.
-/

public section

open Filter Asymptotics

namespace TauCeti.Real

open _root_.Real

/-- The logarithmic integral at `x` is little-o of its value at `x²`. -/
theorem isLittleO_logIntegral_sq :
    logIntegral =o[atTop] (fun x : ℝ ↦ logIntegral (x ^ 2)) := by
  -- Compare the model functions `x / log x` at `x` and `x²`: their ratio is `2 / x`.
  have hmodel : (fun x : ℝ ↦ x / log x) =o[atTop] fun x ↦ x ^ 2 / log (x ^ 2) := by
    refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 1] with x hx h
      exact absurd h (div_ne_zero (by positivity) (log_pos (one_lt_pow₀ hx two_ne_zero)).ne')
    · refine ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id).congr' ?_
      filter_upwards [eventually_gt_atTop 1] with x hx
      have hlog := log_pos hx
      rw [log_pow, id_eq]
      field_simp
      ring
  exact logIntegral_isEquivalent_div_log.isBigO.trans_isLittleO (hmodel.trans_isBigO
    (logIntegral_isEquivalent_div_log.comp_tendsto (tendsto_pow_atTop two_ne_zero)).symm.isBigO)

/-- The logarithmic-integral gap `Li x − Li (x^β)` at `x` is bounded by `2/(βx)` times
its value at `x²`, uniformly even as `β` approaches `1`. -/
theorem logIntegral_sub_logIntegral_rpow_le_mul_sq {x β : ℝ} (hx : 1 < x)
    (hβ : 0 < β) (hβ₁ : β ≤ 1) :
    logIntegral x - logIntegral (x ^ β) ≤
      (2 / (β * x)) * (logIntegral (x ^ 2) - logIntegral ((x ^ 2) ^ β)) := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hw : 1 < x ^ β := one_lt_rpow hx hβ
  have hwx : x ^ β ≤ x := by simpa using rpow_le_rpow_of_exponent_le hx.le hβ₁
  have hsq := (rpow_pow_comm hx₀.le β 2).symm
  have hxx : 1 < x ^ 2 := by nlinarith
  have hww : 1 < (x ^ β) ^ 2 := by nlinarith
  have hle : (x ^ β) ^ 2 ≤ x ^ 2 := by gcongr
  have hlog : β * log (x ^ 2) = 2 * log (x ^ β) := by
    rw [log_pow, log_rpow hx₀]
    push_cast
    ring
  -- Squaring increases the interval length by the factor `x + x ^ β`.
  have hnum : x * (x - x ^ β) ≤ x ^ 2 - (x ^ β) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hwx) (zero_lt_one.trans hw).le]
  rw [hsq, logIntegral_sub_logIntegral_eq_integral_inv_log hw hx,
    logIntegral_sub_logIntegral_eq_integral_inv_log hww hxx]
  calc
    _ ≤ (x - x ^ β) / log (x ^ β) := by
      simpa only [pow_one] using integral_inv_log_pow_le 1 hw hwx
    _ ≤ 2 / (β * x) * ((x ^ 2 - (x ^ β) ^ 2) / log (x ^ 2)) := by
      rw [div_mul_div_comm]
      apply (div_le_div_iff₀ (log_pos hw) (mul_pos (mul_pos hβ hx₀) (log_pos hxx))).2
      calc
        _ = (x * (x - x ^ β)) * (β * log (x ^ 2)) := by ring
        _ ≤ (x ^ 2 - (x ^ β) ^ 2) * (β * log (x ^ 2)) :=
          mul_le_mul_of_nonneg_right hnum (mul_nonneg hβ.le (log_pos hxx).le)
        _ = _ := by rw [hlog]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [pow_one] using le_integral_inv_log_pow 1 hww hle) (by positivity)

/-- For any prescribed positive ratio, the corrected logarithmic-integral main term at `x`
is at most that ratio times its value at `x²`, for all sufficiently large `x`. The cutoff is
uniform over `δ ≤ β ≤ 1`, for any fixed `δ > 0`, and over all exceptional coefficients `a ≤ 1`. -/
theorem eventually_logIntegral_sub_mul_logIntegral_rpow_le_mul_sq {δ ε : ℝ} (hδ : 0 < δ)
    (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ β ∈ Set.Icc δ 1, ∀ a ≤ 1,
      logIntegral x - a * logIntegral (x ^ β) ≤
        ε * (logIntegral (x ^ 2) - a * logIntegral ((x ^ 2) ^ β)) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (isLittleO_logIntegral_sq.bound hε)
  have hscale := (tendsto_rpow_atTop hδ).eventually_ge_atTop (max X 2)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (2 / (δ * ε)), hscale]
    with x hx hcut hscale β hβ a ha
  have hx₁ : 1 < x := by linarith
  have hx₀ : 0 < x := zero_lt_one.trans hx₁
  have hs := (rpow_pow_comm hx₀.le β 2).symm
  have hxb : x ^ δ ≤ x ^ β := rpow_le_rpow_of_exponent_le hx₁.le hβ.1
  have hli := hX (x ^ β) ((le_max_left X 2).trans (hscale.trans hxb))
  have hw : 2 ≤ x ^ β := (le_max_right X 2).trans (hscale.trans hxb)
  have hw₂ : 2 ≤ (x ^ β) ^ 2 := by nlinarith [sq_nonneg (x ^ β - 2)]
  rw [norm_of_nonneg (logIntegral_nonneg hw), norm_of_nonneg (logIntegral_nonneg hw₂),
    ← hs] at hli
  have hβ₀ : 0 < β := hδ.trans_le hβ.1
  have hgap := logIntegral_sub_logIntegral_rpow_le_mul_sq hx₁ hβ₀ hβ.2
  have hgap₀ : 0 ≤ logIntegral (x ^ 2) - logIntegral ((x ^ 2) ^ β) := by
    have hx₂ : 1 < x ^ 2 := by nlinarith
    have hy₂ : 1 < (x ^ 2) ^ β := one_lt_rpow hx₂ hβ₀
    rw [logIntegral_sub_logIntegral_eq_integral_inv_log hy₂ hx₂]
    simpa only [pow_one] using integral_inv_log_pow_nonneg 1 hy₂
      (by simpa using rpow_le_rpow_of_exponent_le hx₂.le hβ.2)
  have hfac : 2 / (β * x) ≤ ε := by
    rw [div_le_iff₀ (mul_pos hβ₀ hx₀)]
    have hsmall := (div_le_iff₀ (mul_pos hδ hε)).mp hcut
    nlinarith [mul_le_mul_of_nonneg_right hβ.1 (mul_pos hε hx₀).le]
  -- Separate the possibly depleted gap from the nonnegative multiple of `Li (x ^ β)`.
  have hgap' := hgap.trans (mul_le_mul_of_nonneg_right hfac hgap₀)
  have hcoeff := mul_le_mul_of_nonneg_left hli (sub_nonneg.mpr ha)
  linarith only [hgap', hcoeff]

end TauCeti.Real
