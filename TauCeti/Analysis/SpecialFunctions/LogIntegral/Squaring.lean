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
  refine isLittleO_iff.mpr fun ε hε ↦ ?_
  have hc : 0 < ε * log 2 / 4 := by positivity
  have hsmall := _root_.Real.isLittleO_log_id_atTop.bound hc
  filter_upwards [eventually_ge_atTop (2 : ℝ), hsmall] with x hx hlog
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 < x := by linarith
  have hx₄ : 4 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 2)]
  have hx₂ : 2 ≤ x ^ 2 := by linarith
  have hlog₂ : 0 < log 2 := log_pos one_lt_two
  have hlogx : 0 < log x := log_pos hx₁
  have hu : logIntegral x ≤ x / log 2 := by
    rw [logIntegral_def]
    refine (by simpa only [pow_one] using integral_inv_log_pow_le 1 one_lt_two hx :
      _ ≤ (x - 2) / log 2).trans (div_le_div_of_nonneg_right (by linarith) hlog₂.le)
  have hl : x ^ 2 / (4 * log x) ≤ logIntegral (x ^ 2) := by
    refine le_trans ?_ (le_logIntegral hx₂)
    rw [log_pow]
    field_simp
    norm_num
    linarith
  simp only [id_eq, norm_of_nonneg hx₀.le, norm_of_nonneg hlogx.le] at hlog
  rw [norm_of_nonneg (logIntegral_nonneg hx), norm_of_nonneg (logIntegral_nonneg hx₂)]
  refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl hε.le))
  have hlog' : 4 * log x ≤ ε * log 2 * x := by linarith only [hlog]
  field_simp
  linarith only [hlog']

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
uniform over `1/2 ≤ β ≤ 1` and over all exceptional coefficients `a ≤ 1`. -/
theorem eventually_logIntegral_sub_mul_logIntegral_rpow_le_mul_sq {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ β ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ a ≤ 1,
      logIntegral x - a * logIntegral (x ^ β) ≤
        ε * (logIntegral (x ^ 2) - a * logIntegral ((x ^ 2) ^ β)) := by
  obtain ⟨X, hX⟩ := eventually_atTop.mp (isLittleO_logIntegral_sq.bound hε)
  have hscale := (tendsto_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).eventually_ge_atTop
    (max X 2)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (4 / ε), hscale]
    with x hx hcut hscale β hβ a ha
  have hx₁ : 1 < x := by linarith
  have hx₀ : 0 < x := zero_lt_one.trans hx₁
  have hs := (rpow_pow_comm hx₀.le β 2).symm
  have hxb : x ^ (1 / 2 : ℝ) ≤ x ^ β := rpow_le_rpow_of_exponent_le hx₁.le hβ.1
  have hli := hX (x ^ β) ((le_max_left X 2).trans (hscale.trans hxb))
  have hw : 2 ≤ x ^ β := (le_max_right X 2).trans (hscale.trans hxb)
  have hw₂ : 2 ≤ (x ^ β) ^ 2 := by nlinarith [sq_nonneg (x ^ β - 2)]
  rw [norm_of_nonneg (logIntegral_nonneg hw), norm_of_nonneg (logIntegral_nonneg hw₂),
    ← hs] at hli
  have hβ₀ : 0 < β := by linarith [hβ.1]
  have hgap := logIntegral_sub_logIntegral_rpow_le_mul_sq hx₁ hβ₀ hβ.2
  have hgap₀ : 0 ≤ logIntegral (x ^ 2) - logIntegral ((x ^ 2) ^ β) := by
    have hx₂ : 1 < x ^ 2 := by nlinarith
    have hy₂ : 1 < (x ^ 2) ^ β := one_lt_rpow hx₂ (by linarith [hβ.1])
    rw [logIntegral_sub_logIntegral_eq_integral_inv_log hy₂ hx₂]
    simpa only [pow_one] using integral_inv_log_pow_nonneg 1 hy₂
      (by simpa using rpow_le_rpow_of_exponent_le hx₂.le hβ.2)
  have hfac : 2 / (β * x) ≤ ε := by
    rw [mul_comm β x, ← div_div]
    apply (div_le_iff₀ hβ₀).mpr
    have hsmall := (div_le_iff₀ hε).mp hcut
    have h₂ : 2 / x ≤ ε / 2 := (div_le_div_iff₀ hx₀ (by norm_num)).2 (by linarith)
    exact h₂.trans (by linarith [mul_le_mul_of_nonneg_left hβ.1 hε.le])
  -- Separate the possibly depleted gap from the nonnegative multiple of `Li (x ^ β)`.
  have hgap' := hgap.trans (mul_le_mul_of_nonneg_right hfac hgap₀)
  have hcoeff := mul_le_mul_of_nonneg_left hli (sub_nonneg.mpr ha)
  linarith only [hgap', hcoeff]

end TauCeti.Real
