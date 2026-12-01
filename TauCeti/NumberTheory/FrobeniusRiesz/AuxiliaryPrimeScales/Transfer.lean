/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Auxiliary prime sizes across a power window

A pair chosen at a search scale `Y` can serve at any scale `x ∈ [Y, Y^J]`. The lower
logarithmic bounds lose a factor of `J` in the exponent, but the upper bounds do not.
Moreover, the primes dominate any fixed polynomial in `x` uniformly on the window, while
the sum of their logarithms has the same bound at the search scale `Y`.

The two prime windows and these comparisons are from L. Alpöge's proof of the Riemann
hypothesis for Dirichlet L-functions (`UpperTheory.Top.GChi`, `UpperTheory.Top.VWin`).
The estimates themselves depend only on sizes, not on primality or congruences.
-/

public section

open Filter Real

namespace TauCeti

private theorem eventually_auxiliaryPrime_log_budget {ε δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, ∀ q d : ℕ,
      log q ≤ Y ^ (ε / 5) → log d ≤ Y ^ (ε / 5) * log Y ^ 2 →
        log q + log d ≤ Y ^ (ε / 5 + δ) := by
  filter_upwards [eventually_ge_atTop (exp 1), eventually_mul_log_pow_le_rpow 2 2 hδ] with
    Y hY hsmall q d hq hd
  have hY₀ := (exp_pos 1).trans_le hY
  have hlog := (le_log_iff_exp_le hY₀).mpr hY
  have hsq : 1 ≤ log Y ^ 2 := by nlinarith only [hlog, sq_nonneg (log Y - 1)]
  calc
    log q + log d ≤ Y ^ (ε / 5) * (1 + log Y ^ 2) := by
      rw [mul_add, mul_one]
      exact add_le_add hq hd
    _ ≤ Y ^ (ε / 5) * Y ^ δ := by gcongr; linarith only [hsq, hsmall]
    _ = Y ^ (ε / 5 + δ) := (rpow_add hY₀ _ _).symm

/-- The selected prime windows give the common splitting cutoff and the logarithmic size bounds
at every scale in `[Y, Y^J]`. The threshold is chosen before the primes and the scale `x`. -/
theorem eventually_auxiliaryPrime_bounds_on_power_window {ε : ℝ} (hε : 0 < ε) (J : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ x ∈ Set.Icc Y (Y ^ J), ∀ q d : ℕ,
      Y ^ (ε / 5) / 2 < log q → log q ≤ Y ^ (ε / 5) →
      Y ^ (ε / 5) * log Y ^ 2 / 2 < log d → log d ≤ Y ^ (ε / 5) * log Y ^ 2 →
      max 12 (x ^ (ε / (5 * J))) ≤ Y ^ (ε / 5) ∧
        x ^ (ε / (6 * J)) ≤ log q ∧
        x ^ (19 * ε / (100 * J)) ≤ log q ∧ log q ≤ x ^ (ε / 5 + ε / 100) ∧
        x ^ (ε / (5 * J)) ≤ log d ∧ log d ≤ x ^ (ε / 5 + ε / 100) := by
  filter_upwards [eventually_ge_atTop (exp 2),
    (tendsto_rpow_atTop (by positivity : 0 < ε / 5)).eventually_ge_atTop 12,
    eventually_const_mul_rpow_le_rpow (by linarith : 19 * ε / 100 < ε / 5) 2,
    eventually_auxiliaryPrime_log_budget (ε := ε) (δ := ε / 100) (by positivity)] with
    Y hY hB hgap hbudget x hx q d hql hqu hdl hdu
  have hY₁ : 1 < Y := (one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2)).trans_le hY
  have hY₀ := zero_lt_one.trans hY₁
  have hx₁ := hY₁.le.trans hx.1
  have hJ : 0 < J := by
    by_contra! h
    exact hY₁.not_ge (hx.1.trans (hx.2.trans (rpow_le_one_of_one_le_of_nonpos hY₁.le h)))
  have transfer (s : ℝ) (hs : 0 ≤ s) : x ^ (s / J) ≤ Y ^ s := by
    calc
      _ ≤ (Y ^ J) ^ (s / J) := rpow_le_rpow (zero_le_one.trans hx₁) hx.2 (by positivity)
      _ = _ := by rw [← rpow_mul hY₀.le, mul_comm J, div_mul_cancel₀ _ hJ.ne']
  have hcut : x ^ (ε / (5 * J)) ≤ Y ^ (ε / 5) := by
    rw [← div_div]; exact transfer _ (by positivity)
  have hq : x ^ (19 * ε / (100 * J)) ≤ log q := by
    rw [← div_div]
    exact (transfer _ (by positivity)).trans (by linarith only [hgap, hql])
  have hd : Y ^ (ε / 5) ≤ log d := by
    have hl := (le_log_iff_exp_le hY₀).mpr hY
    have hs : 2 ≤ log Y ^ 2 := by nlinarith only [hl, sq_nonneg (log Y - 2)]
    linarith only [hdl, mul_le_mul_of_nonneg_left hs (rpow_nonneg hY₀.le (ε / 5))]
  have hsum := (hbudget q d hqu hdu).trans
    (rpow_le_rpow hY₀.le hx.1 (by positivity))
  have hq₀ : 0 ≤ log q := (rpow_nonneg (zero_le_one.trans hx₁) _).trans hq
  have hd₀ : 0 ≤ log d := (rpow_nonneg hY₀.le _).trans hd
  have hweak : ε / (6 * J) ≤ 19 * ε / (100 * J) := by
    rw [← div_div, ← div_div]
    exact div_le_div_of_nonneg_right (by linarith only [hε]) hJ.le
  exact ⟨max_le hB hcut, (rpow_le_rpow_of_exponent_le hx₁ hweak).trans hq, hq,
    by linarith only [hsum, hd₀], hcut.trans hd, by linarith only [hsum, hq₀]⟩

private theorem eventually_auxiliaryPrime_size_lt_of_log_lower {ε : ℝ} (hε : 0 < ε) (J κ C : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ x ∈ Set.Icc Y (Y ^ J), ∀ p : ℕ,
      Y ^ (ε / 5) / 2 < log p → 2 * x ^ κ + C < p := by
  let r := max κ 0
  let c := 2 + max C 0
  have hc : 2 ≤ c := le_add_of_nonneg_right (le_max_right _ _)
  filter_upwards [eventually_ge_atTop (exp 1),
    eventually_mul_log_pow_le_rpow (2 * (log c + J * r)) 1 (by positivity : 0 < ε / 5)] with
    Y hY hgrowth x hx p hp
  have hY₀ := (exp_pos 1).trans_le hY
  have hlog := (le_log_iff_exp_le hY₀).mpr hY
  have hY₁ := (one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hY
  have hr : 0 ≤ r := le_max_right _ _
  have hxpow : x ^ κ ≤ Y ^ (J * r) := calc
    _ ≤ x ^ r := rpow_le_rpow_of_exponent_le (hY₁.trans hx.1) (le_max_left _ _)
    _ ≤ (Y ^ J) ^ r := rpow_le_rpow (hY₀.le.trans hx.1) hx.2 hr
    _ = _ := (rpow_mul hY₀.le _ _).symm
  have hpow : 1 ≤ Y ^ (J * r) := (one_le_rpow (hY₁.trans hx.1) hr).trans
    ((rpow_le_rpow (hY₀.le.trans hx.1) hx.2 hr).trans_eq (rpow_mul hY₀.le _ _).symm)
  have hc₀ : 0 < c := by linarith only [hc]
  have hsize : 2 * x ^ κ + C ≤ c * Y ^ (J * r) := by
    dsimp only [c]
    linarith only [hxpow, (le_max_left C 0).trans
      (le_mul_of_one_le_right (le_max_right C 0) hpow), add_mul 2 (max C 0) (Y ^ (J * r))]
  have hlogsize : log (c * Y ^ (J * r)) ≤ Y ^ (ε / 5) / 2 := by
    rw [log_mul hc₀.ne' (rpow_pos_of_pos hY₀ _).ne', log_rpow hY₀]
    rw [pow_one] at hgrowth
    have hlogc : 0 ≤ log c := log_nonneg (by linarith only [hc])
    nlinarith only [hgrowth, mul_nonneg hlogc (sub_nonneg.mpr hlog)]
  have hpos : 0 < c * Y ^ (J * r) := mul_pos hc₀ (rpow_pos_of_pos hY₀ _)
  have hp₀ : 0 < (p : ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg p), log_zero] at hp
    exact (not_lt_of_ge (by positivity)) hp
  exact hsize.trans_lt ((log_lt_log_iff hpos hp₀).mp (hlogsize.trans_lt hp))

-- The second search window lies above the same lower logarithmic cutoff as the first.
private theorem auxiliaryPrime_log_lower_of_second_window {ε Y : ℝ} (hY : exp 1 ≤ Y) {d : ℕ}
    (hd : Y ^ (ε / 5) * log Y ^ 2 / 2 < log d) : Y ^ (ε / 5) / 2 < log d := by
  have hY₀ := (exp_pos 1).trans_le hY
  have hlog := (le_log_iff_exp_le hY₀).mpr hY
  have hsq : 1 ≤ log Y ^ 2 := by nlinarith only [hlog, sq_nonneg (log Y - 1)]
  exact (div_le_div_of_nonneg_right (le_mul_of_one_le_right (rpow_nonneg hY₀.le _) hsq)
    (by norm_num : (0 : ℝ) ≤ 2)).trans_lt hd

/-- Uniformly for `x ∈ [Y, Y^J]`, both selected primes exceed `2 * x^κ + C`, while the
sum of their logarithms is at most `Y^(ε/4)`. In particular one may take `x = Y^J` for a
size condition at the upper end of the window, without evaluating the log budget there. -/
theorem eventually_auxiliaryPrime_wild_sizes_on_power_window {ε : ℝ} (hε : 0 < ε) (J κ C : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ x ∈ Set.Icc Y (Y ^ J), ∀ q d : ℕ,
      Y ^ (ε / 5) / 2 < log q → log q ≤ Y ^ (ε / 5) →
      Y ^ (ε / 5) * log Y ^ 2 / 2 < log d → log d ≤ Y ^ (ε / 5) * log Y ^ 2 →
      2 * x ^ κ + C < min (q : ℝ) d ∧ log q + log d ≤ Y ^ (ε / 4) := by
  filter_upwards [eventually_ge_atTop (exp 1),
    eventually_auxiliaryPrime_size_lt_of_log_lower hε J κ C,
    eventually_auxiliaryPrime_log_budget (ε := ε) (δ := ε / 20) (by positivity)] with
    Y hY hlarge hbudget x hx q d hql hqu hdl hdu
  refine ⟨lt_min (hlarge x hx q hql)
    (hlarge x hx d (auxiliaryPrime_log_lower_of_second_window hY hdl)), ?_⟩
  rw [← show ε / 5 + ε / 20 = ε / 4 by ring]
  exact hbudget q d hqu hdu

/-- The second prime is at least `x²`, and its logarithm costs at most `d / (2 * x)`,
throughout the power window at sufficiently large search scales. -/
theorem eventually_auxiliaryPrime_second_large_on_power_window {ε : ℝ} (hε : 0 < ε) (J : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ x ∈ Set.Icc Y (Y ^ J), ∀ d : ℕ,
      Y ^ (ε / 5) * log Y ^ 2 / 2 < log d → log d ≤ Y ^ (ε / 5) * log Y ^ 2 →
      x ^ 2 ≤ d ∧ 2 * x ≤ d / log d ∧ log d ≤ x ^ (ε / 4) := by
  filter_upwards [eventually_ge_atTop (exp 1),
    eventually_auxiliaryPrime_size_lt_of_log_lower hε J (2 + ε / 4) 0,
    eventually_auxiliaryPrime_log_budget (ε := ε) (δ := ε / 20) (by positivity)] with
    Y hY hsize hbudget x hx d hdl hdu
  have hY₀ := (exp_pos 1).trans_le hY
  have hx₁ := ((one_le_exp (by norm_num : (0 : ℝ) ≤ 1)).trans hY).trans hx.1
  have hx₀ := zero_lt_one.trans_le hx₁
  have hd : 0 < log d := (by positivity : 0 ≤ Y ^ (ε / 5) * log Y ^ 2 / 2).trans_lt hdl
  have hlog : log d ≤ x ^ (ε / 4) := calc
    _ ≤ Y ^ (ε / 5 + ε / 20) := by
      simpa using hbudget 1 d (by simp [rpow_nonneg hY₀.le]) hdu
    _ ≤ _ := by
      rw [show ε / 5 + ε / 20 = ε / 4 by ring]
      exact rpow_le_rpow hY₀.le hx.1 (by positivity)
  have hlarge := (hsize x hx d (auxiliaryPrime_log_lower_of_second_window hY hdl)).le
  rw [add_zero] at hlarge
  refine ⟨?_, (le_div_iff₀ hd).mpr ?_, hlog⟩
  · rw [← rpow_two]
    exact (rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hε])).trans
      ((le_mul_of_one_le_left (rpow_nonneg hx₀.le _) (by norm_num)).trans hlarge)
  · calc
      2 * x * log d ≤ 2 * x * x ^ (ε / 4) := by gcongr
      _ = 2 * x ^ (1 + ε / 4) := by rw [rpow_add hx₀, rpow_one, mul_assoc]
      _ ≤ 2 * x ^ (2 + ε / 4) := by gcongr; linarith
      _ ≤ _ := hlarge

end TauCeti
