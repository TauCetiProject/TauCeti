/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.NumberTheory.PrimeFactors.Bounds

/-!
# Scale bounds for fixed-width quadratic twist selection

The fixed-width prime search uses `Y^(ε/6) ≤ log U ≤ Y^(ε/5) (log Y)^2` and
`(log Y)^2 log m / 4 ≤ log U`. These imply the growth and height bounds used in
coefficient-uniform estimates for the twists. The bounds on the search endpoint alone
control the number of distinct prime factors of `m`, without a separation condition on
those factors. The height bound also converts a `log log (F * U)` estimate for the
logarithmic derivative into a bound linear in `log Y`, with any coefficient strictly
larger than `A * ε / 5` when the original coefficient is `A`.

The scale choices come from Levent Alpöge's formalization of the Riemann hypothesis for
Dirichlet L-functions, `UpperTheory.Top.GChi` in the auxiliary-prime supply argument.
-/

public section

open Filter Real
open scoped Topology

namespace TauCeti

/-- The two lower bounds in the fixed-width search imply the logarithmic growth
condition uniformly in the progression modulus and the prime-search endpoint. -/
theorem eventually_twist_selection_log_growth {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (U : ℝ),
      (1 / 4 : ℝ) * log Y ^ 2 * log m ≤ log U → Y ^ (ε / 6) ≤ log U →
        C * log Y * (log m + log Y) ≤ log U := by
  let D := max C 0
  have hD : 0 ≤ D := le_max_right _ _
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 2 (by positivity : 0 < ε / 6)).const_mul_left
    (2 * D)).eventuallyLE
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop (8 * D),
    hsmall] with Y hY hlog hpow
  intro m U hm hU
  have hy₀ : 0 ≤ log Y := (mul_nonneg (by norm_num) hD).trans hlog
  have hm₀ := log_natCast_nonneg m
  rw [rpow_two, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans hY) _)] at hpow
  have h₁ : 2 * D * log Y * log m ≤ log U := calc
    _ ≤ (1 / 4 : ℝ) * log Y ^ 2 * log m := by
      calc
        _ ≤ (log Y / 4) * log Y * log m := by
          gcongr
          linarith
        _ = _ := by ring
    _ ≤ _ := hm
  have h₂ : 2 * D * log Y ^ 2 ≤ log U := hpow.trans hU
  calc
    _ ≤ D * log Y * (log m + log Y) := by gcongr; exact le_max_left _ _
    _ ≤ log U := by linarith only [h₁, h₂]

/-- The upper search bound for `log U` and `0 ≤ F ≤ √U` bound `log (F * U)` by
`Y^b`, for every exponent `b` strictly larger than `ε / 5`. -/
theorem eventually_log_mul_le_rpow_of_fixedWidth {ε b : ℝ} (hb : ε / 5 < b) :
    ∀ᶠ Y : ℝ in atTop, ∀ {U F : ℝ}, log U ≤ Y ^ (ε / 5) * log Y ^ 2 →
      0 ≤ F → F ≤ √U → log (F * U) ≤ Y ^ b := by
  have hsmall := ((isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hb)).const_mul_left
    (3 / 2 : ℝ)).eventuallyLE
  filter_upwards [eventually_gt_atTop (0 : ℝ), hsmall] with Y hY hpow
  intro U F hU hF hFU
  rw [rpow_two, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (rpow_nonneg hY.le _)] at hpow
  rcases hF.eq_or_lt with rfl | hF
  · simpa using rpow_nonneg hY.le b
  have hpos : 0 < U := sqrt_pos.mp (hF.trans_le hFU)
  have hlog := log_le_log hF hFU
  rw [log_sqrt hpos.le] at hlog
  calc
    log (F * U) = log F + log U := log_mul hF.ne' hpos.ne'
    _ ≤ Y ^ (ε / 5) * (3 / 2 * log Y ^ 2) := by
      calc
        _ ≤ 3 / 2 * log U := by linarith
        _ ≤ (3 / 2 : ℝ) * (Y ^ (ε / 5) * log Y ^ 2) := by gcongr
        _ = _ := by ring
    _ ≤ Y ^ (ε / 5) * Y ^ (b - ε / 5) :=
      mul_le_mul_of_nonneg_left hpow (rpow_nonneg hY.le _)
    _ = Y ^ b := by rw [← rpow_add hY, add_sub_cancel]

/-- At fixed-width scales the coefficient of `log Y` in the eventual bound for
`A * log log (F * U) + B` can be any `D > A * (ε / 5)` for `A ≥ 0` and box height
`F * U > 1`. The cutoff is uniform in both the endpoint `U` and conductor bound `F`. -/
theorem eventually_mul_log_log_mul_add_le_log_of_fixedWidth {ε A D : ℝ} (hA : 0 ≤ A)
    (hD : A * (ε / 5) < D) (B : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {U F : ℝ}, log U ≤ Y ^ (ε / 5) * log Y ^ 2 →
      0 ≤ F → F ≤ √U → 1 < F * U → A * log (log (F * U)) + B ≤ D * log Y := by
  rcases hA.eq_or_lt with rfl | hA
  · have hD₀ : 0 < D := by simpa using hD
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop (B / D)] with Y hlog
    intro _ _ _ _ _ _
    simpa [mul_comm D] using (div_le_iff₀ hD₀).mp hlog
  have hrate : ε / 5 < D / A := (lt_div_iff₀ hA).mpr (by rwa [mul_comm])
  obtain ⟨b, hb, hbD⟩ := exists_between hrate
  have hgap : 0 < D - A * b := sub_pos.mpr (by simpa [mul_comm A] using (lt_div_iff₀ hA).mp hbD)
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_log_mul_le_rpow_of_fixedWidth hb,
    tendsto_log_atTop.eventually_ge_atTop (B / (D - A * b))] with Y hY hheight hlog
  intro U F hU hF hFU hH
  have hLL := (le_rpow_iff_log_le (log_pos hH) hY).mp (hheight hU hF hFU)
  have hB := (div_le_iff₀ hgap).mp hlog
  calc
    _ ≤ A * (b * log Y) + B := by gcongr
    _ ≤ D * log Y := by linarith only [hB]

/-- The fixed-width hypotheses give the logarithmic growth, height, and count bounds
needed for uniform orthogonality and mean-square estimates. For a nonzero modulus, there
are at most `Y^(ε/5)` distinct prime divisors in total, not just below the truncation cutoff.
The statement also allows `m = 0`, for which `Nat.primeFactors` is empty. -/
theorem eventually_twist_selection_bounds_of_fixedWidth {ε b : ℝ} (hε : 0 < ε)
    (hb : ε / 5 < b) (C : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (U F : ℝ),
      (1 / 4 : ℝ) * log Y ^ 2 * log m ≤ log U →
      Y ^ (ε / 6) ≤ log U → log U ≤ Y ^ (ε / 5) * log Y ^ 2 →
      0 ≤ F → F ≤ √U →
      C * log Y * (log m + log Y) ≤ log U ∧ log (F * U) ≤ Y ^ b ∧
        (m.primeFactors.card : ℝ) ≤ Y ^ (ε / 5) := by
  obtain ⟨A, hA, hcount⟩ := exists_pow_card_primeFactors_le_mul_rpow (C := exp 1)
    (ε := 1 / 8) (one_le_exp (by norm_num)) (by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), eventually_twist_selection_log_growth hε C,
    eventually_log_mul_le_rpow_of_fixedWidth hb,
    (tendsto_rpow_atTop (by positivity : 0 < ε / 5)).eventually_ge_atTop (2 * log A)] with
    Y hY hgrowth hheight hlarge
  intro m U F hm hUlo hUhi hF hFU
  refine ⟨hgrowth m U hm hUlo, hheight hUhi hF hFU, ?_⟩
  rcases eq_or_ne m 0 with rfl | hm₀
  · simpa using rpow_nonneg (zero_lt_one.trans hY).le (ε / 5)
  have hmod : log m ≤ 4 * Y ^ (ε / 5) := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (log_pos hY))
    linarith only [hm, hUhi]
  have hpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm₀)
  have hlog := log_le_log (pow_pos (exp_pos 1) _) (hcount m hm₀)
  rw [log_pow, log_exp, mul_one, log_mul hA.ne' (rpow_pos_of_pos hpos _).ne', log_rpow hpos] at hlog
  linarith only [hlog, hmod, hlarge]

end TauCeti
