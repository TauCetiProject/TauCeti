/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Group.Indicator
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Potter's bounds: examples

Potter's bounds for a measurable function `U`, regularly varying with index `ρ`, are
`U y / U x ≤ C max ((y / x) ^ (ρ + ε)) ((y / x) ^ (ρ - ε))`, with `ε > 0`. They hold for all large
`x` and `y` if `C > 1`. If `x₁ > 0` and `log (U x)` is bounded on `[x₁, M]` for every `M`, they also
hold for all `x, y ≥ x₁` with some `C`.

* For the powers `U x = x ^ ρ` the bound holds with `C = 1`, for every `ε` and all `x, y > 0`.
* For the logarithm, `ε = 1 / 10` and `y = x²`, the bound is `2 ≤ C x ^ (1 / 10)`, for large `x`.
  Some constant serves for all `x, y ≥ 2`.
* For the logarithm, `ε = 0` is not allowed: `log y / log x` is unbounded on every half-line.
* In general `C = 1` is not allowed. The function equal to `1 + 1 / n` at the integers `n ≥ 1` and
  to `1` elsewhere is slowly varying, but for every `ε` its ratio at `n` and a close point exceeds
  the bound with `C = 1`.
-/

public section

open Filter Real Set Topology

namespace TauCeti.Examples.Potter

/-- For a power, Potter's bound holds with the constant `1`, for every real `ε` and on all of
`(0, ∞)`. -/
example {ρ ε x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y ^ ρ / x ^ ρ ≤ 1 * max ((y / x) ^ (ρ + ε)) ((y / x) ^ (ρ - ε)) := by
  rw [one_mul, ← div_rpow hy.le hx.le]
  exact (convexOn_rpow_left (div_pos hy hx)).le_max_of_mem_segment (mem_univ _) (mem_univ _)
    (mem_segment_add_sub ρ ε)

/-- For the logarithm, `ε = 1 / 10`, `C = 3 / 2` and `y = x²`, Potter's bound compares the constant
ratio `log (x²) / log x = 2` with `C x ^ (1 / 10)`, for all large `x`. -/
example : ∀ᶠ x : ℝ in atTop, log (x ^ 2) / log x = 2 ∧ 2 ≤ 3 / 2 * x ^ (1 / 10 : ℝ) := by
  obtain ⟨x₀, -, -, h⟩ := isRegularlyVarying_log.potter_bound measurable_log
    (ε := 1 / 10) (C := 3 / 2) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop x₀, eventually_gt_atTop 1] with x hx h1
  have hratio : log (x ^ 2) / log x = 2 := by
    rw [log_pow, Nat.cast_ofNat, mul_div_cancel_right₀ _ (log_pos h1).ne']
  have hle := h x (x ^ 2) hx (hx.trans (le_self_pow₀ h1.le two_ne_zero))
  rw [hratio, pow_two, mul_div_cancel_right₀ _ (by positivity),
    max_eq_left (rpow_le_rpow_of_exponent_le h1.le (by norm_num)), zero_add] at hle
  exact ⟨hratio, hle⟩

/-- For the logarithm, one constant serves for all `x, y ≥ 2`, where the logarithm is bounded away
from `0`. -/
example {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ x y : ℝ, 2 ≤ x → 2 ≤ y →
      |log y / log x| ≤ C * max ((y / x) ^ (0 + ε)) ((y / x) ^ (0 - ε)) := by
  refine isRegularlyVarying_log.potter_bound_of_abs_log_le measurable_log two_pos (fun M ↦ ?_) hε
  have h (x : ℝ) (hx : x ∈ Icc 2 M) : 1 < x := one_lt_two.trans_le hx.1
  simpa only [Real.norm_eq_abs] using isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_log.mono fun x hx ↦ (one_pos.trans (h x hx)).ne').log
      fun x hx ↦ (log_pos (h x hx)).ne')

/-- **Negative control for `ε > 0`.** For the logarithm and `ε = 0`, no constant and no half-line
satisfy the bound: it would say that `log y / log x` is bounded. -/
example : ¬ ∃ C x₀ : ℝ, ∀ x y : ℝ, x₀ ≤ x → x₀ ≤ y →
    log y / log x ≤ C * max ((y / x) ^ (0 + 0 : ℝ)) ((y / x) ^ (0 - 0 : ℝ)) := by
  rintro ⟨C, x₀, h⟩
  have hx : 0 < log (max x₀ 2) := log_pos (one_lt_two.trans_le (le_max_right _ _))
  obtain ⟨y, hy, hlarge⟩ := ((eventually_ge_atTop x₀).and
    ((tendsto_log_atTop.atTop_div_const hx).eventually_gt_atTop C)).exists
  exact hlarge.not_ge (by simpa using h _ y (le_max_left _ _) hy)

/-- **Negative control for `C > 1`.** The function `1 + 1 / n` at the integers `n ≥ 1`, and `1`
elsewhere, is measurable and slowly varying, but does not satisfy Potter's bound with `C = 1`,
whatever `ε` is. -/
example : let U : ℝ → ℝ := fun x ↦ 1 + (range ((↑) : ℕ → ℝ)).indicator (·⁻¹) x
    Measurable U ∧ IsRegularlyVarying 0 U ∧
      ∀ ε x₀ : ℝ, ¬ ∀ x y : ℝ, x₀ ≤ x → x₀ ≤ y →
        U y / U x ≤ 1 * max ((y / x) ^ (0 + ε)) ((y / x) ^ (0 - ε)) := by
  intro U
  refine ⟨(measurable_inv.indicator (countable_range _).measurableSet).const_add 1, ?_,
    fun ε x₀ h ↦ ?_⟩
  · refine (isRegularlyVarying_const one_pos).of_tendsto_div (k := 1) ?_ one_pos
    have : Tendsto ((range ((↑) : ℕ → ℝ)).indicator (·⁻¹)) atTop (𝓝 (0 : ℝ)) :=
      squeeze_zero_norm (norm_indicator_le_norm_self _)
        (tendsto_zero_iff_norm_tendsto_zero.1 tendsto_inv_atTop_zero)
    simpa [U] using this.const_add 1
  · obtain ⟨n, hn⟩ := exists_nat_gt (max x₀ 0)
    obtain ⟨hn₀, hn0⟩ := max_lt_iff.1 hn
    -- Let `x` decrease to `y = n`: the bound tends to `1`, and the ratio is `1 + 1 / n`.
    have hlim : Tendsto (fun x : ℝ ↦ 1 * max ((n / x) ^ (0 + ε)) ((n / x) ^ (0 - ε))) (𝓝[>] n)
        (𝓝 1) := by
      have hdiv : ContinuousAt (fun x : ℝ ↦ n / x) n := by fun_prop (disch := exact hn0.ne')
      have hcont := ((hdiv.rpow_const (p := 0 + ε) (Or.inl (by simp [hn0.ne']))).max
        (hdiv.rpow_const (p := 0 - ε) (Or.inl (by simp [hn0.ne'])))).const_mul 1
      simpa [hn0.ne'] using hcont.mono_left nhdsWithin_le_nhds
    have hle : 1 + (n : ℝ)⁻¹ ≤ 1 := by
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT (show (n : ℝ) < n + 1 by linarith)] with x hx
      have hxn : x ∉ range ((↑) : ℕ → ℝ) := by
        rintro ⟨k, rfl⟩
        have h₁ : n < k := by exact_mod_cast hx.1
        have h₂ : k < n + 1 := by exact_mod_cast hx.2
        omega
      simpa [U, hxn] using h x n (hn₀.le.trans hx.1.le) hn₀.le
    linarith [inv_pos.2 hn0]

end TauCeti.Examples.Potter
