/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.ResToImagAxis
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.SeriesDerivative

/-!
# `q`-series on the imaginary axis

Let `N > 0` and let `f : ℍ → ℂ` be given everywhere by a series
`f(τ) = ∑_{n ≥ 0} a(n) exp(2πi n τ / N)`. On the imaginary axis `τ = it` this is the series
`∑ a(n) exp(-2π n t / N)`. If `a(0) = 0`, then `f(it)` decays exponentially as `t → ∞`, faster than
every power of `t`. If the coefficients are real and nonnegative, each term is bounded by the full
sum, so `f(it) → 0` as `t → 0⁺` forces every coefficient to vanish.

## Main results

* `TauCeti.UpperHalfPlane.hasSum_resToImagAxis_of_hasSum_cexp`: the series on the imaginary axis.
* `TauCeti.UpperHalfPlane.norm_resToImagAxis_le_of_hasSum_cexp`: the explicit bound
  `‖f(it)‖ ≤ C exp(-2π t / N)` for `t ≥ 1` when the constant coefficient vanishes.
* `TauCeti.UpperHalfPlane.tendsto_rpow_mul_norm_resToImagAxis_of_hasSum_cexp`: decay faster than
  every power of `t` at `i∞` when the constant coefficient vanishes.
* `TauCeti.UpperHalfPlane.coeff_eq_zero_of_tendsto_resToImagAxis`: nonnegative coefficients of a
  series tending to `0` at the cusp `0` vanish.
-/

public section

open UpperHalfPlane Complex Filter Topology
open scoped Real

namespace TauCeti.UpperHalfPlane

variable {N : ℝ} {f : ℍ → ℂ}

/-- On the imaginary axis `τ = it`, a series `f(τ) = ∑ a(n) exp(2πi n τ / N)` is
`f(it) = ∑ a(n) exp(-2π n t / N)`. -/
theorem hasSum_resToImagAxis_of_hasSum_cexp {a : ℕ → ℂ}
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ))
    {t : ℝ} (ht : 0 < t) :
    HasSum (fun n : ℕ ↦ a n * Real.exp (-(2 * π * n * t / N))) (resToImagAxis f t) := by
  have h := hf ⟨I * t, by simpa using ht⟩
  simp only [Periodic.exp_two_pi_mul_I_mul_natCast_mul_I_mul_div] at h
  rwa [resToImagAxis_of_pos _ ht]

/-- **Explicit exponential bound at `i∞`.** If `f(τ) = ∑ a(n) exp(2πi n τ / N)` on `ℍ` with
`N > 0` and `a(0) = 0`, then `‖f(it)‖ ≤ C exp(-2π t / N)` for all `t ≥ 1`, with
`C = exp(2π / N) ∑ ‖a(n)‖ exp(-2π n / N)`. -/
theorem norm_resToImagAxis_le_of_hasSum_cexp {a : ℕ → ℂ} (hN : 0 < N) (ha0 : a 0 = 0)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ))
    {t : ℝ} (ht : 1 ≤ t) :
    ‖resToImagAxis f t‖ ≤ Real.exp (2 * π / N) *
      (∑' n : ℕ, ‖a n‖ * Real.exp (-(2 * π * n * 1 / N))) * Real.exp (-(2 * π / N) * t) := by
  have hs := fun t (ht : 0 < t) ↦
    summable_norm_mul_exp_of_summable_cexp hN (fun τ ↦ (hf τ).summable) ht
  have hterm : ∀ n : ℕ, ‖a n‖ * Real.exp (-(2 * π * n * t / N)) ≤
      Real.exp (2 * π / N) * Real.exp (-(2 * π / N) * t) *
        (‖a n‖ * Real.exp (-(2 * π * n * 1 / N))) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [ha0]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have key : 0 ≤ 2 * π / N * (((n : ℝ) - 1) * (t - 1)) :=
      mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
    have he : Real.exp (-(2 * π * n * t / N)) ≤ Real.exp (2 * π / N) *
        Real.exp (-(2 * π / N) * t) * Real.exp (-(2 * π * n * 1 / N)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      have : -(2 * π * n * t / N) = 2 * π / N + -(2 * π / N) * t + -(2 * π * n * 1 / N) -
          2 * π / N * (((n : ℝ) - 1) * (t - 1)) := by ring
      linarith
    calc ‖a n‖ * Real.exp (-(2 * π * n * t / N)) ≤ ‖a n‖ * (Real.exp (2 * π / N) *
          Real.exp (-(2 * π / N) * t) * Real.exp (-(2 * π * n * 1 / N))) :=
          mul_le_mul_of_nonneg_left he (norm_nonneg _)
      _ = _ := by ring
  calc ‖resToImagAxis f t‖ ≤ ∑' n : ℕ, ‖a n‖ * Real.exp (-(2 * π * n * t / N)) :=
        (hasSum_resToImagAxis_of_hasSum_cexp hf (by linarith)).norm_le_of_bounded
          (hs t (by linarith)).hasSum fun n ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    _ ≤ ∑' n : ℕ, Real.exp (2 * π / N) * Real.exp (-(2 * π / N) * t) *
        (‖a n‖ * Real.exp (-(2 * π * n * 1 / N))) :=
        Summable.tsum_le_tsum hterm (hs t (by linarith)) ((hs 1 one_pos).mul_left _)
    _ = _ := by
        rw [tsum_mul_left]
        ring

/-- **Rapid decay at `i∞`.** If `f(τ) = ∑ a(n) exp(2πi n τ / N)` on `ℍ` with `N > 0` and
`a(0) = 0`, then `t ^ s ‖f(it)‖ → 0` as `t → ∞`, for every real `s`. For the explicit exponential
bound see `norm_resToImagAxis_le_of_hasSum_cexp`. -/
theorem tendsto_rpow_mul_norm_resToImagAxis_of_hasSum_cexp {a : ℕ → ℂ} (hN : 0 < N)
    (ha0 : a 0 = 0)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ)) (s : ℝ) :
    Tendsto (fun t ↦ t ^ s * ‖resToImagAxis f t‖) atTop (𝓝 0) := by
  set C := Real.exp (2 * π / N) * ∑' n : ℕ, ‖a n‖ * Real.exp (-(2 * π * n * 1 / N))
  have hlim : Tendsto (fun t ↦ C * (t ^ s * Real.exp (-(2 * π / N) * t))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s _ (by positivity)).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le s) (norm_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with t ht
    calc t ^ s * ‖resToImagAxis f t‖ ≤ t ^ s * (C * Real.exp (-(2 * π / N) * t)) :=
          mul_le_mul_of_nonneg_left (norm_resToImagAxis_le_of_hasSum_cexp hN ha0 hf ht)
            (Real.rpow_nonneg (by linarith) s)
      _ = C * (t ^ s * Real.exp (-(2 * π / N) * t)) := by ring

/-- **Vanishing from the full-sum comparison.** If `f(τ) = ∑ a(n) exp(2πi n τ / N)` on `ℍ` with
real `a(n) ≥ 0`, and `f(it) → 0` as `t → 0⁺`, then every coefficient vanishes: each term
`a(n) exp(-2π n t / N)` is bounded by the full sum `f(it)`. -/
theorem coeff_eq_zero_of_tendsto_resToImagAxis {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ (a n : ℂ) * cexp (2 * π * I * n * τ / N)) (f τ))
    (h : Tendsto (resToImagAxis f) (𝓝[>] 0) (𝓝 0)) (n : ℕ) : a n = 0 := by
  refine le_antisymm ?_ (ha n)
  have hc : Tendsto (fun t : ℝ ↦ a n * Real.exp (-(2 * π * n * t / N))) (𝓝[>] 0) (𝓝 (a n)) := by
    have : Continuous fun t : ℝ ↦ a n * Real.exp (-(2 * π * n * t / N)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hre : Tendsto (Complex.re ∘ resToImagAxis f) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_re.tendsto 0).comp h
  refine le_of_tendsto_of_tendsto hc hre ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hs := Complex.hasSum_re (hasSum_resToImagAxis_of_hasSum_cexp hf ht)
  simp only [← Complex.ofReal_mul, Complex.ofReal_re] at hs
  exact le_hasSum hs n fun m _ ↦ mul_nonneg (ha m) (Real.exp_pos _).le

end TauCeti.UpperHalfPlane
