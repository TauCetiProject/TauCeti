/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import TauCeti.Analysis.SpecialFunctions.Exp.StretchedDecay
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic prime windows for cyclic hosts

The two auxiliary primes of a cyclic host are chosen at a common scale `Y`. Their
logarithms have sizes `Y^(ε/5)` and `Y^(ε/5) * log² Y`, respectively. These windows
make the primes larger than the polynomial thresholds for the wild-kernel estimate,
while keeping their product below the exponential threshold of that estimate.
The same upper bounds control the conductor after adjoining a dyadic layer.

A pair chosen at a search scale `Y` serves at every scale `x ∈ [Y, Y^J]`: the lower
logarithmic bounds lose a factor of `J` in the exponent, but the upper bounds do not.

The prime-window scales come from Levent Alpöge's `UpperTheory.Top.GChi` in
[`Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean`][supply], and their transfer
across a power window from his `UpperTheory.Top.VWin`.

[supply]: https://github.com/leanprover-community/riemann-hypothesis/blob/40e56bab026552e089d7afcfeff08d2defb9c005/src/Development/AutomorphicArithmetic/CharacterBoxes/Supply.lean
-/

public section

open Filter Real
open scoped Topology

namespace TauCeti

private theorem eventually_auxiliary_prime_windows_log_budget (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ Y : ℝ in atTop, Y ^ a * (1 + log Y ^ 2) ≤ Y ^ (a + δ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) hδ).bound (show 0 < (1 / 2 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (1 : ℝ), h,
    (tendsto_rpow_atTop hδ).eventually_ge_atTop 2] with Y hY hlog hpow
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (log Y)),
    abs_of_nonneg (rpow_nonneg (by positivity : 0 ≤ Y) _)] at hlog
  calc
    _ ≤ Y ^ a * Y ^ δ := by gcongr; linarith
    _ = _ := (Real.rpow_add (by positivity : 0 < Y) _ _).symm

private theorem eventually_auxiliary_prime_windows_log_lower {ε J : ℝ} (hε : 0 < ε) (hJ : 0 < J) :
    ∀ᶠ x : ℝ in atTop, ∀ Y ≥ x ^ (1 / J),
      x ^ (ε / (6 * J)) ≤ Y ^ (ε / 5) / 2 ∧
      x ^ (ε / (5 * J)) ≤ Y ^ (ε / 5) * log Y ^ 2 / 2 := by
  have hYt : Tendsto (fun x : ℝ ↦ x ^ (1 / J)) atTop atTop := tendsto_rpow_atTop (by positivity)
  obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp (tendsto_log_atTop.eventually_ge_atTop (2 : ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hYt.eventually_ge_atTop y₀,
    (tendsto_rpow_atTop (by positivity : 0 < ε / (30 * J))).eventually_ge_atTop 2]
    with x hx hxy hlarge Y hY
  have hx₀ : 0 < x := by positivity
  have hY₀ : 0 ≤ Y := (rpow_nonneg hx₀.le _).trans hY
  have hscale : x ^ (ε / (5 * J)) ≤ Y ^ (ε / 5) := by
    calc
      _ = (x ^ (1 / J)) ^ (ε / 5) := by
        rw [← Real.rpow_mul hx₀.le]
        congr 1
        ring
      _ ≤ _ := rpow_le_rpow (rpow_nonneg hx₀.le _) hY (by positivity)
  have hsplit : x ^ (ε / (5 * J)) = x ^ (ε / (6 * J)) * x ^ (ε / (30 * J)) := by
    rw [← Real.rpow_add hx₀]
    congr 1
    ring
  have hlog : 2 ≤ log Y := hy₀ Y (hxy.trans hY)
  constructor
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      _ ≤ x ^ (ε / (6 * J)) * x ^ (ε / (30 * J)) := by gcongr
      _ = _ := hsplit.symm
      _ ≤ _ := hscale
  · apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    refine (mul_le_mul_of_nonneg_right hscale (by norm_num)).trans ?_
    exact mul_le_mul_of_nonneg_left (by nlinarith) (rpow_nonneg hY₀ _)

private theorem eventually_auxiliary_prime_windows_lt {a : ℝ} (ha : 0 < a) (r C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ n : ℕ, x ^ a ≤ log (n : ℝ) → 2 * x ^ r + C < n := by
  let R := max r 0
  let B := 3 + |C|
  have hB : 0 < B := by dsimp [B]; positivity
  have h := (isLittleO_exp_neg_mul_rpow_rpow_atTop one_pos ha (-R)).bound (one_div_pos.mpr hB)
  filter_upwards [eventually_ge_atTop (1 : ℝ), h] with x hx hsmall n hn
  have hx₀ : 0 < x := by positivity
  have hcompare : B * x ^ R ≤ exp (x ^ a) := by
    apply (div_le_div_iff_of_pos_left zero_lt_one (exp_pos _) (by positivity)).mp
    rw [Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (rpow_nonneg hx₀.le _)] at hsmall
    simpa only [neg_mul, one_mul, exp_neg, Real.rpow_neg hx₀.le,
      inv_eq_one_div, one_div_mul_one_div] using hsmall
  have hpoly : 2 * x ^ r + C < B * x ^ R := by
    have hR := one_le_rpow hx (show 0 ≤ R from le_max_right ..)
    have hr := rpow_le_rpow_of_exponent_le hx (show r ≤ R from le_max_left ..)
    dsimp only [B]
    nlinarith [le_abs_self C, mul_nonneg (abs_nonneg C) (sub_nonneg.mpr hR)]
  have hexp (n : ℕ) (hn : x ^ a ≤ log (n : ℝ)) : exp (x ^ a) ≤ n := by
    have hpos : 0 < (n : ℝ) := (Nat.cast_nonneg n).lt_of_ne' fun he ↦ by
      rw [he, log_zero] at hn
      exact (rpow_pos_of_pos hx₀ _).not_ge hn
    simpa only [exp_log hpos] using Real.exp_le_exp.mpr hn
  exact hpoly.trans_le (hcompare.trans (hexp n hn))

/-- Uniform bounds for the two auxiliary-prime windows. If `Y ≥ x^(1/J)`, then both primes
exceed `2 * x^r + C` and their logarithms satisfy the two lower bounds needed for the host.
The sum of the logarithms is at most `Y^(ε/4)`. When also `Y ≤ x`, the second logarithm is at
most `x^(ε/4)` and the product fits the conductor budget at `x`. Primality is not used. -/
theorem eventually_auxiliary_prime_window_bounds {ε J : ℝ} (hε : 0 < ε) (hJ : 0 < J) (r C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ Y ≥ x ^ (1 / J), ∀ q d : ℕ,
      log (q : ℝ) ∈ Set.Icc (Y ^ (ε / 5) / 2) (Y ^ (ε / 5)) →
      log (d : ℝ) ∈ Set.Icc (Y ^ (ε / 5) * log Y ^ 2 / 2) (Y ^ (ε / 5) * log Y ^ 2) →
      2 * x ^ r + C < min (q : ℝ) (d : ℝ) ∧
      x ^ (ε / (6 * J)) ≤ log (q : ℝ) ∧ x ^ (ε / (5 * J)) ≤ log (d : ℝ) ∧
      log (q : ℝ) + log (d : ℝ) ≤ Y ^ (ε / 4) ∧
      (Y ≤ x → log (d : ℝ) ≤ x ^ (ε / 4) ∧
        log (q : ℝ) + log (d : ℝ) ≤ x ^ (ε / 5) * (1 + log x ^ 2)) := by
  obtain ⟨z, hz⟩ := eventually_atTop.mp
    (eventually_auxiliary_prime_windows_log_budget (ε / 5) (δ := ε / 20) (by positivity))
  rw [show ε / 5 + ε / 20 = ε / 4 by ring] at hz
  have hYt : Tendsto (fun x : ℝ ↦ x ^ (1 / J)) atTop atTop := tendsto_rpow_atTop (by positivity)
  filter_upwards [hYt.eventually_ge_atTop (max 1 z), eventually_ge_atTop (1 : ℝ),
    eventually_auxiliary_prime_windows_log_lower hε hJ,
    eventually_auxiliary_prime_windows_lt (a := ε / (6 * J)) (by positivity) r C]
    with x hxz hx hlo hpoly Y hY q d hq hd
  have hY₁ : 1 ≤ Y := (le_max_left ..).trans (hxz.trans hY)
  obtain ⟨hqlo, hdlo⟩ := hlo Y hY
  have hq' := hqlo.trans hq.1
  have hd' := hdlo.trans hd.1
  have he : ε / (6 * J) ≤ ε / (5 * J) := by
    exact div_le_div_of_nonneg_left hε.le (by positivity) (by linarith)
  have hdq := (rpow_le_rpow_of_exponent_le hx he).trans hd'
  have hupper : log (q : ℝ) + log (d : ℝ) ≤ Y ^ (ε / 5) * (1 + log Y ^ 2) := by
    linarith only [hq.2, hd.2]
  have hsum := hupper.trans (hz Y ((le_max_right ..).trans (hxz.trans hY)))
  refine ⟨lt_min (hpoly q hq') (hpoly d hdq), hq', hd', hsum, fun hYx ↦ ⟨?_, ?_⟩⟩
  · exact (le_add_of_nonneg_left (log_natCast_nonneg q)).trans
      (hsum.trans (rpow_le_rpow (by positivity) hYx (by positivity)))
  · have hlog := Real.log_le_log (by positivity : 0 < Y) hYx
    exact hupper.trans (by gcongr; exact log_nonneg hY₁)

/-- A nonempty window `[Y, Y^J]` with `Y > 1` forces `J > 0`, and then `x^(1/J) ≤ Y` on it. -/
private theorem power_window_scale {J Y x : ℝ} (hY : 1 < Y) (hx : x ∈ Set.Icc Y (Y ^ J)) :
    0 < J ∧ x ^ (1 / J) ≤ Y := by
  have hJ : 0 < J := by
    by_contra! h
    exact hY.not_ge (hx.1.trans (hx.2.trans (rpow_le_one_of_one_le_of_nonpos hY.le h)))
  refine ⟨hJ, ?_⟩
  calc
    _ ≤ (Y ^ J) ^ (1 / J) := rpow_le_rpow (by linarith [hx.1]) hx.2 (by positivity)
    _ = Y := by rw [← rpow_mul (by linarith), mul_one_div_cancel hJ.ne', rpow_one]

/-- A statement holding eventually in `x` for all `Y ≥ x^(1/J)` holds eventually in `Y` for all
`x ∈ [Y, Y^J]`. -/
private theorem eventually_forall_mem_power_window {J : ℝ} {P : ℝ → ℝ → Prop}
    (h : 0 < J → ∀ᶠ x : ℝ in atTop, ∀ Y ≥ x ^ (1 / J), P x Y) :
    ∀ᶠ Y : ℝ in atTop, ∀ x ∈ Set.Icc Y (Y ^ J), P x Y := by
  rcases le_or_gt J 0 with hJ | hJ
  · filter_upwards [eventually_gt_atTop 1] with Y hY x hx
    exact absurd (power_window_scale hY hx).1 hJ.not_gt
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp (h hJ)
  filter_upwards [eventually_gt_atTop 1, eventually_ge_atTop x₀] with Y hY hY₀ x hx
  exact hx₀ x (hY₀.trans hx.1) Y (power_window_scale hY hx).2

/-- The selected prime windows at the search scale `Y` give the common splitting cutoff and the
logarithmic size bounds at every scale `x ∈ [Y, Y^J]`. The threshold is chosen before the
primes and the scale `x`. Primality is not used. -/
theorem eventually_auxiliary_prime_bounds_on_power_window {ε : ℝ} (hε : 0 < ε) (J : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ x ∈ Set.Icc Y (Y ^ J), ∀ q d : ℕ,
      log (q : ℝ) ∈ Set.Icc (Y ^ (ε / 5) / 2) (Y ^ (ε / 5)) →
      log (d : ℝ) ∈ Set.Icc (Y ^ (ε / 5) * log Y ^ 2 / 2) (Y ^ (ε / 5) * log Y ^ 2) →
      max 12 (x ^ (ε / (5 * J))) ≤ Y ^ (ε / 5) ∧
        x ^ (ε / (6 * J)) ≤ log (q : ℝ) ∧
        x ^ (19 * ε / (100 * J)) ≤ log (q : ℝ) ∧ log (q : ℝ) ≤ x ^ (ε / 5 + ε / 100) ∧
        x ^ (ε / (5 * J)) ≤ log (d : ℝ) ∧ log (d : ℝ) ≤ x ^ (ε / 5 + ε / 100) := by
  filter_upwards [eventually_gt_atTop 1,
    (tendsto_rpow_atTop (by positivity : 0 < ε / 5)).eventually_ge_atTop 12,
    eventually_const_mul_rpow_le_rpow (by linarith : 19 * ε / 100 < ε / 5) 2,
    eventually_auxiliary_prime_windows_log_budget (ε / 5) (δ := ε / 100) (by positivity),
    eventually_forall_mem_power_window fun hJ ↦
      eventually_auxiliary_prime_window_bounds hε hJ 0 0] with
    Y hY hB hgap hbudget hwin x hx q d hq hd
  have hY₀ := zero_lt_one.trans hY
  have hx₀ : 0 ≤ x := hY₀.le.trans hx.1
  obtain ⟨-, hxY⟩ := power_window_scale hY hx
  obtain ⟨-, hq', hd', -, -⟩ := hwin x hx q d hq hd
  have transfer (s : ℝ) (hs : 0 ≤ s) : x ^ (s / J) ≤ Y ^ s := calc
    _ = (x ^ (1 / J)) ^ s := by rw [← rpow_mul hx₀]; congr 1; ring
    _ ≤ Y ^ s := rpow_le_rpow (rpow_nonneg hx₀ _) hxY hs
  have hcut : x ^ (ε / (5 * J)) ≤ Y ^ (ε / 5) := by
    rw [← div_div]; exact transfer _ (by positivity)
  have hq19 : x ^ (19 * ε / (100 * J)) ≤ log (q : ℝ) := by
    rw [← div_div]
    exact (transfer _ (by positivity)).trans (by linarith only [hgap, hq.1])
  have hsum : log (q : ℝ) + log (d : ℝ) ≤ x ^ (ε / 5 + ε / 100) := calc
    _ ≤ Y ^ (ε / 5) * (1 + log Y ^ 2) := by rw [mul_add, mul_one]; exact add_le_add hq.2 hd.2
    _ ≤ Y ^ (ε / 5 + ε / 100) := hbudget
    _ ≤ _ := rpow_le_rpow hY₀.le hx.1 (by positivity)
  exact ⟨max_le hB hcut, hq', hq19, by linarith only [hsum, log_natCast_nonneg d], hd',
    by linarith only [hsum, log_natCast_nonneg q]⟩

/-- Throughout the power window `[Y, Y^J]`, at sufficiently large search scales, the second
prime is at least `x²`, and its logarithm costs at most `d / (2 * x)` and at most `x^(ε/4)`. -/
theorem eventually_auxiliary_prime_second_large_on_power_window {ε : ℝ} (hε : 0 < ε) (J : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ x ∈ Set.Icc Y (Y ^ J), ∀ d : ℕ,
      log (d : ℝ) ∈ Set.Icc (Y ^ (ε / 5) * log Y ^ 2 / 2) (Y ^ (ε / 5) * log Y ^ 2) →
      x ^ 2 ≤ d ∧ 2 * x ≤ d / log (d : ℝ) ∧ log (d : ℝ) ≤ x ^ (ε / 4) := by
  filter_upwards [eventually_gt_atTop 1,
    eventually_auxiliary_prime_windows_log_budget (ε / 5) (δ := ε / 20) (by positivity),
    eventually_forall_mem_power_window (P := fun x Y ↦
      x ^ (ε / (5 * J)) ≤ Y ^ (ε / 5) * log Y ^ 2 / 2 ∧
        ∀ n : ℕ, x ^ (ε / (5 * J)) ≤ log (n : ℝ) → 2 * x ^ (2 + ε / 4) + 0 < n) fun hJ ↦ by
      filter_upwards [eventually_auxiliary_prime_windows_log_lower hε hJ,
        eventually_auxiliary_prime_windows_lt (a := ε / (5 * J)) (by positivity) (2 + ε / 4) 0]
        with x hlo hlt Y hY
      exact ⟨(hlo Y hY).2, hlt⟩] with Y hY hbudget hwin x hx d hd
  have hY₀ := zero_lt_one.trans hY
  have hx₁ := hY.le.trans hx.1
  have hx₀ := zero_lt_one.trans_le hx₁
  obtain ⟨hlo, hlt⟩ := hwin x hx
  have hdx := hlo.trans hd.1
  have hdpos : 0 < log (d : ℝ) := (rpow_pos_of_pos hx₀ _).trans_le hdx
  have hlog : log (d : ℝ) ≤ x ^ (ε / 4) := calc
    _ ≤ Y ^ (ε / 5) * (1 + log Y ^ 2) := by
      nlinarith only [hd.2, rpow_nonneg hY₀.le (ε / 5)]
    _ ≤ Y ^ (ε / 5 + ε / 20) := hbudget
    _ = Y ^ (ε / 4) := by congr 1; ring
    _ ≤ _ := rpow_le_rpow hY₀.le hx.1 (by positivity)
  have hlarge := (hlt d hdx).le
  rw [add_zero] at hlarge
  refine ⟨?_, (le_div_iff₀ hdpos).mpr ?_, hlog⟩
  · rw [← rpow_two]
    exact (rpow_le_rpow_of_exponent_le hx₁ (by linarith only [hε])).trans
      ((le_mul_of_one_le_left (rpow_nonneg hx₀.le _) (by norm_num)).trans hlarge)
  · calc
      2 * x * log (d : ℝ) ≤ 2 * x * x ^ (ε / 4) := by gcongr
      _ = 2 * x ^ (1 + ε / 4) := by rw [rpow_add hx₀, rpow_one, mul_assoc]
      _ ≤ 2 * x ^ (2 + ε / 4) := by gcongr; linarith
      _ ≤ _ := hlarge

/-- A conductor dividing the positive modulus `lcm D f * q * d`, where `f` is fixed and the
layer level `D` is polynomially bounded in `x`, lies beneath the thin-scale conductor cutoff.
The input on `log q + log d` is supplied by the auxiliary-prime windows at `Y ≤ x`. -/
theorem eventually_log_cyclic_host_conductor_le {ε : ℝ} (hε : 0 ≤ ε) (f : ℕ) (A : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ D q d N : ℕ, 0 < D.lcm f * q * d → N ∣ D.lcm f * q * d →
      (D : ℝ) ≤ x ^ A → log (q : ℝ) + log (d : ℝ) ≤ x ^ (ε / 5) * (1 + log x ^ 2) →
      log (N : ℝ) ≤ 2 * x ^ (ε / 5) * log x ^ 2 := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop
    (2 + |A| + log (f : ℝ))] with x hx hlog D q d N hpos hN hD hqd
  have hx₀ : 0 < x := by positivity
  obtain ⟨hprod, hd₀⟩ := Nat.mul_ne_zero_iff.mp hpos.ne'
  obtain ⟨hlcm, hq₀⟩ := Nat.mul_ne_zero_iff.mp hprod
  obtain ⟨hDpos, hfpos⟩ := Nat.lcm_pos_iff.mp (Nat.pos_of_ne_zero hlcm)
  have hle : N ≤ D * f * q * d := (Nat.le_of_dvd hpos hN).trans
    (Nat.mul_le_mul_right d (Nat.mul_le_mul_right q (Nat.lcm_le_mul hDpos hfpos)))
  have hle' : (N : ℝ) ≤ (D : ℝ) * f * q * d := by exact_mod_cast hle
  have h := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hN hpos)) hle'
  have hDreal : 0 < (D : ℝ) := Nat.cast_pos.mpr hDpos
  have hfreal : (f : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hfpos.ne'
  have hqreal : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq₀
  have hdreal : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₀
  have hDf := mul_ne_zero hDreal.ne' hfreal
  rw [Real.log_mul (mul_ne_zero hDf hqreal) hdreal, Real.log_mul hDf hqreal,
    Real.log_mul hDreal.ne' hfreal] at h
  have hDlog : log (D : ℝ) ≤ A * log x := by
    rw [← Real.log_rpow hx₀]
    exact Real.log_le_log hDreal hD
  have hlog₀ := log_natCast_nonneg f
  have hlog₁ : 1 ≤ log x := by linarith [abs_nonneg A]
  have hc : A * log x + log (f : ℝ) + 1 ≤ log x ^ 2 := by
    calc
      _ ≤ (A + log (f : ℝ) + 1) * log x := by
        nlinarith [mul_nonneg (add_nonneg hlog₀ zero_le_one) (sub_nonneg.mpr hlog₁)]
      _ ≤ _ := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self A]) (by linarith)
  have hxpow := one_le_rpow hx (by positivity : 0 ≤ ε / 5)
  nlinarith [mul_nonneg (sub_nonneg.mpr hxpow) (sub_nonneg.mpr (show 1 ≤ log x ^ 2 by nlinarith))]

end TauCeti
