/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import Mathlib.Data.Nat.Totient
import TauCeti.Analysis.SpecialFunctions.Log.Asymptotics

/-!
# Error budgets for square-root prime windows

A Gallagher-style estimate for primes in a progression modulo `M`, evaluated at `V`, has relative
error factor `exp (-(c * log V / log M)) + exp (-(c * √(log V)))`. This file shows that this factor
is at most any prescribed multiple of `Y^(-B)` once `log V` dominates `log Y * max (log M) (log Y)`
by a large constant. In particular this holds at both endpoints `U` and `√U` of a square-root
window under the scale separation `log U ≥ C log Y (log m + log Y)`, even for refined moduli as
large as `m * Y^A`. The lower endpoint contributes a negligible main term even against a lower
bound for the window count which has lost a factor of `m`.

## Main results

* `TauCeti.exists_eventually_exp_neg_mul_log_div_add_exp_neg_mul_sqrt_log_le_mul_rpow_of_le_log`:
  the error factor is at most `η * Y^(-B)` once `C * log Y * max (log M) (log Y) ≤ log V`.
* `TauCeti.mul_log_mul_max_log_le_log`: the square-root window scale and the refinement
  `M ≤ m * Y^A` give that hypothesis at every evaluation point `V ≥ √U`.
* `TauCeti.exists_eventually_exp_neg_mul_log_div_add_exp_neg_mul_sqrt_log_le_mul_rpow`:
  the error factor bound uniformly over a square-root window and its refined moduli.
* `TauCeti.eventually_rpow_le_mul_div_mul_totient_mul_log`: for every `c > 0` and `γ < 1`, a
  depleted count of size `c * U / (m * φ(m) * log U)` is at least `U^γ` for large `Y`, under the
  scale separation `log Y * (log m + log Y) ≤ log U`.
* `TauCeti.eventually_logIntegral_sqrt_div_totient_le`: `Li(√U) / φ(m)` is negligible against the
  depleted count scale for large `Y`, under the same scale separation.

## References

The error factor is the shape of the relative error in the prime number theorem in progressions
of P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11 (1970),
329–339. The square-root window application to Jacobi symbols follows the method of Levent
Alpöge's formalization of the Riemann hypothesis
(<https://github.com/leanprover-community/riemann-hypothesis>).
-/

public section

open Filter Real

namespace TauCeti

/-- Both terms of a Gallagher-style relative error factor at the point `V` for the modulus `M`
are bounded by any prescribed multiple of `Y^(-B)` once `log V` dominates
`log Y * max (log M) (log Y)` by a suitable constant `C`. -/
theorem exists_eventually_exp_neg_mul_log_div_add_exp_neg_mul_sqrt_log_le_mul_rpow_of_le_log
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (B : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ Y : ℝ in atTop, ∀ M V : ℝ, 1 < M →
      C * log Y * max (log M) (log Y) ≤ log V →
      exp (-(c * log V / log M)) + exp (-(c * √(log V))) ≤ η * Y ^ (-B) := by
  set D := max 1 (B + 1) / c with hD_def
  have hD : 0 < D := div_pos (zero_lt_one.trans_le (le_max_left ..)) hc
  refine ⟨max 1 (max D (D ^ 2)), le_max_left .., ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (2 / η : ℝ))] with Y hY M V hM hsize
  have hY₁ : 1 < Y := one_lt_two.trans_le ((le_max_left ..).trans hY)
  have hY₀ : 0 < Y := zero_lt_one.trans hY₁
  have hlogY : 0 < log Y := log_pos hY₁
  have hlogM : 0 < log M := log_pos hM
  have hmax {d : ℝ} (hd : d ≤ max 1 (max D (D ^ 2))) :
      d * log Y * max (log M) (log Y) ≤ log V :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hlogY.le)
      (hlogY.le.trans (le_max_right ..))).trans hsize
  have h₁ : D * log Y ≤ log V / log M := by
    rw [le_div_iff₀ hlogM]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (mul_nonneg hD.le hlogY.le)).trans
      (hmax ((le_max_left _ _).trans (le_max_right _ _)))
  have h₂ : D * log Y ≤ √(log V) := by
    refine le_sqrt_of_sq_le ?_
    calc
      (D * log Y) ^ 2 = D ^ 2 * log Y * log Y := by ring
      _ ≤ D ^ 2 * log Y * max (log M) (log Y) := by gcongr; exact le_max_right ..
      _ ≤ log V := hmax ((le_max_right _ _).trans (le_max_right _ _))
  have hdecay {z : ℝ} (hz : D * log Y ≤ z) : exp (-(c * z)) ≤ Y ^ (-B - 1) := by
    rw [le_rpow_iff_log_le (exp_pos _) hY₀, log_exp]
    have hD' : B + 1 ≤ c * D := by
      rw [hD_def, mul_div_cancel₀ _ hc.ne']
      exact le_max_right ..
    nlinarith only [mul_le_mul_of_nonneg_left hz hc.le, mul_le_mul_of_nonneg_right hD' hlogY.le]
  rw [mul_div_assoc]
  calc
    _ ≤ 2 * Y ^ (-B - 1) := by linarith [hdecay h₁, hdecay h₂]
    _ = (2 / Y) * Y ^ (-B) := by
      rw [rpow_sub hY₀, rpow_one]
      ring
    _ ≤ η * Y ^ (-B) := by
      gcongr
      exact (div_le_comm₀ hY₀ hη).mpr ((le_max_right ..).trans hY)

/-- In a square-root window, the scale separation `2 * max 1 A * C * log Y * (log m + log Y) ≤
log U` and the refinement `M ≤ m * Y^A` give `C * log Y * max (log M) (log Y) ≤ log V` at every
evaluation point `V ≥ √U`. -/
theorem mul_log_mul_max_log_le_log {A C Y : ℝ} {m : ℕ} {M U V : ℝ} (hC : 0 ≤ C) (hY : 1 ≤ Y)
    (hM : 0 < M) (hMY : M ≤ m * Y ^ A) (hU : 0 < U) (hV : √U ≤ V)
    (hsize : 2 * max 1 A * C * log Y * (log m + log Y) ≤ log U) :
    C * log Y * max (log M) (log Y) ≤ log V := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have hlogY : 0 ≤ log Y := log_nonneg hY
  have hm₀ : 0 ≤ log (m : ℝ) := log_natCast_nonneg m
  have hm₁ : 0 < (m : ℝ) :=
    pos_of_mul_pos_left (hM.trans_le hMY) (rpow_nonneg hY₀.le A)
  have hscale : log U / 2 ≤ log V := by
    rw [← log_sqrt hU.le]
    exact log_le_log (sqrt_pos.mpr hU) hV
  have hL : max (log M) (log Y) ≤ max 1 A * (log m + log Y) := by
    refine max_le ?_ ?_
    · calc
        log M ≤ log ((m : ℝ) * Y ^ A) := log_le_log hM hMY
        _ = log m + A * log Y := by rw [log_mul hm₁.ne' (rpow_pos_of_pos hY₀ A).ne', log_rpow hY₀]
        _ ≤ max 1 A * log m + max 1 A * log Y := by
          gcongr
          · exact le_mul_of_one_le_left hm₀ (le_max_left ..)
          · exact le_max_right ..
        _ = _ := (mul_add ..).symm
    · exact (le_add_of_nonneg_left hm₀).trans
        (le_mul_of_one_le_left (add_nonneg hm₀ hlogY) (le_max_left ..))
  calc
    C * log Y * max (log M) (log Y) ≤ C * log Y * (max 1 A * (log m + log Y)) := by gcongr
    _ = (2 * max 1 A * C * log Y * (log m + log Y)) / 2 := by ring
    _ ≤ log U / 2 := by gcongr
    _ ≤ log V := hscale

/-- Both terms of the relative prime-counting error are bounded by any prescribed multiple
of `Y^(-B)` in a square-root window. The threshold and scale constant are uniform over the
base modulus `m`, the refined modulus `M ≤ m * Y^A`, and evaluation points `V ≥ √U`. -/
theorem exists_eventually_exp_neg_mul_log_div_add_exp_neg_mul_sqrt_log_le_mul_rpow {c η : ℝ}
    (hc : 0 < c) (hη : 0 < η) (A B : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (M U V : ℝ),
      1 < M → M ≤ m * Y ^ A → 0 < U → √U ≤ V →
      C * log Y * (log m + log Y) ≤ log U →
      exp (-(c * log V / log M)) + exp (-(c * √(log V))) ≤ η * Y ^ (-B) := by
  obtain ⟨C, hC, h⟩ :=
    exists_eventually_exp_neg_mul_log_div_add_exp_neg_mul_sqrt_log_le_mul_rpow_of_le_log hc hη B
  refine ⟨2 * max 1 A * C, ?_, ?_⟩
  · nlinarith [le_max_left 1 A]
  filter_upwards [h, eventually_ge_atTop 1] with Y hY hY₁ m M U V hM hMY hU hV hsize
  exact hY M V hM <|
    mul_log_mul_max_log_le_log (zero_le_one.trans hC) hY₁ (zero_lt_one.trans hM) hMY hU hV hsize

/-- A depleted lower bound of size `c * U / (m * φ(m) * log U)` for a prime window
still implies a lower bound of `U^γ` for any fixed `γ < 1`. The bound holds eventually in `Y`,
uniformly over all `m > 0` and `U > 0` satisfying the scale separation
`log Y * (log m + log Y) ≤ log U`. -/
theorem eventually_rpow_le_mul_div_mul_totient_mul_log {c γ : ℝ} (hc : 0 < c) (hγ : γ < 1) :
    ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (U : ℝ), 0 < m → 0 < U →
      log Y * (log m + log Y) ≤ log U →
      U ^ γ ≤ c * (U / ((m : ℝ) * m.totient * log U)) := by
  set δ := (1 - γ) / 3 with hδ_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hγδ : γ + δ + δ + δ = 1 := by rw [hδ_def]; ring
  have hlog := (isLittleO_log_rpow_atTop hδ).def hc
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlog
  filter_upwards [Real.eventually_log_bounds_of_log_mul_log_add_log_le_log hδ 1,
    eventually_ge_atTop (max 2 T)] with Y hY hYlarge m U hm hU hsize
  obtain ⟨hmU, hYU⟩ := hY m U hsize
  have hY₁ : 1 < Y := one_lt_two.trans_le ((le_max_left ..).trans hYlarge)
  have hYU' : Y ≤ U := (log_le_log_iff (zero_lt_one.trans hY₁) hU).1 (by simpa using hYU)
  have hlogU : 0 < log U := log_pos (hY₁.trans_le hYU')
  have hm₁ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hφ : 0 < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hm' : (m : ℝ) ≤ U ^ δ := (le_rpow_iff_log_le hm₁ hU).mpr hmU
  have hφ' : (m.totient : ℝ) ≤ U ^ δ := (Nat.cast_le.mpr m.totient_le).trans hm'
  have hlog' : log U ≤ c * U ^ δ := by
    simpa only [Real.norm_eq_abs, abs_of_pos hlogU, abs_of_pos (rpow_pos_of_pos hU δ)] using
      hT U (((le_max_right ..).trans hYlarge).trans hYU')
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos (mul_pos hm₁ hφ) hlogU)]
  calc
    _ ≤ U ^ γ * (U ^ δ * U ^ δ * (c * U ^ δ)) := by gcongr
    _ = c * U ^ (γ + δ + δ + δ) := by
      simp only [rpow_add hU]
      ring
    _ = c * U := by rw [hγδ, rpow_one]

/-- The lower-end logarithmic integral divided by the totient is negligible even compared to
the depleted size `U / (m * φ(m) * log U)`. The bound holds eventually in `Y`, uniformly over all
`m` and `U > 0` satisfying the scale separation `log Y * (log m + log Y) ≤ log U`. -/
theorem eventually_logIntegral_sqrt_div_totient_le {η : ℝ} (hη : 0 < η) (B : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (U : ℝ), 0 < U →
      log Y * (log m + log Y) ≤ log U →
      TauCeti.Real.logIntegral (√U) / m.totient ≤
        (η * Y ^ (-B)) * (U / ((m : ℝ) * m.totient * log U)) := by
  filter_upwards [Real.eventually_log_bounds_of_log_mul_log_add_log_le_log
      (by norm_num : (0 : ℝ) < 1) (4 * (max 0 B + 1)),
    eventually_rpow_le_mul_div_mul_totient_mul_log (c := 1) (γ := 3 / 4) one_pos (by norm_num),
    eventually_ge_atTop (max 4 (1 / (η * log 2) : ℝ))] with Y hY hcount hYlarge m U hU hsize
  rcases eq_zero_or_pos m with rfl | hm
  · simp
  have hY₁ : 1 < Y := by linarith [(le_max_left _ _).trans hYlarge]
  have hY₀ := zero_lt_one.trans hY₁
  have hlog2 := log_pos (one_lt_two : (1 : ℝ) < 2)
  have hexp : 1 ≤ max 0 B + 1 := le_add_of_nonneg_left (le_max_left ..)
  have hpow : Y ^ (4 * (max 0 B + 1)) ≤ U :=
    (rpow_le_iff_le_log hY₀ hU).mpr
      ((mul_le_mul_of_nonneg_right (le_max_right ..) (log_pos hY₁).le).trans (hY m U hsize).2)
  have hquarter : Y ^ (B + 1) ≤ U ^ (1 / 4 : ℝ) := calc
    _ ≤ Y ^ (max 0 B + 1) := rpow_le_rpow_of_exponent_le hY₁.le (by gcongr; exact le_max_right ..)
    _ ≤ _ := by
      rw [one_div, le_rpow_inv_iff_of_pos (by positivity) hU.le (by norm_num), ← rpow_mul hY₀.le,
        mul_comm]
      exact hpow
  have hU₄ : 4 ≤ U := calc
    _ ≤ Y := (le_max_left ..).trans hYlarge
    _ ≤ Y ^ (4 * (max 0 B + 1)) := self_le_rpow_of_one_le hY₁.le (by linarith)
    _ ≤ U := hpow
  have hsq : 2 ≤ √U := le_sqrt_of_sq_le (by norm_num; exact hU₄)
  have hli : TauCeti.Real.logIntegral (√U) ≤ √U / log 2 :=
    (TauCeti.Real.logIntegral_le_sub_div_log_two (one_lt_two.trans_le hsq)).trans
      (div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) hlog2.le)
  have hφ : 1 ≤ (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hcoeff : (log 2)⁻¹ ≤ η * Y := by
    have h := (div_le_iff₀ (mul_pos hη hlog2)).1 ((le_max_right ..).trans hYlarge)
    refine (inv_le_iff_one_le_mul₀ hlog2).2 ?_
    linarith only [h]
  calc
    _ ≤ √U / log 2 := (div_le_div_of_nonneg_right hli (by positivity)).trans
      (div_le_self (by positivity) hφ)
    _ ≤ √U * (η * Y) := mul_le_mul_of_nonneg_left hcoeff (sqrt_nonneg U)
    _ = (η * Y ^ (-B)) * √U * Y ^ (B + 1) := by
      have hYpow : Y ^ (-B) * Y ^ (B + 1) = Y := by
        rw [← rpow_add hY₀, neg_add_cancel_left, rpow_one]
      linear_combination (-√U * η) * hYpow
    _ ≤ (η * Y ^ (-B)) * √U * U ^ (1 / 4 : ℝ) := by gcongr
    _ = (η * Y ^ (-B)) * U ^ (3 / 4 : ℝ) := by
      rw [sqrt_eq_rpow, mul_assoc, ← rpow_add hU]
      norm_num
    _ ≤ _ := by gcongr; simpa only [one_mul] using hcount m U hm hU hsize

end TauCeti
