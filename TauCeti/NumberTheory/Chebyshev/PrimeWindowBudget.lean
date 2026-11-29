/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.LogIntegral.Basic
public import Mathlib.Data.Nat.Totient
import TauCeti.Analysis.SpecialFunctions.Integrals.InvLog

/-!
# Error budgets for square-root prime windows

Under the scale separation `log U ≥ C log Y (log m + log Y)`, the relative error terms
in Gallagher's prime number theorem in progressions are small at both `U` and `√U`, even
for refined moduli as large as `m * Y^A`. The lower endpoint contributes a negligible main
term even against a lower bound for the window count which has lost a factor of `m`.

The relative error terms are those from P. X. Gallagher, *A large sieve density estimate near
σ = 1*, Invent. Math. 11 (1970), 329–339. The square-root window application to Jacobi
symbols follows the method of Levent Alpöge's formalization of the Riemann hypothesis
(<https://github.com/leanprover-community/riemann-hypothesis>).
-/

public section

open Filter Real

namespace TauCeti

-- The two uses of the window scale: the base modulus is at most a small power of U,
-- and U is larger than any fixed power of Y.
private theorem eventually_log_bounds_of_log_window {δ : ℝ} (hδ : 0 < δ) (D : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (U : ℝ),
      log Y * (log m + log Y) ≤ log U →
      log m ≤ δ * log U ∧ max 1 D * log Y ≤ log U := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop (max δ⁻¹ (max 1 D))] with Y hY m U hU
  have hm₀ : 0 ≤ log (m : ℝ) := log_natCast_nonneg _
  have hDY : max 1 D ≤ log Y := (le_max_right ..).trans hY
  have hY₀ : 0 ≤ log Y := zero_le_one.trans ((le_max_left ..).trans hDY)
  have hδY : δ⁻¹ ≤ log Y := (le_max_left ..).trans hY
  constructor
  · have hsmall : δ⁻¹ * log m ≤ log U := calc
      _ ≤ log Y * log m := by gcongr
      _ ≤ log Y * (log m + log Y) := by gcongr; linarith
      _ ≤ log U := hU
    simpa only [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul] using
      mul_le_mul_of_nonneg_left hsmall hδ.le
  · calc
      _ ≤ log Y * log Y := by gcongr
      _ ≤ log Y * (log m + log Y) := by gcongr; linarith
      _ ≤ log U := hU

/-- Both terms of the relative prime-counting error are bounded by any prescribed multiple
of `Y^(-B)` in a square-root window. The threshold and scale constant are uniform over the
base modulus `m`, the refined modulus `M ≤ m * Y^A`, and evaluation points `V ≥ √U`. -/
theorem eventually_exp_neg_log_div_add_exp_neg_sqrt_log_le {c η : ℝ}
    (hc : 0 < c) (hη : 0 < η) (A B : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (M U V : ℝ),
      1 < M → M ≤ m * Y ^ A → 0 < U → √U ≤ V →
      C * log Y * (log m + log Y) ≤ log U →
      exp (-(c * log V / log M)) + exp (-(c * √(log V))) ≤ η * Y ^ (-B) := by
  let D := max 1 (B + 1) / c
  have hD : 0 < D := div_pos (zero_lt_one.trans_le (le_max_left ..)) hc
  let C := max 1 (max (2 * D * max 1 A) (2 * D ^ 2))
  refine ⟨C, le_max_left .., ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (2 / η : ℝ))] with Y hY m M U V hM hMY hU hV hsize
  have hY₁ : 1 < Y := one_lt_two.trans_le ((le_max_left ..).trans hY)
  have hY₀ : 0 < log Y := log_pos hY₁
  have hm₁ : 0 < (m : ℝ) := pos_of_mul_pos_left (zero_lt_one.trans (hM.trans_le hMY))
    (rpow_nonneg (zero_lt_one.trans hY₁).le A)
  have hscale : log U / 2 ≤ log V := by
    rw [← log_sqrt hU.le]
    exact log_le_log (sqrt_pos.mpr hU) hV
  have hL : log M ≤ max 1 A * (log m + log Y) := calc
    _ ≤ log ((m : ℝ) * Y ^ A) := log_le_log (zero_lt_one.trans hM) hMY
    _ = log m + A * log Y := by rw [log_mul hm₁.ne' (by positivity), log_rpow (by positivity)]
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (le_mul_of_one_le_left (log_natCast_nonneg m) (le_max_left ..))
        (mul_le_mul_of_nonneg_right (le_max_right ..) hY₀.le)
  have hC {d : ℝ} (hd : d ≤ C) : d * log Y * (log m + log Y) ≤ 2 * log V := by
    calc
      _ ≤ C * log Y * (log m + log Y) := by gcongr
      _ ≤ _ := by linarith
  have h₁ : D * log Y ≤ log V / log M := by
    rw [le_div_iff₀ (log_pos hM)]
    have h := hC ((le_max_left (2 * D * max 1 A) _).trans (le_max_right 1 _))
    exact (mul_le_mul_of_nonneg_left hL (mul_nonneg hD.le hY₀.le)).trans (by linarith)
  have h₂ : D * log Y ≤ √(log V) := by
    apply le_sqrt_of_sq_le
    have h := hC ((le_max_right _ (2 * D ^ 2)).trans (le_max_right 1 _))
    have hh := mul_nonneg (mul_nonneg (sq_nonneg D) hY₀.le) (log_natCast_nonneg m)
    nlinarith only [h, hh]
  have hdecay {z : ℝ} (hz : D * log Y ≤ z) : exp (-(c * z)) ≤ Y ^ (-B - 1) := by
    rw [rpow_def_of_pos (zero_lt_one.trans hY₁), exp_le_exp]
    have hD' : B + 1 ≤ c * D := by rw [mul_div_cancel₀ _ hc.ne']; exact le_max_right ..
    nlinarith only [mul_le_mul_of_nonneg_left hz hc.le,
      mul_le_mul_of_nonneg_right hD' hY₀.le]
  rw [mul_div_assoc]
  calc
    _ ≤ 2 * Y ^ (-B - 1) := by linarith [hdecay h₁, hdecay h₂]
    _ = (2 / Y) * Y ^ (-B) := by
      rw [rpow_sub (by positivity), rpow_one]; ring
    _ ≤ η * Y ^ (-B) := by
      gcongr
      rw [div_le_iff₀ (zero_lt_one.trans hY₁), mul_comm, ← div_le_iff₀ hη]
      exact (le_max_right ..).trans hY

/-- A depleted lower bound of size `c * U / (m * φ(m) * log U)` for a prime window
still implies a lower bound of `U^γ` for any fixed `γ < 1`, uniformly in the base level `m`. -/
theorem eventually_rpow_le_mul_div_totient_of_log_window {c γ : ℝ} (hc : 0 < c) (hγ : γ < 1) :
    ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (U : ℝ), 0 < m → 0 < U →
      log Y * (log m + log Y) ≤ log U →
      U ^ γ ≤ c * (U / ((m : ℝ) * m.totient * log U)) := by
  let δ := (1 - γ) / 3
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlog := (isLittleO_log_rpow_atTop hδ).def hc
  obtain ⟨T, hT⟩ := eventually_atTop.1 hlog
  filter_upwards [eventually_log_bounds_of_log_window hδ 1, eventually_ge_atTop (max 2 T)] with
    Y hY hYlarge m U hm hU hsize
  obtain ⟨hmU, hYU⟩ := hY m U hsize
  have hY₁ : 1 < Y := one_lt_two.trans_le ((le_max_left ..).trans hYlarge)
  have hYU' : Y ≤ U := (log_le_log_iff (zero_lt_one.trans hY₁) hU).1 (by simpa using hYU)
  have hlogU : 0 < log U := log_pos (hY₁.trans_le hYU')
  have hm₁ : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hφ : 0 < (m.totient : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hm)
  have hm' : (m : ℝ) ≤ U ^ δ := by
    rw [← exp_log hm₁, rpow_def_of_pos hU, exp_le_exp]
    simpa only [mul_comm] using hmU
  have hφ' : (m.totient : ℝ) ≤ U ^ δ := (Nat.cast_le.mpr m.totient_le).trans hm'
  have hlog' : log U ≤ c * U ^ δ := by
    simpa only [Real.norm_eq_abs, abs_of_pos hlogU, abs_of_pos (rpow_pos_of_pos hU δ)] using
      hT U (((le_max_right ..).trans hYlarge).trans hYU')
  rw [← mul_div_assoc, le_div_iff₀ (mul_pos (mul_pos hm₁ hφ) hlogU)]
  calc
    _ ≤ U ^ γ * (U ^ δ * U ^ δ * (c * U ^ δ)) := by gcongr
    _ = c * U ^ (γ + δ + δ + δ) := by rw [rpow_add hU, rpow_add hU, rpow_add hU]; ring
    _ = c * U := by rw [show γ + δ + δ + δ = 1 by dsimp [δ]; ring, rpow_one]

/-- The lower-end logarithmic integral divided by the totient is negligible even compared to
the depleted size `U / (m * φ(m) * log U)`, uniformly in the base modulus. -/
theorem eventually_logIntegral_sqrt_div_totient_le {η : ℝ} (hη : 0 < η) (B : ℝ) :
    ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (U : ℝ), 0 < U →
      log Y * (log m + log Y) ≤ log U →
      TauCeti.Real.logIntegral (√U) / m.totient ≤
        (η * Y ^ (-B)) * (U / ((m : ℝ) * m.totient * log U)) := by
  filter_upwards [eventually_log_bounds_of_log_window (by norm_num : (0 : ℝ) < 1)
      (4 * (max 0 B + 1)), eventually_rpow_le_mul_div_totient_of_log_window
        (c := 1) (γ := 3 / 4) one_pos (by norm_num),
    eventually_ge_atTop (max 4 (1 / (η * log 2) : ℝ))] with Y hY hcount hYlarge m U hU hsize
  rcases eq_zero_or_pos m with rfl | hm
  · simp
  have hY₁ : 1 < Y := by linarith [(le_max_left _ _).trans hYlarge]
  have hY₀ := zero_lt_one.trans hY₁
  have hlog2 := log_pos (one_lt_two : (1 : ℝ) < 2)
  have hpow : Y ^ (4 * (max 0 B + 1)) ≤ U := by
    rw [rpow_def_of_pos hY₀, ← le_log_iff_exp_le hU, mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_max_right ..) (log_pos hY₁).le).trans
      (hY m U hsize).2
  have hquarter : Y ^ (B + 1) ≤ U ^ (1 / 4 : ℝ) := calc
    _ ≤ Y ^ (max 0 B + 1) := rpow_le_rpow_of_exponent_le hY₁.le (by gcongr; exact le_max_right ..)
    _ = (Y ^ (4 * (max 0 B + 1))) ^ (1 / 4 : ℝ) := by
      rw [← rpow_mul hY₀.le]; ring_nf
    _ ≤ _ := rpow_le_rpow (by positivity) hpow (by norm_num)
  have hU₄ : 4 ≤ U := calc
    _ ≤ Y := (le_max_left ..).trans hYlarge
    _ ≤ Y ^ (4 * (max 0 B + 1)) := by
      nth_rw 1 [← rpow_one Y]
      exact rpow_le_rpow_of_exponent_le hY₁.le (by linarith [le_max_left (0 : ℝ) B])
    _ ≤ U := hpow
  have hsq : 2 ≤ √U := le_sqrt_of_sq_le (by norm_num; exact hU₄)
  have hli : TauCeti.Real.logIntegral (√U) ≤ √U / log 2 := by
    rw [TauCeti.Real.logIntegral_def]
    have h := TauCeti.Real.integral_inv_log_rpow_le (k := 1) zero_le_one one_lt_two hsq
    simp only [rpow_one] at h
    exact h.trans (div_le_div_of_nonneg_right (sub_le_self _ (by norm_num)) hlog2.le)
  have hφ : 1 ≤ (m.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hcoeff : (log 2)⁻¹ ≤ η * Y := by
    have h := (div_le_iff₀ (mul_pos hη hlog2)).1 ((le_max_right ..).trans hYlarge)
    rw [inv_eq_one_div, div_le_iff₀ hlog2]
    nlinarith only [h]
  calc
    _ ≤ √U / log 2 := (div_le_div_of_nonneg_right hli (by positivity)).trans
      (div_le_self (by positivity) hφ)
    _ ≤ √U * (η * Y) := mul_le_mul_of_nonneg_left hcoeff (sqrt_nonneg U)
    _ = (η * Y ^ (-B)) * √U * Y ^ (B + 1) := by
      have hYpow : Y ^ (-B) * Y ^ (B + 1) = Y := by
        rw [← rpow_add hY₀, show -B + (B + 1) = 1 by ring, rpow_one]
      linear_combination (-√U * η) * hYpow
    _ ≤ (η * Y ^ (-B)) * √U * U ^ (1 / 4 : ℝ) := by gcongr
    _ = (η * Y ^ (-B)) * U ^ (3 / 4 : ℝ) := by
      rw [sqrt_eq_rpow, mul_assoc, ← rpow_add hU]; norm_num
    _ ≤ _ := by gcongr; simpa only [one_mul] using hcount m U hm hU hsize

end TauCeti
