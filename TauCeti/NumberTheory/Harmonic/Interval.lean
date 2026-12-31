/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Harmonic.Mass
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Harmonic mass on closed intervals

For real endpoints the mass of the positive integers in `[x,y]` differs from
`log y - log x` by at most one when `1 ≤ x ≤ y`. Removing multiples of `r`
subtracts a scaled copy of the mass on `[x/r,y/r]`. These estimates give uniform
bounds for the intervals used to count long parts of random partitions.

See Bary-Soroker, Koukoulopoulos and Kozma, *Irreducibility of random polynomials:
general measures*, [proofs of Lemmas 12.4 and 12.6](https://arxiv.org/abs/2007.14567v3),
pp. 60–61.
-/

public section

open Finset Real Filter

namespace TauCeti

/-- The excluded initial segment ends strictly below the lower endpoint, even
when that endpoint is integral. -/
theorem harmonicMass_Icc_eq_sub {x y : ℝ} (hxy : x ≤ y) :
    harmonicMass (fun k ↦ decide (x ≤ k)) ⌊y⌋₊ =
      (harmonic ⌊y⌋₊ : ℝ) - harmonic (⌈x⌉₊ - 1) := by
  have hs : (Icc 1 ⌊y⌋₊).filter (fun k : ℕ ↦ (k : ℝ) < x) = Icc 1 (⌈x⌉₊ - 1) := by
    have h := (Nat.ceil_le_floor_add_one x).trans
      (Nat.add_le_add_right (Nat.floor_mono hxy) 1)
    ext k
    simp only [mem_filter, mem_Icc, ← Nat.lt_ceil]
    omega
  simp only [harmonicMass_def, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast, ← hs, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [decide_eq_true_eq, ← not_lt]
  by_cases hk : (k : ℝ) < x <;> simp [hk]

/-- Absolute error for the reciprocal sum over a closed real interval. -/
theorem abs_harmonicMass_Icc_sub_le {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    |harmonicMass (fun k ↦ decide (x ≤ k)) ⌊y⌋₊ - (log y - log x)| ≤ 1 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hc : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr hx0
  have hlo : log x ≤ harmonic (⌈x⌉₊ - 1) := by
    refine le_trans ?_ (log_add_one_le_harmonic _)
    rw [Nat.sub_add_cancel hc]
    exact log_le_log hx0 (Nat.le_ceil x)
  have hhi : (harmonic (⌈x⌉₊ - 1) : ℝ) ≤ 1 + log x := by
    refine (harmonic_le_one_add_log _).trans (add_le_add_right ?_ _)
    by_cases h : ⌈x⌉₊ - 1 = 0
    · simpa [h] using log_nonneg hx
    exact log_le_log (by positivity) (Nat.lt_ceil.mp (by omega)).le
  rw [harmonicMass_Icc_eq_sub hxy, abs_le]
  constructor <;> linarith [log_le_harmonic_floor y (hx0.le.trans hxy),
    harmonic_floor_le_one_add_log y (hx.trans hxy)]

/-- Uniform error after deleting multiples, when the lower endpoint is at least
the modulus. The main term is the logarithmic length times the remaining density. -/
theorem abs_harmonicMass_Icc_not_dvd_sub_le {x y : ℝ} {r : ℕ} (hr : 0 < r)
    (hx : (r : ℝ) ≤ x) (hxy : x ≤ y) :
    |harmonicMass (fun k ↦ decide (x ≤ k ∧ ¬ r ∣ k)) ⌊y⌋₊ -
      (1 - (r : ℝ)⁻¹) * (log y - log x)| ≤ 1 + (r : ℝ)⁻¹ := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hx0 := hr0.trans_le hx
  have heq := harmonicMass_not_dvd (fun k ↦ decide (x ≤ k)) ⌊y⌋₊ r
  have hdiv (j : ℕ) : x ≤ (j : ℝ) * r ↔ x / r ≤ j := (div_le_iff₀ hr0).symm
  simp only [decide_eq_true_eq, Nat.cast_mul, hdiv, ← Nat.floor_div_natCast] at heq
  have h := abs_harmonicMass_Icc_sub_le ((one_le_div hr0).mpr hx)
    (div_le_div_of_nonneg_right hxy hr0.le)
  rw [log_div (hx0.trans_le hxy).ne' hr0.ne', log_div hx0.ne' hr0.ne',
    sub_sub_sub_cancel_right] at h
  have hfull := abs_harmonicMass_Icc_sub_le
    (le_trans (by exact_mod_cast hr : (1 : ℝ) ≤ r) hx) hxy
  rw [heq, sub_mul, one_mul, sub_sub_sub_comm, ← mul_sub]
  exact (abs_sub _ _).trans (add_le_add hfull (by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hr0)]
    exact mul_le_of_le_one_right (by positivity) h))

/-- Uniform estimates for long parts and for long parts avoiding a given divisor.
The threshold works simultaneously for the full range of exponents and moduli. -/
theorem eventually_abs_harmonicMass_long_parts_sub_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ α : ℝ, ε / 2 ≤ α → α ≤ 1 / 3 →
      |harmonicMass (fun k ↦ decide ((n : ℝ) ^ (1 - α) ≤ k)) ⌊n / log n⌋₊ -
        (α * log n - log (log n))| ≤ 1 ∧
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ (n : ℝ) ^ α →
        |harmonicMass (fun k ↦ decide ((n : ℝ) ^ (1 - 2 * α) ≤ k ∧ ¬ r ∣ k)) ⌊n / log n⌋₊ -
          (1 - (r : ℝ)⁻¹) * (2 * α * log n - log (log n))| ≤ 2 := by
  filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually
    (isLittleO_log_rpow_atTop (half_pos hε)).eventuallyLE] with n hn hlog
  intro α hα hmax
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans hn1
  have hl := log_pos hn1
  rw [Real.norm_of_nonneg hl.le, Real.norm_of_nonneg (rpow_nonneg hn0.le _)] at hlog
  have hupper : (n : ℝ) ^ (1 - α) ≤ n / log n := by
    rw [rpow_sub hn0, rpow_one]
    exact div_le_div_of_nonneg_left hn0.le hl
      (hlog.trans (rpow_le_rpow_of_exponent_le hn1.le hα))
  have hterm (a : ℝ) : log (n / log n) - log ((n : ℝ) ^ (1 - a)) =
      a * log n - log (log n) := by
    rw [log_div hn0.ne' hl.ne', log_rpow hn0]
    ring
  constructor
  · rw [← hterm]
    exact abs_harmonicMass_Icc_sub_le (one_le_rpow hn1.le (by linarith)) hupper
  intro r hr hrn
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  rw [← hterm]
  refine (abs_harmonicMass_Icc_not_dvd_sub_le hr
    (hrn.trans (rpow_le_rpow_of_exponent_le hn1.le (by linarith)))
    ((rpow_le_rpow_of_exponent_le hn1.le (by linarith)).trans hupper)).trans ?_
  linarith [inv_le_one_of_one_le₀ hr1]

end TauCeti
