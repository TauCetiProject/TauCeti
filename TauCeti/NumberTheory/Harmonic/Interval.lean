/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Harmonic.Mass
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
import TauCeti.NumberTheory.Harmonic.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Harmonic mass on closed intervals

For real endpoints the mass of the positive integers in `[x,y]` differs from
`log y - log x` by at most one when `1 ≤ x ≤ y`. Removing multiples of `r`
subtracts a scaled copy of the mass on `[x/r,y/r]`.
-/

public section

open Finset Real

namespace TauCeti

/-- Subtracting `harmonic (⌈x⌉₊ - 1)` removes exactly the reciprocals of the positive
integers strictly below `x`, so a positive integral lower endpoint is included. -/
theorem harmonicMass_Icc_eq_sub {x y : ℝ} (hxy : x ≤ y) :
    harmonicMass (fun k ↦ decide (x ≤ k)) ⌊y⌋₊ =
      (harmonic ⌊y⌋₊ : ℝ) - harmonic (⌈x⌉₊ - 1) := by
  have h : ⌈x⌉₊ - 1 ≤ ⌊y⌋₊ := Nat.sub_le_iff_le_add.mpr
    ((Nat.ceil_le_floor_add_one x).trans (Nat.add_le_add_right (Nat.floor_mono hxy) 1))
  rw [harmonicMass_def, ← sum_filter, cast_harmonic_sub_harmonic_eq_sum_Ioc h]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext k
  simp only [mem_filter, mem_Icc, mem_Ioc, decide_eq_true_eq, ← Nat.ceil_le]
  omega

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

end TauCeti
