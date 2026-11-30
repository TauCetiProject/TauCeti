/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform bounds for flow orbit integrals

A phase shift changes an orbit integral by two integrals over intervals of the phase
length. Exponential tracking gives a uniform bound on the integral of the potential
difference, with a separate estimate for tracking measured from the terminal time.
-/

public section

open MeasureTheory Set

namespace Flow

variable {X : Type*} [TopologicalSpace X] (g : Flow ℝ X) {F : X → ℝ}

/-- Shifting an orbit integral by a phase changes it by at most twice the phase length
times a uniform bound on the potential. -/
theorem abs_sub_intervalIntegral_phase_le (hF : Continuous F) {M : ℝ}
    (hM : ∀ x, |F x| ≤ M) (x : X) (T v : ℝ) :
    |(∫ t in 0..T, F (g t (g v x))) - (∫ t in 0..T, F (g t x))| ≤ 2 * M * |v| := by
  let f (t : ℝ) := F (g t x)
  have hf : Continuous f := hF.comp (g.continuous continuous_id continuous_const)
  have hshift : (∫ t in 0..T, F (g t (g v x))) = ∫ t in v..T + v, f t := by
    simpa only [f, g.map_add, zero_add] using
      (intervalIntegral.integral_comp_add_right (a := 0) (b := T) f v)
  rw [hshift, intervalIntegral.integral_interval_sub_interval_comm
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have hbound (a b : ℝ) : |∫ t in a..b, f t| ≤ M * |b - a| := by
    rw [← Real.norm_eq_abs]
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
      rw [Real.norm_eq_abs]
      exact hM _
  calc
    _ ≤ |∫ t in v..0, f t| + |∫ t in T + v..T, f t| := abs_sub _ _
    _ ≤ M * |0 - v| + M * |T - (T + v)| := add_le_add (hbound _ _) (hbound _ _)
    _ = _ := by
      rw [zero_sub, abs_neg, show T - (T + v) = -v by ring, abs_neg]
      ring

private theorem intervalIntegral_exp_neg_mul_le {r T : ℝ} (hr : 0 < r) :
    (∫ t in 0..T, Real.exp (-(r * t))) ≤ 1 / r := by
  have hprim (t : ℝ) : HasDerivAt (fun s : ℝ ↦ -Real.exp (-(r * s)) / r)
      (Real.exp (-(r * t))) t := by
    have h := ((((hasDerivAt_id t).const_mul r).neg.exp).neg.div_const r)
    convert h using 1
    · ext s
      simp only [id_eq, Pi.neg_apply]
    · simp only [id_eq, Pi.neg_apply, mul_one]
      field_simp
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-(r * t))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
    (hcont.intervalIntegrable _ _)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  have h : -Real.exp (-(r * T)) / r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.exp_pos _).le) hr.le
  rw [neg_div r (1 : ℝ), sub_neg_eq_add]
  exact add_le_of_nonpos_left h

/-- Exponentially decaying difference of two continuous functions gives a uniform
bound independent of the integration time. -/
theorem abs_sub_intervalIntegral_le_of_exp_bound {f h : ℝ → ℝ} (hf : Continuous f)
    (hh : Continuous h) {M r T : ℝ} (hM : 0 ≤ M) (hr : 0 < r) (hT : 0 ≤ T)
    (hbound : ∀ t ∈ Icc 0 T, |f t - h t| ≤ M * Real.exp (-(r * t))) :
    |(∫ t in 0..T, f t) - (∫ t in 0..T, h t)| ≤ M / r := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hh.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  have hle := intervalIntegral.integral_mono_on (μ := volume) hT
      ((hf.sub hh).norm.intervalIntegrable _ _)
      ((show Continuous (fun t : ℝ ↦ M * Real.exp (-(r * t))) by fun_prop).intervalIntegrable _ _)
      (fun t ht ↦ by simpa only [Real.norm_eq_abs, Pi.sub_apply] using hbound t ht)
  calc
    _ ≤ ∫ t in 0..T, ‖f t - h t‖ := intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ t in 0..T, M * Real.exp (-(r * t)) := hle
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using
        (intervalIntegral_exp_neg_mul_le (T := T) hr)) hM

/-- The same uniform integral estimate holds for exponential decay measured backwards
from the end of the segment. -/
theorem abs_sub_intervalIntegral_le_of_exp_terminal_bound {f h : ℝ → ℝ}
    (hf : Continuous f) (hh : Continuous h) {M r T : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hT : 0 ≤ T)
    (hbound : ∀ t ∈ Icc 0 T, |f t - h t| ≤ M * Real.exp (-(r * (T - t)))) :
    |(∫ t in 0..T, f t) - (∫ t in 0..T, h t)| ≤ M / r := by
  have hrev : Continuous (fun t : ℝ ↦ T - t) := continuous_const.sub continuous_id
  have hb := abs_sub_intervalIntegral_le_of_exp_bound (hf.comp hrev) (hh.comp hrev)
    hM hr hT (fun t ht ↦ ?_)
  · simpa only [Function.comp_def, intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
      using hb
  · have hmem : T - t ∈ Icc 0 T := ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    simpa only [Function.comp_def, sub_sub_cancel] using hbound (T - t) hmem

end Flow
