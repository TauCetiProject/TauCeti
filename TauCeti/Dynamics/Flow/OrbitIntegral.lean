/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Phase shifts of flow orbit integrals

A phase shift changes an orbit integral by two integrals over intervals of the phase
length, so it changes the integral of a bounded potential by at most twice the phase length
times the bound.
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

end Flow
