/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.Analysis.Convex.Integral

/-!
# The Hermite–Hadamard inequality

For `a < b` and a function `φ` convex on `[a, b]`, the mean value of `φ` over `[a, b]` lies
between its value at the midpoint and the mean of its values at the endpoints:

`φ ((a + b) / 2) ≤ (b - a)⁻¹ ∫_a^b φ ≤ (φ a + φ b) / 2`.

A convex function on `[a, b]` need not be continuous at the endpoints, but it is integrable on
`[a, b]` (`ConvexOn.integrableOn_Icc`), so integrability is not a hypothesis.

## Main results

* `TauCeti.hermite_hadamard`: the Hermite–Hadamard inequality.
* `ConvexOn.sub_mul_le_intervalIntegral_midpoint`: the lower bound without normalization.

## Implementation notes

For `x ∈ [a, b]` the reflection `a + b - x` lies in `[a, b]`, and
`2 φ ((a + b) / 2) ≤ φ x + φ (a + b - x) ≤ φ a + φ b` by `ConvexOn.two_mul_map_add_div_two_le` and
`ConvexOn.map_add_map_add_sub_le`. Integrating over `[a, b]`, where the reflection
preserves the integral, gives both inequalities.

## References

* P. S. Bullen, *A Dictionary of Inequalities*, Chapter I, Theorem 9 (p. 29).
* C. P. Niculescu, L.-E. Persson, *Convex Functions and Their Applications*, 2nd ed., Springer
  (2018), (1.32) (p. 60).
-/

public section

open Set MeasureTheory

variable {a b : ℝ} {φ : ℝ → ℝ}

namespace TauCeti

/-- **The Hermite–Hadamard inequality**: for `a < b` and `φ` convex on `[a, b]`, the mean value
of `φ` over `[a, b]` lies between `φ ((a + b) / 2)` and `(φ a + φ b) / 2`. -/
theorem hermite_hadamard (hab : a < b) (hφ : ConvexOn ℝ (Icc a b) φ) :
    φ ((a + b) / 2) ≤ (b - a)⁻¹ * ∫ x in a..b, φ x ∧
      (b - a)⁻¹ * ∫ x in a..b, φ x ≤ (φ a + φ b) / 2 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hi : IntervalIntegrable φ volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).2 hφ.integrableOn_Icc
  have hi' : IntervalIntegrable (fun x ↦ φ (a + b - x)) volume a b := by
    simpa using (hi.comp_sub_left (a + b)).symm
  -- Reflecting `x ↦ a + b - x` preserves the integral, so the integral of
  -- `φ x + φ (a + b - x)` is twice that of `φ`.
  have h₂ : ∫ x in a..b, (φ x + φ (a + b - x)) = 2 * ∫ x in a..b, φ x := by
    rw [intervalIntegral.integral_add hi hi', intervalIntegral.integral_comp_sub_left,
      add_sub_cancel_right, add_sub_cancel_left]
    ring
  have hlow := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const (hi.add hi')
    fun x hx ↦ hφ.two_mul_map_add_div_two_le hx
  have hup := intervalIntegral.integral_mono_on hab.le (hi.add hi') intervalIntegrable_const
    fun x hx ↦ hφ.map_add_map_add_sub_le hx
  rw [h₂, intervalIntegral.integral_const, smul_eq_mul] at hlow hup
  constructor
  · rw [le_inv_mul_iff₀ hba]
    nlinarith
  · rw [inv_mul_le_iff₀ hba]
    nlinarith

end TauCeti

/-- The integral of a convex function on an ordered interval is at least the width times
its value at the midpoint. This is the lower Hermite–Hadamard bound without normalization. -/
theorem ConvexOn.sub_mul_le_intervalIntegral_midpoint (hφ : ConvexOn ℝ (Icc a b) φ)
    (hab : a ≤ b) : (b - a) * φ ((a + b) / 2) ≤ ∫ x in a..b, φ x := by
  rcases hab.lt_or_eq with hlt | rfl
  · exact (le_inv_mul_iff₀ (sub_pos.mpr hlt)).mp (TauCeti.hermite_hadamard hlt hφ).1
  · simp
