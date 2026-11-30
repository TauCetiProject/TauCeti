/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Interval.Set.Group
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

## Implementation notes

For `x ∈ [a, b]` the reflection `a + b - x` lies in `[a, b]`, and
`2 φ ((a + b) / 2) ≤ φ x + φ (a + b - x) ≤ φ a + φ b` by `ConvexOn.map_midpoint_le` and
`ConvexOn.map_lineMap_add_map_lineMap_le`. Integrating over `[a, b]`, where the reflection
preserves the integral, gives both inequalities.

## References

* P. S. Bullen, *A Dictionary of Inequalities*, Chapter I, Theorem 9 (p. 29).
* C. P. Niculescu, L.-E. Persson, *Convex Functions and Their Applications*, 2nd ed., Springer
  (2018), (1.32) (p. 60).
-/

public section

open Set MeasureTheory

variable {a b x : ℝ} {φ : ℝ → ℝ}

/-- The reflection `x ↦ a + b - x` maps `[a, b]` to itself. -/
private theorem add_sub_mem_Icc (hx : x ∈ Icc a b) : a + b - x ∈ Icc a b := by
  rwa [sub_mem_Icc_iff_right, add_sub_cancel_right, add_sub_cancel_left]

/-- For `φ` convex on `[a, b]` and `x ∈ [a, b]`: `2 φ ((a + b) / 2) ≤ φ x + φ (a + b - x)`. -/
private theorem ConvexOn.two_mul_map_add_div_two_le (hφ : ConvexOn ℝ (Icc a b) φ)
    (hx : x ∈ Icc a b) : 2 * φ ((a + b) / 2) ≤ φ x + φ (a + b - x) := by
  have h := hφ.map_midpoint_le hx (add_sub_mem_Icc hx)
  rw [midpoint_eq_smul_add, midpoint_eq_smul_add, add_sub_cancel, smul_eq_mul, smul_eq_mul,
    invOf_eq_inv, inv_mul_eq_div] at h
  linarith

/-- For `φ` convex on `[a, b]` and `x ∈ [a, b]`: `φ x + φ (a + b - x) ≤ φ a + φ b`. -/
private theorem ConvexOn.map_add_map_add_sub_le (hφ : ConvexOn ℝ (Icc a b) φ)
    (hx : x ∈ Icc a b) : φ x + φ (a + b - x) ≤ φ a + φ b := by
  have hab := hx.1.trans hx.2
  obtain ⟨c, d, hc, hd, hcd, rfl⟩ := (Convex.mem_Icc hab).1 hx
  obtain rfl : c = 1 - d := by linarith
  have h := hφ.map_lineMap_add_map_lineMap_le (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    (t := d) ⟨hd, by linarith⟩
  simp only [AffineMap.lineMap_apply_module, smul_eq_mul] at h
  convert h using 3
  ring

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
