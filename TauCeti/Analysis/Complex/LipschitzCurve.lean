/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Metric estimates for accretive and Lipschitz complex curves

This file provides elementary metric estimates for curves `z : ℝ → ℂ`:

* `TauCeti.mul_dist_le_norm_sub_of_accretive`: an accretive curve `z` satisfies the lower
  bilipschitz bound `δ * dist x y ≤ ‖z x - z y‖`.
* `LipschitzWith.add_I_mul`: the graph `t ↦ t + I * h t` of an `L`-Lipschitz function
  `h : ℝ → ℝ` is Lipschitz with constant `√(1 + L²)`.
-/

public section

open scoped NNReal

namespace TauCeti

/-- Accretivity `δ * (y - x) ≤ (z y - z x).re` for `x ≤ y` implies `δ * dist x y ≤ ‖z x - z y‖`. -/
theorem mul_dist_le_norm_sub_of_accretive {z : ℝ → ℂ} {δ : ℝ}
    (hz : ∀ ⦃x y : ℝ⦄, x ≤ y → δ * (y - x) ≤ (z y - z x).re) (x y : ℝ) :
    δ * dist x y ≤ ‖z x - z y‖ := by
  rw [Real.dist_eq]
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy), norm_sub_rev]
    exact (hz hxy).trans (Complex.re_le_norm _)
  · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
    exact (hz hyx).trans (Complex.re_le_norm _)

/-- For an `L`-Lipschitz `h : ℝ → ℝ`, the Lipschitz graph `t ↦ t + I * h t` is Lipschitz
with constant `√(1 + L²)`. -/
theorem _root_.LipschitzWith.add_I_mul {h : ℝ → ℝ} {L : ℝ≥0} (hh : LipschitzWith L h) :
    LipschitzWith (NNReal.sqrt (1 + L ^ 2))
      (fun t : ℝ ↦ (t : ℂ) + Complex.I * (h t : ℂ)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Complex.dist_eq_re_im]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_mul_re, Complex.I_mul_im, neg_zero, add_zero, zero_add]
  have hsq : (h x - h y) ^ 2 ≤ (L : ℝ) ^ 2 * (x - y) ^ 2 := by
    simpa only [sq_abs, mul_pow, Real.dist_eq] using
      pow_le_pow_left₀ dist_nonneg (hh.dist_le_mul x y) 2
  calc √((x - y) ^ 2 + (h x - h y) ^ 2)
      ≤ √((1 + (L : ℝ) ^ 2) * (x - y) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = √(1 + (L : ℝ) ^ 2) * |x - y| := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]
    _ = (NNReal.sqrt (1 + L ^ 2) : ℝ) * dist x y := by
        simp [Real.dist_eq]

end TauCeti
