/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Optimization.LipschitzSmooth
import TauCeti.Analysis.SpecialFunctions.Log.LogarithmicMean

/-!
# Logarithmic slopes of nonnegative smooth functions

A shift proportional to the step size keeps the logarithm finite at zeros. The logarithmic
mean bound and a Taylor estimate at the displaced point give a bound uniform in the step size.
-/

public section

open Real
open scoped NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {f : E → ℝ} {K : ℝ≥0}

/-- A uniform bound on the directional difference quotient of the regularized logarithm
of a nonnegative function with Lipschitz gradient, starting at a positive value. -/
theorem LipschitzSmoothWith.abs_log_slope_le
    (hf : LipschitzSmoothWith ℝ K f) (hn : ∀ x, 0 ≤ f x)
    {x : E} (hx : 0 < f x) (v : E) {δ t : ℝ} (hd : 0 < δ) (ht : 0 < t) :
    |(log (f (x + t • v) + δ * t) - log (f x + δ * t)) / t| ≤
      √(2 * K) * ((√(f x))⁻¹ * ‖v‖) + K / 2 / δ * ‖v‖ ^ 2 := by
  let y := x + t • v
  let a := f x + δ * t
  let b := f y + δ * t
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := add_pos_of_nonneg_of_pos (hn y) (by positivity)
  have hlog : |log b - log a| ≤ |f y - f x| / (√a * √b) := by
    have hdiff : b - a = f y - f x := by simp [a, b]
    simpa only [sqrt_mul ha.le, hdiff] using
      abs_log_sub_log_le_abs_sub_div_sqrt_mul ha hb
  have hs : δ * t ≤ √a * √b := by
    rw [← sqrt_mul ha.le, le_sqrt (by positivity) (by positivity), sq]
    exact mul_le_mul (le_add_of_nonneg_left hx.le) (le_add_of_nonneg_left (hn y))
      (by positivity) ha.le
  -- Expand at the displaced point so the factor √b cancels in the linear term.
  have hsub := hf.abs_sub_le_sqrt_mul (m := -(δ * t))
    (fun z ↦ (neg_nonpos.mpr (mul_pos hd ht).le).trans (hn z)) x y
  have hy : ‖y - x‖ = t * ‖v‖ := by simp [y, norm_smul, abs_of_pos ht]
  rw [sub_neg_eq_add, hy] at hsub
  rw [abs_div, abs_of_pos ht]
  refine (div_le_div_of_nonneg_right (hlog.trans
    (div_le_div_of_nonneg_right hsub (by positivity))) ht.le).trans ?_
  rw [add_div, add_div]
  apply add_le_add
  · calc
      _ = √(2 * K) * ((√a)⁻¹ * ‖v‖) := by
        dsimp only [b] at hb ⊢
        field_simp
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · calc
      _ ≤ K / 2 * (t * ‖v‖) ^ 2 / (δ * t) / t := by gcongr
      _ = _ := by field_simp

end TauCeti
