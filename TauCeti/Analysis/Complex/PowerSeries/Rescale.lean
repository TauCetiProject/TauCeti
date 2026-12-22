/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.TaylorSeries

/-!
# Rescaling holomorphic discs

Nonnegative real dilation maps the unit disc into a larger disc, and preserves holomorphicity
and continuity on the closure when its image radius is strictly smaller.
-/

public section

open Complex Metric

/-- Nonnegative real dilation maps the unit disc into any strictly larger concentric disc. -/
theorem Complex.mapsTo_ofReal_mul_ball {ρ r : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) :
    Set.MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball 0 1) (ball 0 ρ) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz ⊢
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  calc
    r * ‖z‖ ≤ r * 1 := mul_le_mul_of_nonneg_left hz.le hr
    _ = r := mul_one r
    _ < ρ := hrρ

/-- Rescaling a holomorphic disc by a smaller nonnegative real radius gives a unit-disc map. -/
theorem DiffContOnCl.comp_ofReal_mul_ball
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : ℂ → E} {ρ r : ℝ} (hH : DiffContOnCl ℂ H (ball (0 : ℂ) ρ))
    (hr : 0 ≤ r) (hrρ : r < ρ) :
    DiffContOnCl ℂ (fun z : ℂ ↦ H ((r : ℂ) * z)) (ball 0 1) := by
  exact hH.comp (((differentiable_const (c := (r : ℂ))).mul
    differentiable_id).diffContOnCl) (Complex.mapsTo_ofReal_mul_ball hr hrρ)
