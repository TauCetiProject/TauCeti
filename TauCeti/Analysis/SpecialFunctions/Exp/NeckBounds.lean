/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.SpecialFunctions.Exp.Shift

/-!
# One constant and one rate for decay at both infinities, on a neck and on a family of ends

This file merges two families of exponential bounds on real functions of `(s, t)`, for
`t ∈ [0, 1]`, into one constant and one rate. The first family is fixed: bounds
`C₀ e^{-κ₀ s}` as `s → ∞` and `C₀ e^{κ₀ s}` as `s → -∞`. The second is indexed by a filter on
`k` and a parameter `R_k`: the neck, far and end bounds merged by
`TauCeti.exists_pos_eventually_le_mul_exp_of_neck_of_ends`, with a constant `C`, a rate `κ` and a
height `ρ ≥ 0`.

## Main results

* `TauCeti.exists_pos_eventually_le_mul_exp_of_levels_of_neck_of_ends`: both families of bounds
  hold with the constant `max (max C 0) (max C₀ 0)`, the slower rate `min κ κ₀` and the height `ρ`.

The name follows the typical use: the fixed bounds are the exponential convergence of the two levels
of a limit broken at one end, and the indexed ones are those of the maps converging to it.
-/

public section

open Filter Real

namespace TauCeti

/-- **One constant and one rate for decay at both infinities, on a neck and on the ends.** Let
`a`, `b_r` for `r ∈ E` and `d` satisfy `a(s, t), b_r(s, t), d(s, t) ≤ C₀ e^{-κ₀ s}` as `s → ∞`, and
`c` satisfy `c(s, t) ≤ C₀ e^{κ₀ s}` as `s → -∞`, for `t ∈ [0, 1]` and a rate `κ₀ > 0`. Let `f`, `g`
and `h_r` satisfy the neck and end bounds of `exists_pos_eventually_le_mul_exp_of_neck_of_ends` with
a constant `C`, a rate `κ > 0` and a height `ρ ≥ 0`. Then all of these bounds hold with the
constant `max (max C 0) (max C₀ 0)`, the slower rate `min κ κ₀` and the height `ρ`. -/
theorem exists_pos_eventually_le_mul_exp_of_levels_of_neck_of_ends {ι α : Type*} {l : Filter ι}
    {E : Set α} {R : ι → ℝ} {a c d : ℝ → ℝ → ℝ} {b : α → ℝ → ℝ → ℝ} {f g : ι → ℝ → ℝ → ℝ}
    {h : α → ι → ℝ → ℝ → ℝ} {C₀ κ₀ : ℝ} (hκ₀ : 0 < κ₀)
    (ha : ∀ᶠ s in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, a s t ≤ C₀ * exp (-(κ₀ * s)))
    (hb : ∀ r ∈ E, ∀ᶠ s in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, b r s t ≤ C₀ * exp (-(κ₀ * s)))
    (hc : ∀ᶠ s in atBot, ∀ t ∈ Set.Icc (0 : ℝ) 1, c s t ≤ C₀ * exp (κ₀ * s))
    (hd : ∀ᶠ s in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, d s t ≤ C₀ * exp (-(κ₀ * s)))
    (hA : ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f k s t ≤ C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g k s t ≤ C * exp (-(κ * (s - 2 * R k)))) ∧
      (∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        h r k s t ≤ C * exp (-(κ * s)))) :
    ∃ C, ∃ κ > 0, ∃ ρ ≥ 0,
      (∀ᶠ s in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, a s t ≤ C * exp (-(κ * s))) ∧
      (∀ r ∈ E, ∀ᶠ s in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, b r s t ≤ C * exp (-(κ * s))) ∧
      (∀ᶠ s in atBot, ∀ t ∈ Set.Icc (0 : ℝ) 1, c s t ≤ C * exp (κ * s)) ∧
      (∀ᶠ s in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1, d s t ≤ C * exp (-(κ * s))) ∧
      (∀ᶠ k in l, ∀ s, |s - R k| ≤ R k - ρ → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        f k s t ≤ C * exp (-(κ * (R k - |s - R k|)))) ∧
      (∀ᶠ k in l, ∀ s, 2 * R k + ρ ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        g k s t ≤ C * exp (-(κ * (s - 2 * R k)))) ∧
      (∀ r ∈ E, ∀ᶠ k in l, ∀ s, ρ ≤ s → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        h r k s t ≤ C * exp (-(κ * s))) := by
  obtain ⟨C, κ, hκ, ρ, hρ, hf, hg, hh⟩ := hA
  set C' := max (max C 0) (max C₀ 0)
  have hC : C ≤ C' := (le_max_left _ _).trans (le_max_left _ _)
  have hC₀ : C₀ ≤ C' := (le_max_left _ _).trans (le_max_right _ _)
  have hC' : 0 ≤ C' := (le_max_right _ _).trans (le_max_left _ _)
  refine ⟨C', min κ κ₀, lt_min hκ hκ₀, ρ, hρ, ?_, fun r hr ↦ ?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_⟩
  -- The fixed bounds, with the constant `C₀` and the rate `κ₀`, for `s ≥ 0` and `s ≤ 0`.
  · filter_upwards [ha, eventually_ge_atTop 0] with s hs hs0 t ht
    exact (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0)
  · filter_upwards [hb r hr, eventually_ge_atTop 0] with s hs hs0 t ht
    exact (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0)
  · filter_upwards [hc, eventually_le_atBot 0] with s hs hs0 t ht
    exact (hs t ht).trans (mul_exp_mul_le_mul_exp_mul hC₀ hC' (min_le_right _ _) hs0)
  · filter_upwards [hd, eventually_ge_atTop 0] with s hs hs0 t ht
    exact (hs t ht).trans (mul_exp_neg_mul_le_mul_exp_neg_mul hC₀ hC' (min_le_right _ _) hs0)
  -- The neck and the ends, with the constant `C` and the rate `κ`, at distances at least `ρ ≥ 0`.
  · filter_upwards [hf] with k hk s hs t ht
    exact (hk s hs t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith))
  · filter_upwards [hg] with k hk s hs t ht
    exact (hk s hs t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith))
  · filter_upwards [hh r hr] with k hk s hs t ht
    exact (hk s hs t ht).trans
      (mul_exp_neg_mul_le_mul_exp_neg_mul hC hC' (min_le_left _ _) (by linarith))

end TauCeti
