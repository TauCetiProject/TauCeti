/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import TauCeti.Analysis.Convex.Perspective

/-!
# Monotonicity of a logarithmic perspective

The logarithmic penalty `u log (1 + H/u)` increases with the scale `u` for a fixed
nonnegative `H`. The statement includes `u = 0`, where the penalty is zero.

Evaluating the penalty at `H = z * b` and comparing the scale `u ≤ U` with `U + b`, where
`z * b / (U + b) ≤ z`, gives `u log (1 + z b / u) ≤ (U + b) log (1 + z)`. This is the
form in which the penalty is bounded at a specified range `z`.

## Main results

* `Real.monotoneOn_mul_log_one_add_div`: `u ↦ u log (1 + H / u)` is monotone on `[0, ∞)`.
* `Real.mul_log_one_add_mul_div_le`: `u log (1 + z b / u) ≤ (U + b) log (1 + z)` for
  `0 ≤ u ≤ U` and nonnegative `z`, `b`.
-/

public section

namespace Real

/-- The perspective of `log (1 + ·)` increases in its scale on the nonnegative half-line. -/
theorem monotoneOn_mul_log_one_add_div {H : ℝ} (hH : 0 ≤ H) :
    MonotoneOn (fun u : ℝ ↦ u * log (1 + H / u)) (Set.Ici 0) := by
  intro u hu v hv huv
  rcases hu.eq_or_lt with hu | hu
  · subst u
    exact (zero_mul _).trans_le
      (mul_nonneg hv (log_nonneg (le_add_of_nonneg_right (div_nonneg hH hv))))
  have hconv : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ ↦ -log (1 + x)) := by
    have heq : (fun x : ℝ ↦ -log (1 + x)) = (-log) ∘ (fun x ↦ x + 1) := by
      ext x
      simp only [Function.comp_apply, Pi.neg_apply, add_comm]
    rw [heq]
    exact ((strictConcaveOn_log_Ioi.concaveOn.translate_left 1).subset
      (fun x hx ↦ add_pos_of_pos_of_nonneg zero_lt_one hx) (convex_Ici (0 : ℝ))).neg
  have h := hconv.antitoneOn_mul_map_div (by simp) hH hu (hu.trans_le huv) huv
  simpa only [mul_neg, neg_le_neg_iff] using h

/-- For `0 ≤ u ≤ U` and nonnegative `z` and `b`, the logarithmic penalty at scale `u` and range
`z * b` is at most `(U + b) * log (1 + z)`. -/
theorem mul_log_one_add_mul_div_le {u U z b : ℝ} (hu : 0 ≤ u) (huU : u ≤ U) (hz : 0 ≤ z)
    (hb : 0 ≤ b) : u * log (1 + z * b / u) ≤ (U + b) * log (1 + z) := by
  have hUb : 0 ≤ U + b := add_nonneg (hu.trans huU) hb
  have hmon := monotoneOn_mul_log_one_add_div (mul_nonneg hz hb) hu hUb
    (huU.trans (le_add_of_nonneg_right hb))
  have hratio : z * b / (U + b) ≤ z :=
    div_le_of_le_mul₀ hUb hz (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hu.trans huU)) hz)
  exact hmon.trans (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity) (add_le_add_right hratio 1)) hUb)

end Real
