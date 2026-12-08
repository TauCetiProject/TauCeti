/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Convexity of the regions of Apollonius

In a real inner product space the function `y ↦ a ‖y - p‖² + b ‖y - q‖²` is
`(a + b) ‖y‖²` plus an affine function of `y`, so it is convex when `0 ≤ a + b`. Its sublevel sets
include the regions of Apollonius `{y | ‖y - p‖ < ρ ‖y - q‖}` of the points whose distance to `p`
is less than `ρ` times their distance to `q`. For `0 < ρ` and `0 < ‖p - q‖`, these regions are
an open ball when `ρ < 1`, an open half-space when `ρ = 1`, and the complement of a closed ball
when `ρ > 1`. The region is empty for `ρ ≤ 0`. When `‖p - q‖ = 0`, it is empty for `ρ ≤ 1`
and equals `{y | 0 < ‖y - q‖}` for `ρ > 1`. Hence these regions are convex for `ρ ≤ 1`.

## Main results

* `TauCeti.convexOn_mul_norm_sub_sq_add_mul_norm_sub_sq`: for `0 ≤ a + b`, the function
  `y ↦ a ‖y - p‖² + b ‖y - q‖²` is convex.
* `TauCeti.convex_setOf_norm_sub_lt_mul_norm_sub`: for `ρ ≤ 1` the set
  `{y | ‖y - p‖ < ρ ‖y - q‖}` is convex.
* `TauCeti.setOf_norm_lt_and_norm_div_sub_one_lt`: in `ℂ`, a disc intersected with a bound on
  `‖z/(z - 1)‖` is a disc intersected with an Apollonius region.
-/

public section

open scoped RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `0 ≤ a + b`, the function `y ↦ a ‖y - p‖² + b ‖y - q‖²` on a real inner product space is
convex: it is `(a + b) ‖y‖²` plus an affine function. -/
theorem convexOn_mul_norm_sub_sq_add_mul_norm_sub_sq {a b : ℝ} (hab : 0 ≤ a + b) (p q : E) :
    ConvexOn ℝ Set.univ fun y : E ↦ a * ‖y - p‖ ^ 2 + b * ‖y - q‖ ^ 2 := by
  have h₁ : ConvexOn ℝ Set.univ fun y : E ↦ (a + b) * ‖y‖ ^ 2 :=
    ((convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2).smul hab
  have h₂ : ConvexOn ℝ Set.univ fun y : E ↦
      ((-(2 * a)) • (innerₗ E).flip p + (-(2 * b)) • (innerₗ E).flip q) y +
        (a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2) :=
    (LinearMap.convexOn _ convex_univ).add_const _
  refine (h₁.add h₂).congr fun y _ ↦ ?_
  simp only [Pi.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply,
    innerₗ_apply_apply, smul_eq_mul, norm_sub_sq_real]
  ring

/-- **The regions of Apollonius are convex.** For `ρ ≤ 1`, the set of the points `y` of a
real inner product space with `‖y - p‖ < ρ ‖y - q‖` is convex. It is empty for `ρ ≤ 0`. -/
theorem convex_setOf_norm_sub_lt_mul_norm_sub {ρ : ℝ} (hρ : ρ ≤ 1) (p q : E) :
    Convex ℝ {y : E | ‖y - p‖ < ρ * ‖y - q‖} := by
  rcases lt_or_ge ρ 0 with h | h
  · intro y hy
    rw [Set.mem_ofPred_eq] at hy
    exact absurd (hy.trans_le (mul_nonpos_of_nonpos_of_nonneg h.le (norm_nonneg _)))
      (norm_nonneg _).not_gt
  · convert (convexOn_mul_norm_sub_sq_add_mul_norm_sub_sq (a := 1) (b := -ρ ^ 2)
      (by nlinarith) p q).convex_lt 0 using 1
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and]
    rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow]
    constructor <;> intro h <;> linarith

/-- For `r ≤ 1`, the set of the `z` with `‖z‖ < r` and `‖z/(z - 1)‖ < s` is the intersection of
the disc `‖z‖ < r` with the region `‖z‖ < s ‖z - 1‖`. -/
theorem setOf_norm_lt_and_norm_div_sub_one_lt {r : ℝ} (hr : r ≤ 1) (s : ℝ) :
    {z : ℂ | ‖z‖ < r ∧ ‖z / (z - 1)‖ < s} = Metric.ball 0 r ∩ {z | ‖z - 0‖ < s * ‖z - 1‖} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_ball_zero_iff, sub_zero]
  refine and_congr_right fun hz ↦ ?_
  have hz1 : 0 < ‖z - 1‖ :=
    norm_pos_iff.2 (sub_one_ne_zero_of_norm_lt_one (hz.trans_le hr))
  rw [norm_div, div_lt_iff₀ hz1]

end TauCeti
