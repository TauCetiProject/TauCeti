/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Concavity of the negative powers of the Japanese bracket near the origin

For `b ≥ 0`, the function `t ↦ (1 + t ^ 2) ^ (-b)` on the real line has second derivative
`2 b (1 + t ^ 2) ^ (-b - 2) ((2 b + 1) t ^ 2 - 1)`. So it is concave on the interval
`(2 b + 1) t ^ 2 ≤ 1` (`TauCeti.concaveOn_one_add_sq_rpow_neg`), and for `b > 0` this is the largest
interval around the origin on which it is concave.
-/

public section

namespace TauCeti

/-- For `b ≥ 0`, the function `t ↦ (1 + t ^ 2) ^ (-b)` is concave on the interval
`(2 b + 1) t ^ 2 ≤ 1`. -/
theorem concaveOn_one_add_sq_rpow_neg {b : ℝ} (hb : 0 ≤ b) :
    ConcaveOn ℝ {t : ℝ | (2 * b + 1) * t ^ 2 ≤ 1} fun t => (1 + t ^ 2) ^ (-b) := by
  have hpos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity
  have hconv : Convex ℝ {t : ℝ | (2 * b + 1) * t ^ 2 ≤ 1} := by
    simpa using ((even_two.convexOn_pow (𝕜 := ℝ)).smul (by linarith : 0 ≤ 2 * b + 1)).convex_le 1
  have hrpow (c t : ℝ) : HasDerivAt (fun t : ℝ => (1 + t ^ 2) ^ c)
      (2 * t * c * (1 + t ^ 2) ^ (c - 1)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add 1).rpow_const (p := c) (Or.inl (hpos t).ne')
  refine concaveOn_of_hasDerivWithinAt2_nonpos hconv
    (f' := fun t => 2 * t * -b * (1 + t ^ 2) ^ (-b - 1))
    (f'' := fun t => 2 * -b * (1 + t ^ 2) ^ (-b - 1) +
      2 * t * -b * (2 * t * (-b - 1) * (1 + t ^ 2) ^ (-b - 1 - 1)))
    (fun t _ => (hrpow (-b) t).continuousAt.continuousWithinAt)
    (fun t _ => (hrpow (-b) t).hasDerivWithinAt) (fun t _ => ?_) fun t ht => ?_
  · have h2 : HasDerivAt (fun t : ℝ => 2 * t * -b) (2 * -b) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).mul_const (-b)
    exact (h2.mul (hrpow (-b - 1) t)).hasDerivWithinAt
  · have ht' : (2 * b + 1) * t ^ 2 ≤ 1 := interior_subset ht
    have hr : (1 + t ^ 2) ^ (-b - 1) = (1 + t ^ 2) ^ (-b - 1 - 1) * (1 + t ^ 2) := by
      rw [← Real.rpow_add_one (hpos t).ne', sub_add_cancel]
    calc 2 * -b * (1 + t ^ 2) ^ (-b - 1) +
          2 * t * -b * (2 * t * (-b - 1) * (1 + t ^ 2) ^ (-b - 1 - 1))
        = 2 * b * (1 + t ^ 2) ^ (-b - 1 - 1) * ((2 * b + 1) * t ^ 2 - 1) := by
          rw [hr]
          ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

end TauCeti
