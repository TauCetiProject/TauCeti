/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.CalderonZygmund.StandardKernel

/-!
# Far off-diagonal difference bound for standard kernels

For a standard Calderón–Zygmund kernel `K` (`TauCeti.IsStandardKernel K n C δ`) on a pseudometric
space, this file proves a pointwise bound on `‖K u v - K u y‖` when `u` lies within `r` of `x`,
`v` lies within `s ≤ r` of `y`, and `x`, `y` are far apart (`4 * r ≤ dist x y`,
`0 < dist x y`), with denominator `(r + dist x y) ^ (n + δ)`. This is the kernel estimate used for
the almost-orthogonality step of the `T(1)` theorem.

## Main declarations

* `TauCeti.IsStandardKernel.norm_sub_le_of_dist_le`: for `0 ≤ n + δ`,
  `‖K u v - K u y‖ ≤ (5 / 3) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ)`.
-/

public section

open scoped NNReal

namespace TauCeti

namespace IsStandardKernel

variable {X G : Type*} [PseudoMetricSpace X] [SeminormedAddGroup G]
  {K : X → X → G} {n : ℝ} {C : ℝ≥0} {δ : ℝ}

/-- Pointwise kernel difference bound in the far off-diagonal regime: when `0 ≤ n + δ`,
`0 < dist x y`, `s ≤ r`, `4 * r ≤ dist x y`, `dist u x ≤ r`, and `dist v y ≤ s`, we have
`‖K u v - K u y‖ ≤ (5 / 3) ^ (n + δ) * C * s ^ δ / (r + dist x y) ^ (n + δ)`. -/
theorem norm_sub_le_of_dist_le (h : IsStandardKernel K n C δ) (hn : 0 ≤ n + δ)
    {r s : ℝ} {x y u v : X} (hxy : 0 < dist x y) (hsr : s ≤ r) (hfar : 4 * r ≤ dist x y)
    (hux : dist u x ≤ r) (hvy : dist v y ≤ s) :
    ‖K u v - K u y‖ ≤ (5 / 3 : ℝ) ^ (n + δ) * (C : ℝ) * s ^ δ /
      (r + dist x y) ^ (n + δ) := by
  have hs0 : 0 ≤ s := dist_nonneg.trans hvy
  have hr0 : 0 ≤ r := hs0.trans hsr
  have huy : 3 / 4 * dist x y ≤ dist u y := by linarith [dist_triangle_left x y u]
  have hden : r + dist x y ≤ 5 / 3 * dist u y := by linarith
  have huy_pos : 0 < dist u y := by linarith
  have h2 : 2 * dist v y < dist u y := by linarith
  have hKv : ‖K u v - K u y‖ ≤ (C : ℝ) * dist v y ^ δ / dist u y ^ (n + δ) := by
    have h' := (h.norm_sub_le_mul_rpow h2).1
    rwa [Real.rpow_neg dist_nonneg, ← mul_assoc, ← div_eq_mul_inv] at h'
  have h1 : dist v y ^ δ ≤ s ^ δ := Real.rpow_le_rpow dist_nonneg hvy h.exponent_pos.le
  have h3 : (r + dist x y) ^ (n + δ) ≤ (5 / 3 : ℝ) ^ (n + δ) * dist u y ^ (n + δ) := by
    rw [← Real.mul_rpow (by positivity) huy_pos.le]
    exact Real.rpow_le_rpow (by positivity) hden hn
  refine hKv.trans ?_
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos huy_pos _) (Real.rpow_pos_of_pos (by positivity) _)]
  calc (C : ℝ) * dist v y ^ δ * (r + dist x y) ^ (n + δ)
      ≤ (C : ℝ) * s ^ δ * ((5 / 3 : ℝ) ^ (n + δ) * dist u y ^ (n + δ)) := by gcongr
    _ = _ := by ring

end IsStandardKernel

end TauCeti
