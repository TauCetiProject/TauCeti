/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Convexity of exponential-over-power quotients

For every real `c` and real exponent `p ≥ 0`, the function `u ↦ exp (c * u) / u ^ p` is convex on
`(0, ∞)`: on that half-line it equals `exp (c * u - p * log u)`, the composition of the monotone
convex exponential with the convex function `c * u - p * log u`.

Combined with the upper Hermite–Hadamard (trapezoid) inequality
(`ConvexOn.intervalIntegral_le_sub_mul_add_div_two`), this yields rigorous numerical upper bounds
for integrals of `exp (c * u) / u ^ n` (such as `∫ (√t log² t)⁻¹ dt = ∫ exp (u / 2) / u² du`
under `t = exp u`).

## Main results

* `TauCeti.convexOn_exp_mul_div_rpow`: `u ↦ exp (c * u) / u ^ p` is convex on `(0, ∞)` for `0 ≤ p`.
* `TauCeti.convexOn_exp_mul_div_pow`: `u ↦ exp (c * u) / u ^ n` is convex on `(0, ∞)` for `n : ℕ`.
-/

public section

open Real Set

namespace TauCeti

/-- For every real `c` and real `p ≥ 0`, the function `u ↦ exp (c * u) / u ^ p` is convex on
`(0, ∞)`. -/
theorem convexOn_exp_mul_div_rpow (c : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun u : ℝ ↦ exp (c * u) / u ^ p) := by
  refine ⟨convex_Ioi 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hxy : 0 < a * x + b * y := by
    simpa only [smul_eq_mul, mem_Ioi] using convex_Ioi (0 : ℝ) hx hy ha hb hab
  have hlog : a * log x + b * log y ≤ log (a * x + b * y) := by
    simpa only [smul_eq_mul] using strictConcaveOn_log_Ioi.concaveOn.2 hx hy ha hb hab
  have harg : c * (a * x + b * y) - p * log (a * x + b * y) ≤
      a * (c * x - p * log x) + b * (c * y - p * log y) := by
    nlinarith
  have hconv : exp (a * (c * x - p * log x) + b * (c * y - p * log y)) ≤
      a * exp (c * x - p * log x) + b * exp (c * y - p * log y) := by
    simpa only [smul_eq_mul] using convexOn_exp.2 (mem_univ (c * x - p * log x))
      (mem_univ (c * y - p * log y)) ha hb hab
  have hexp := (exp_le_exp.mpr harg).trans hconv
  simpa only [exp_sub, rpow_def_of_pos hx, rpow_def_of_pos hy, rpow_def_of_pos hxy,
    mul_comm p, smul_eq_mul] using hexp

/-- For every real `c` and natural number `n`, the function `u ↦ exp (c * u) / u ^ n` is convex on
`(0, ∞)`. -/
theorem convexOn_exp_mul_div_pow (c : ℝ) (n : ℕ) :
    ConvexOn ℝ (Ioi (0 : ℝ)) (fun u : ℝ ↦ exp (c * u) / u ^ n) := by
  simpa only [rpow_natCast] using convexOn_exp_mul_div_rpow c (Nat.cast_nonneg n)

end TauCeti
