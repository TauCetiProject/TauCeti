/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tortoise coordinates for static black holes

A tortoise coordinate has derivative equal to the reciprocal of the function `D`
in `-D dt² + D⁻¹ dr²`. Factoring the Reissner–Nordström coefficient
by its roots gives two logarithms for distinct horizons. When the roots coalesce,
a pole replaces one of the logarithms. Both formulas are proved with `r² + c` in place of the
numerator `r²`, for a constant `c`: the time shift of the Kerr-star coordinates of a rotating black
hole is the case `c = a²`.

The formulas use the real logarithm of the absolute value, so the derivative identities
also apply between horizons.
-/

public section

open Real

namespace TauCeti.Manifold

/-- The Schwarzschild tortoise coordinate, including the flat and negative mass cases. -/
theorem hasDerivAt_schwarzschildTortoise {M r : ℝ} (hr : r ≠ 0) (h : r ≠ 2 * M) :
    HasDerivAt (fun x => x + 2 * M * log (x - 2 * M)) (1 - 2 * M / r)⁻¹ r := by
  convert (hasDerivAt_id' r).add ((hasDerivAt_log_shift h).const_mul (2 * M)) using 1
  rw [one_sub_div hr, inv_div]
  have := sub_ne_zero.mpr h
  field_simp
  ring

/-- The finite central limit of the Schwarzschild tortoise formula.
For negative mass this endpoint is accessible from the exterior. -/
theorem tendsto_schwarzschildTortoise_zero (M : ℝ) :
    Filter.Tendsto (fun x => x + 2 * M * log (x - 2 * M)) (nhds 0)
      (nhds (2 * M * log (2 * M))) := by
  by_cases h : M = 0
  · simp only [h, mul_zero, zero_mul, add_zero]
    exact Filter.tendsto_id
  have hc : ContinuousAt (fun x : ℝ => x + 2 * M * log (x - 2 * M)) 0 :=
    continuousAt_id.add (continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).log (by simp [h])))
  simpa using hc.tendsto

/-- A primitive of `(r² + c) / ((r - a) (r - b))` for distinct roots `a` and `b`. The
Reissner–Nordström tortoise coordinate is the case `c = 0`. -/
theorem hasDerivAt_distinctRootsTortoise {a b r : ℝ} (c : ℝ)
    (hab : a ≠ b) (ha : r ≠ a) (hb : r ≠ b) :
    HasDerivAt (fun x => x + (a ^ 2 + c) / (a - b) * log (x - a) -
      (b ^ 2 + c) / (a - b) * log (x - b)) ((r ^ 2 + c) / ((r - a) * (r - b))) r := by
  convert ((hasDerivAt_id' r).add ((hasDerivAt_log_shift ha).const_mul
    ((a ^ 2 + c) / (a - b)))).sub
      ((hasDerivAt_log_shift hb).const_mul ((b ^ 2 + c) / (a - b))) using 1
  have := sub_ne_zero.mpr hab
  have h₁ := sub_ne_zero.mpr ha
  have h₂ := sub_ne_zero.mpr hb
  field_simp
  ring

/-- A primitive of `(r² + c) / (r - M)²`, for a double root `M`. The extremal Reissner–Nordström
tortoise coordinate is the case `c = 0`. -/
theorem hasDerivAt_doubleRootTortoise {M r : ℝ} (c : ℝ) (h : r ≠ M) :
    HasDerivAt (fun x => x + 2 * M * log (x - M) - (M ^ 2 + c) / (x - M))
      ((r ^ 2 + c) / (r - M) ^ 2) r := by
  have hn := sub_ne_zero.mpr h
  convert ((hasDerivAt_id' r).add ((hasDerivAt_log_shift h).const_mul (2 * M))).sub
    ((hasDerivAt_const r (M ^ 2 + c)).div ((hasDerivAt_id' r).sub_const M) hn) using 1
  field_simp
  ring

/-- The subextremal Reissner–Nordström tortoise coordinate in terms of the two
distinct horizon radii `a` and `b`. -/
theorem hasDerivAt_reissnerNordstromTortoise {a b r : ℝ}
    (hab : a ≠ b) (ha : r ≠ a) (hb : r ≠ b) :
    HasDerivAt (fun x => x + a ^ 2 / (a - b) * log (x - a) -
      b ^ 2 / (a - b) * log (x - b)) (((r - a) * (r - b) / r ^ 2)⁻¹) r := by
  simpa only [add_zero, inv_div] using hasDerivAt_distinctRootsTortoise 0 hab ha hb

/-- The extremal Reissner–Nordström tortoise coordinate at a double horizon. -/
theorem hasDerivAt_extremalReissnerNordstromTortoise {M r : ℝ} (hr : r ≠ 0) (h : r ≠ M) :
    HasDerivAt (fun x => x + 2 * M * log (x - M) - M ^ 2 / (x - M))
      ((1 - M / r) ^ 2)⁻¹ r := by
  rw [one_sub_div hr, div_pow, inv_div]
  simpa only [add_zero] using hasDerivAt_doubleRootTortoise 0 h

end TauCeti.Manifold
