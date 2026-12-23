/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Integrability under quadratic decay with a logarithmic loss

On the real line, `(1 + |y|)⁻²` is integrable with room to spare: it stays integrable after
multiplication by `1 + log (|y| + 2)`, since `log (|y| + 2) ≤ 2 (1 + |y|) ^ (1/2)` and
`(1 + |y|) ^ (-3/2)` is integrable. Consequently a function `H` with `(1 + |y|)² ‖H y‖ ≤ B` is
integrable, and so is its product with a factor `a` of logarithmic growth
`‖a y‖ ≤ A (1 + log (|y| + 2))`. This is the shape of the integrands along a vertical line in
contour arguments for L-functions: a Mellin transform decaying like `|Im s|⁻²` against a
logarithmic derivative of a gamma factor.

## Main results

* `TauCeti.integrable_one_add_log_div_one_add_abs_sq`: `(1 + log (|y| + 2)) / (1 + |y|)²` is
  integrable on `ℝ`.
* `TauCeti.integrable_mul_of_norm_le_one_add_log_of_one_add_abs_sq_mul_norm_le`: a product
  `a y * H y` with `‖a y‖ ≤ A (1 + log (|y| + 2))` and `(1 + |y|)² ‖H y‖ ≤ B` is integrable.
* `TauCeti.integrable_of_one_add_abs_sq_mul_norm_le`: a function `H` with
  `(1 + |y|)² ‖H y‖ ≤ B` is integrable.
-/

public section

open MeasureTheory

namespace TauCeti

/-- The majorant `(1 + log (|y| + 2)) / (1 + |y|)²` is integrable on `ℝ`. -/
theorem integrable_one_add_log_div_one_add_abs_sq :
    Integrable fun y : ℝ ↦ (1 + Real.log (|y| + 2)) / (1 + |y|) ^ 2 := by
  have hi : Integrable fun y : ℝ ↦ (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) :=
    integrable_one_add_norm (by norm_num)
  refine (hi.const_mul 3).mono' ?_ (ae_of_all _ fun y ↦ ?_)
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  have hsqrt : 1 ≤ (1 + |y|) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg y]) (by norm_num)
  -- `log (|y| + 2) = log ((1 + |y|) + 1) ≤ 2 (1 + |y|) ^ (1/2)`.
  have hlog : Real.log (|y| + 2) ≤ (1 + |y|) ^ (1 / 2 : ℝ) / (1 / 2) := by
    simpa only [show 1 + |y| + 1 = |y| + 2 by ring] using
      Real.log_add_one_le_rpow_div (x := 1 + |y|) (ε := 1 / 2) (by positivity) (by norm_num)
        (by norm_num)
  have hpow : (1 + ‖y‖) ^ (-(3 / 2 : ℝ)) * (1 + |y|) ^ 2 = (1 + |y|) ^ (1 / 2 : ℝ) := by
    rw [Real.norm_eq_abs, ← Real.rpow_natCast, ← Real.rpow_add (by positivity)]
    norm_num
  have hlog0 : 0 ≤ Real.log (|y| + 2) := Real.log_nonneg (by linarith [abs_nonneg y])
  rw [Real.norm_of_nonneg (div_nonneg (by linarith) (by positivity)),
    div_le_iff₀ (by positivity), mul_assoc, hpow]
  linarith

/-- A product `a y * H y`, with `a` of logarithmic growth `‖a y‖ ≤ A (1 + log (|y| + 2))` and
`H` of quadratic decay `(1 + |y|)² ‖H y‖ ≤ B`, is integrable on `ℝ`. -/
theorem integrable_mul_of_norm_le_one_add_log_of_one_add_abs_sq_mul_norm_le {𝕜 : Type*}
    [NonUnitalNormedRing 𝕜] {a H : ℝ → 𝕜} (ha : AEStronglyMeasurable a)
    (hH : AEStronglyMeasurable H) {A B : ℝ} (hA : ∀ y, ‖a y‖ ≤ A * (1 + Real.log (|y| + 2)))
    (hB : ∀ y, (1 + |y|) ^ 2 * ‖H y‖ ≤ B) : Integrable fun y ↦ a y * H y := by
  refine (integrable_one_add_log_div_one_add_abs_sq.const_mul (A * B)).mono' (ha.mul hH)
    (ae_of_all _ fun y ↦ ?_)
  have hHy : ‖H y‖ ≤ B / (1 + |y|) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hB y
  calc ‖a y * H y‖ ≤ ‖a y‖ * ‖H y‖ := norm_mul_le _ _
    _ ≤ (A * (1 + Real.log (|y| + 2))) * (B / (1 + |y|) ^ 2) :=
        mul_le_mul (hA y) hHy (norm_nonneg _) ((norm_nonneg _).trans (hA y))
    _ = A * B * ((1 + Real.log (|y| + 2)) / (1 + |y|) ^ 2) := by ring

/-- A function `H` of quadratic decay `(1 + |y|)² ‖H y‖ ≤ B` is integrable on `ℝ`. -/
theorem integrable_of_one_add_abs_sq_mul_norm_le {E : Type*} [NormedAddCommGroup E]
    {H : ℝ → E} (hH : AEStronglyMeasurable H) {B : ℝ}
    (hB : ∀ y, (1 + |y|) ^ 2 * ‖H y‖ ≤ B) : Integrable H := by
  refine (integrable_one_add_log_div_one_add_abs_sq.const_mul B).mono' hH
    (ae_of_all _ fun y ↦ ?_)
  have hlog : 1 ≤ 1 + Real.log (|y| + 2) := by
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ |y| + 2 by linarith [abs_nonneg y])]
  have hB0 : 0 ≤ B := (by positivity : 0 ≤ (1 + |y|) ^ 2 * ‖H y‖).trans (hB y)
  calc ‖H y‖ ≤ B / (1 + |y|) ^ 2 := by
        rw [le_div_iff₀ (by positivity), mul_comm]
        exact hB y
    _ ≤ B * ((1 + Real.log (|y| + 2)) / (1 + |y|) ^ 2) := by
        rw [mul_div_assoc']
        gcongr
        exact le_mul_of_one_le_right hB0 hlog

end TauCeti
