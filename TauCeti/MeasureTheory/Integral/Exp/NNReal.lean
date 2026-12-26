/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential tails on the nonnegative half-line

This file computes the integral of an exponential over a tail `(s, ∞)` for `TauCeti.nnvolume`,
Lebesgue measure on `ℝ≥0`. On `ℝ` this is `TauCeti.lintegral_Ioi_ofReal_exp_mul`.

## Main results

* `TauCeti.setLIntegral_Ioi_exp_neg_mul_nnvolume`: `∫ₛ^∞ exp (-c t) dt = c⁻¹ exp (-c s)` in `ℝ≥0∞`,
  for every rate `c ≥ 0`; for `c = 0` both sides are `∞`.
* `TauCeti.setLIntegral_Ioi_mul_exp_neg_mul_nnvolume_le`: `∫ₛ^∞ c exp (-c t) dt ≤ exp (-c s)`.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TauCeti

/-- The integral of `exp (-c t)` over `(s, ∞)` is `c⁻¹ exp (-c s)`, for every rate `c ≥ 0`. For
`c = 0` both sides are `∞`. -/
theorem setLIntegral_Ioi_exp_neg_mul_nnvolume (c s : ℝ≥0) :
    ∫⁻ t in Ioi s, ENNReal.ofReal (Real.exp (-(c * t))) ∂nnvolume =
      (c : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Real.exp (-(c * s))) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioi (s : ℝ) = Ioi s := by ext; simp
  rw [← hpre, ← setLIntegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-(c * x))))
    measurableSet_Ioi (by fun_prop) measurable_coe_nnreal_real, map_coe_nnvolume,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.2 fun x hx ↦ s.coe_nonneg.trans (le_of_lt hx)]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hc' : (0 : ℝ) < c := by positivity
  simp only [← neg_mul]
  rw [lintegral_Ioi_ofReal_exp_mul (neg_lt_zero.2 hc'), neg_div_neg_eq,
    ENNReal.ofReal_div_of_pos hc', ENNReal.ofReal_coe_nnreal, ENNReal.div_eq_inv_mul]

/-- The integral of `c exp (-c t)` over `(s, ∞)` is at most `exp (-c s)`, for every rate `c ≥ 0`.
Equality fails only for `c = 0`, where the integral is `0`. -/
theorem setLIntegral_Ioi_mul_exp_neg_mul_nnvolume_le (c s : ℝ≥0) :
    ∫⁻ t in Ioi s, c * ENNReal.ofReal (Real.exp (-(c * t))) ∂nnvolume ≤
      ENNReal.ofReal (Real.exp (-(c * s))) := by
  rw [lintegral_const_mul _ (by fun_prop), setLIntegral_Ioi_exp_neg_mul_nnvolume, ← mul_assoc]
  exact mul_le_of_le_one_left' (ENNReal.mul_inv_le_one _)

end TauCeti
