/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Continuity of `∫⁻ x in S, ‖f x‖ₑ ^ p` on `Lᵖ`

For `1 ≤ p < ∞` and any set `S`, the integral over `S` of the `p`-th power of the norm is a
continuous function on `Lᵖ`, with values in `ℝ≥0∞`. An identity or an inequality between such
integrals can therefore be proved on a dense set of functions.

## Main statements

* `MeasureTheory.Lp.continuous_setLIntegral_eNorm_rpow`: the statement for `1 ≤ p`. For `p = ∞` it
  is trivial, since the exponent `p.toReal` is then `0`.
* `MeasureTheory.Lp.continuous_setLIntegral_eNorm_sq`: the case `p = 2`, with a natural power.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

/-- For `1 ≤ p < ∞`, the integral of `‖f‖ᵖ` over a set is a continuous function of `f ∈ Lᵖ`. For
`p = ∞` the exponent `p.toReal` is `0` and the function is constant. -/
theorem continuous_setLIntegral_eNorm_rpow {p : ℝ≥0∞} [hp_one : Fact (1 ≤ p)] (S : Set α) :
    Continuous fun f : Lp E p μ ↦ ∫⁻ x in S, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rcases eq_or_ne p ∞ with rfl | hp
  · simpa using continuous_const
  have hp₀ : p ≠ 0 := (zero_lt_one.trans_le hp_one.out).ne'
  -- The integral is the `p`-th power of the norm of the restriction of `f` to `S`.
  let R (f : Lp E p μ) : Lp E p (μ.restrict S) := ((Lp.memLp f).restrict S).toLp f
  have hR : LipschitzWith 1 R := fun f g ↦ by
    rw [Lp.edist_toLp_toLp, Lp.edist_def, ENNReal.coe_one, one_mul]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  have h (f : Lp E p μ) : ∫⁻ x in S, ‖f x‖ₑ ^ p.toReal ∂μ = ‖R f‖ₑ ^ p.toReal := by
    rw [Lp.eNorm_toLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp
      ((Lp.memLp f).restrict S).aestronglyMeasurable, ← ENNReal.rpow_mul,
      one_div_mul_cancel (ENNReal.toReal_ne_zero.2 ⟨hp₀, hp⟩), ENNReal.rpow_one]
  simp_rw [h]
  exact (ENNReal.continuous_rpow_const (y := p.toReal)).comp hR.continuous.eNorm

/-- The integral of `‖f‖²` over a set is a continuous function of `f ∈ L²`. -/
theorem continuous_setLIntegral_eNorm_sq (S : Set α) :
    Continuous fun f : Lp E 2 μ ↦ ∫⁻ x in S, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using continuous_setLIntegral_eNorm_rpow (E := E) (p := 2) (μ := μ) S

end MeasureTheory.Lp
