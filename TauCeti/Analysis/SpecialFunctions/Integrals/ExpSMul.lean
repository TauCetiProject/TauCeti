/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral of an exponential multiple of a vector

For a real rate `a` and a vector `v` of a complete real normed space, the velocity
`ρ ↦ a e^(a (ρ - t)) v` of the exponential curve `ρ ↦ e^(a (ρ - t)) v` integrates to its increment.

## Main declarations

* `TauCeti.integral_smul_exp_mul_smul`:
  `∫ ρ in t..s, a • exp (a * (ρ - t)) • v = (exp (a * (s - t)) - 1) • v`, for every real `a`,
  including `a = 0`.
-/

public section

open Real

namespace TauCeti

/-- The integral of `ρ ↦ a e^(a (ρ - t)) v` from `t` to `s` is `(e^(a (s - t)) - 1) v`. -/
theorem integral_smul_exp_mul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a t s : ℝ) (v : E) :
    ∫ ρ in t..s, a • exp (a * (ρ - t)) • v = (exp (a * (s - t)) - 1) • v := by
  have hderiv (ρ : ℝ) : HasDerivAt (fun ρ ↦ exp (a * (ρ - t)) • v)
      (a • exp (a * (ρ - t)) • v) ρ := by
    have := ((((hasDerivAt_id ρ).sub_const t).const_mul a).exp).smul_const v
    simp only [id_eq, mul_one] at this
    convert this using 1
    rw [smul_smul, mul_comm]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hderiv ρ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [sub_smul]

end TauCeti
