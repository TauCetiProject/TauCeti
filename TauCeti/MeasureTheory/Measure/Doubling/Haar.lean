/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Additive Haar measures are doubling

## Main result

* `MeasureTheory.Measure.isDoubling_two_pow_finrank`: an additive Haar measure on a real normed
  space of finite dimension `n` is doubling with constant `2ⁿ`.
-/

public section

open Module TauCeti

namespace MeasureTheory.Measure

/-- An additive Haar measure on a real normed space of finite dimension `n` is doubling with
constant `2ⁿ`. -/
theorem isDoubling_two_pow_finrank {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] : IsDoubling μ (2 ^ finrank ℝ E) := by
  refine isDoubling_iff.2 fun x r ↦ (μ.addHaar_ball_two_mul x r).le.trans_eq ?_
  rw [ENNReal.coe_pow, ENNReal.coe_ofNat]

end MeasureTheory.Measure
