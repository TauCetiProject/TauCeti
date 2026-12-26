/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Additive Haar measures are doubling

An additive Haar measure on a real normed space of finite dimension `n` satisfies
`μ(B(x, 2r)) = 2 ^ n μ(B(x, r))`, so it is doubling in the sense of `TauCeti.IsDoubling`.

## Main results

* `TauCeti.isDoubling_of_isAddHaarMeasure`: an additive Haar measure is doubling with constant
  `2 ^ Module.finrank ℝ E`.
-/

public section

namespace TauCeti

open MeasureTheory

/-- An additive Haar measure on a finite-dimensional real normed space is doubling with constant
`2 ^ Module.finrank ℝ E`. -/
theorem isDoubling_of_isAddHaarMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] : IsDoubling μ (2 ^ Module.finrank ℝ E) :=
  isDoubling_iff.2 fun x r ↦ by
    rw [μ.addHaar_ball_mul_of_pos x two_pos, μ.addHaar_ball_center x,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, ENNReal.coe_pow, ENNReal.coe_ofNat]

end TauCeti
