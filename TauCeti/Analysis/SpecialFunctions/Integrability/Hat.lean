/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Analysis.SpecialFunctions.Hat

/-!
# Integrability of the hat function

The clipped triangle `y ↦ max 0 (1 - |y| / L)`, the hat function rescaled to `[-L, L]`
(`TauCeti.hatFunction_div`), is continuous with compact support for `L > 0`, hence integrable.

## Main results

* `TauCeti.integrable_max_zero_one_sub_abs_div`: the clipped triangle of positive width is
  integrable.
-/

public section

open MeasureTheory

namespace TauCeti

/-- The clipped triangle `max 0 (1 - |y| / L)` of a positive width `L`, the hat function rescaled
to `[-L, L]` (`hatFunction_div`), is integrable. -/
theorem integrable_max_zero_one_sub_abs_div {L : ℝ} (hL : 0 < L) :
    Integrable fun y : ℝ ↦ max 0 (1 - |y| / L) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop) <|
    HasCompactSupport.intro (isCompact_Icc (a := -L) (b := L)) fun _ hy ↦
      max_zero_one_sub_abs_div_eq_zero_of_le hL (not_le.1 fun h ↦ hy (abs_le.1 h)).le

end TauCeti
