/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Lebesgue measure on the unit interval charges every nonempty open set

The measure `volume` on `unitInterval` is the pullback of Lebesgue measure on `ℝ` to `[0, 1]`.
It is positive on every nonempty open subset of `[0, 1]`, also on the half-open neighbourhoods
of the end points `0` and `1`.

## Main statements

* `TauCeti.unitInterval.isOpenPosMeasure_volume`: `volume` on `[0, 1]` is an `IsOpenPosMeasure`.
-/

public section

open MeasureTheory unitInterval

namespace TauCeti.unitInterval

/-- Lebesgue measure on `[0, 1]` charges every nonempty open subset of `[0, 1]`. -/
instance isOpenPosMeasure_volume : (volume : Measure I).IsOpenPosMeasure := by
  rw [unitInterval.volume_def]
  exact Measure.isOpenPosMeasure_comap_subtype_Icc volume zero_lt_one

end TauCeti.unitInterval
