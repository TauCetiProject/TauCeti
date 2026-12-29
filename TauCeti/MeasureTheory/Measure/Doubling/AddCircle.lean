/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.MeasureTheory.Measure.Doubling
import TauCeti.MeasureTheory.Measure.AddCircle.Ball

/-!
# Arc length on a circle is doubling

Doubling the radius of a ball in the circle `ℝ ⧸ ℤT` at most doubles its length, so arc length and
normalized arc length are doubling in the sense of `TauCeti.IsDoubling`.

## Main results

* `AddCircle.isDoubling_volume`, `AddCircle.isDoubling_haarAddCircle`: arc length and normalized
  arc length are doubling with constant two.
-/

public section

open MeasureTheory

namespace AddCircle

variable {T : ℝ} [Fact (0 < T)]

/-- Arc length is a doubling measure with constant two. -/
theorem isDoubling_volume : TauCeti.IsDoubling (volume : Measure (AddCircle T)) 2 :=
  TauCeti.isDoubling_iff.2 fun x r ↦ by simpa using volume_ball_mul_le one_le_two x r

/-- Normalized arc length is a doubling measure with constant two. -/
theorem isDoubling_haarAddCircle :
    TauCeti.IsDoubling (haarAddCircle : Measure (AddCircle T)) 2 :=
  TauCeti.isDoubling_iff.2 fun x r ↦ by simpa using haarAddCircle_ball_mul_le one_le_two x r

end AddCircle
