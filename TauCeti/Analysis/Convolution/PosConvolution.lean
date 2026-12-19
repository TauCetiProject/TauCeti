/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.Convolution

/-!
# Values of the forward convolution

Mathlib's forward convolution `MeasureTheory.posConvolution f g L ν` is the interval integral
`∫ t in 0..x, L (f t) (g (x - t)) ∂ν` at points `x > 0` and `0` at points `x ≤ 0`.

## Main results

* `MeasureTheory.posConvolution_of_pos`: the value at a point `x > 0`.
* `MeasureTheory.posConvolution_of_nonpos`: the value at a point `x ≤ 0`.
-/

public section

open Set

namespace MeasureTheory

variable {E E' F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] [NormedAddCommGroup F]
  [NormedSpace ℝ E] [NormedSpace ℝ E'] [NormedSpace ℝ F]

/-- At a point `x > 0` the forward convolution is the interval integral
`∫ t in 0..x, L (f t) (g (x - t)) ∂ν`. -/
theorem posConvolution_of_pos {f : ℝ → E} {g : ℝ → E'} {L : E →L[ℝ] E' →L[ℝ] F}
    {ν : Measure ℝ} {x : ℝ} (hx : 0 < x) :
    posConvolution f g L ν x = ∫ t in 0..x, L (f t) (g (x - t)) ∂ν :=
  indicator_of_mem (mem_Ioi.mpr hx) _

/-- At a point `x ≤ 0` the forward convolution vanishes. -/
theorem posConvolution_of_nonpos {f : ℝ → E} {g : ℝ → E'} {L : E →L[ℝ] E' →L[ℝ] F}
    {ν : Measure ℝ} {x : ℝ} (hx : x ≤ 0) : posConvolution f g L ν x = 0 :=
  indicator_of_notMem (notMem_Ioi.mpr hx) _

end MeasureTheory
