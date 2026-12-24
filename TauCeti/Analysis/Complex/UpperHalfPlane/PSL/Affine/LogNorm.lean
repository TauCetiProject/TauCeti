/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module


public import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Dilation

import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Affine

/-!
# Log norm under upper half-plane dilation

## Main declaration

* `TauCeti.UpperHalfPlane.log_norm_dilation_smul` gives the additive shift of the log norm
  under dilation.

## References

* The authors of `lean-low-dimensional-topology` give the corresponding formula
  `verticalAxisProjectionCoordinate_logDilation`. Their matrix parameter `s` shifts the
  projection coordinate by `2 * s`. Tau Ceti's arclength parameter `t` shifts it by `t`.
  [VerticalAxisProjection.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Hyperbolic/Metric/VerticalAxisProjection.lean#L68-L82),
  [Apache License, Version 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).
-/

public section

open Matrix.SpecialLinearGroup (dilation)
open scoped UpperHalfPlane

namespace TauCeti.UpperHalfPlane

/-- Dilation shifts the signed arclength coordinate of the imaginary-axis projection. -/
@[simp]
theorem log_norm_dilation_smul (t : ℝ) (z : ℍ) :
    Real.log ‖((dilation t • z : ℍ) : ℂ)‖ = t + Real.log ‖(z : ℂ)‖ := by
  rw [coe_dilation_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le,
    Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr z.ne_zero), Real.log_exp]

end TauCeti.UpperHalfPlane
