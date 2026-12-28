/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Const

/-!
# The `C¹` distance at a point only depends on the germ

The distance `‖f x - y‖ + ‖Df(x) - A‖` of a map `f` at `x` to a value `y` and a linear map `A`
only depends on `f` near `x`. In particular, a map vanishing near `x` is at the distance
`‖y‖ + ‖A‖`. Estimates of this distance on cut-off maps, such as the distance to a stationary
cylinder along an end of a punctured surface, use these on the parts where the cutoff is `1` or
`0`.

## Main results

* `Filter.EventuallyEq.norm_sub_add_norm_fderiv_sub_eq`: two maps which agree near `x` are at the
  same `C¹` distance at `x` from `y` and `A`.
* `Filter.EventuallyEq.norm_sub_add_norm_fderiv_sub_eq_norm_add_norm`: a map vanishing near `x` is
  at the `C¹` distance `‖y‖ + ‖A‖` at `x` from `y` and `A`.
-/

public section

open scoped Topology

namespace Filter.EventuallyEq

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : E → F} {x : E}

/-- Two maps which agree near `x` are at the same `C¹` distance at `x` from a value `y` and a
linear map `A`. -/
theorem norm_sub_add_norm_fderiv_sub_eq (h : f =ᶠ[𝓝 x] g) (y : F) (A : E →L[𝕜] F) :
    ‖f x - y‖ + ‖fderiv 𝕜 f x - A‖ = ‖g x - y‖ + ‖fderiv 𝕜 g x - A‖ := by
  rw [h.eq_of_nhds, h.fderiv_eq]

/-- A map which vanishes near `x` is at the `C¹` distance `‖y‖ + ‖A‖` at `x` from a value `y` and a
linear map `A`. -/
theorem norm_sub_add_norm_fderiv_sub_eq_norm_add_norm (h : f =ᶠ[𝓝 x] 0) (y : F)
    (A : E →L[𝕜] F) : ‖f x - y‖ + ‖fderiv 𝕜 f x - A‖ = ‖y‖ + ‖A‖ := by
  rw [h.norm_sub_add_norm_fderiv_sub_eq, fderiv_zero, Pi.zero_apply, Pi.zero_apply, zero_sub,
    zero_sub, norm_neg, norm_neg]

end Filter.EventuallyEq
