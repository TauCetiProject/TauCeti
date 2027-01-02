/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.Normed
import TauCeti.Analysis.SpecialFunctions.Pow.Holder

/-!
# The truncated cusp as an element of the Hölder space

For `α ≤ 1`, the cusp `x ↦ ‖x‖ ^ α` on a normed group, truncated at height `1` and multiplied by a
vector `v`, is a bounded `α`-Hölder function with constant `‖v‖`. Along a unit vector its norm is
the cusp itself on the unit ball, so for `α > 0` its `α`-Hölder difference quotient between `0` and
every other point of the ball is `1`. This makes it the standard example that separates the Hölder
space from its little Hölder subspace (`TauCeti.HolderSpace.littleHolder_ne_top`). For `α = 0` it is
the constant `v`.

## Main declarations

* `TauCeti.HolderSpace.truncatedCusp`: the function `x ↦ min (‖x‖ ^ α) 1 • v` as an element of the
  Hölder space.
* `TauCeti.HolderSpace.norm_truncatedCusp_apply`, `TauCeti.HolderSpace.eqOn_norm_truncatedCusp`: for
  a unit vector `v`, its norm at `x` is `min (‖x‖ ^ α) 1`, which is `‖x‖ ^ α` on the unit ball.
* `TauCeti.HolderSpace.holderWith_truncatedCusp`: it is `α`-Hölder with constant `‖v‖₊`.
-/

public section

noncomputable section

open Metric Set
open scoped NNReal

namespace TauCeti.HolderSpace

variable {α : ℝ≥0} {E Y : Type*} [NormedAddGroup E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The **truncated cusp** along a vector `v`: the bounded `α`-Hölder function
`x ↦ min (‖x‖ ^ α) 1 • v`, for `α ≤ 1`. -/
def truncatedCusp (hα1 : α ≤ 1) (v : Y) : HolderSpace α E Y :=
  ofBoundedContinuousFunction (.ofNormedAddCommGroup (fun x : E ↦ min (‖x‖ ^ (α : ℝ)) 1 • v)
      (((continuous_norm.rpow_const fun _ ↦ .inr α.coe_nonneg).min continuous_const).smul
        continuous_const) ‖v‖ fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (le_min (by positivity) zero_le_one)]
        exact mul_le_of_le_one_left (norm_nonneg v) (min_le_right _ _))
    (holderWith_min_norm_rpow_smul hα1 v).memHolder

@[simp]
theorem truncatedCusp_apply (hα1 : α ≤ 1) (v : Y) (x : E) :
    truncatedCusp hα1 v x = min (‖x‖ ^ (α : ℝ)) 1 • v :=
  (ofBoundedContinuousFunction_apply _ _ x).trans (by simp)

/-- The norm of the truncated cusp along a unit vector is the cusp truncated at height `1`. -/
theorem norm_truncatedCusp_apply (hα1 : α ≤ 1) {v : Y} (hv : ‖v‖ = 1) (x : E) :
    ‖truncatedCusp hα1 v x‖ = min (‖x‖ ^ (α : ℝ)) 1 := by
  rw [truncatedCusp_apply, norm_smul, hv, mul_one,
    Real.norm_of_nonneg (le_min (by positivity) zero_le_one)]

/-- On the open unit ball the norm of the truncated cusp along a unit vector is the cusp. -/
theorem eqOn_norm_truncatedCusp (hα1 : α ≤ 1) {v : Y} (hv : ‖v‖ = 1) :
    EqOn (fun x : E ↦ ‖truncatedCusp hα1 v x‖) (fun x ↦ ‖x‖ ^ (α : ℝ)) (ball 0 1) :=
  fun x hx ↦ (norm_truncatedCusp_apply hα1 hv x).trans
    (min_eq_left (Real.rpow_le_one (norm_nonneg x) (mem_ball_zero_iff.1 hx).le α.coe_nonneg))

/-- The truncated cusp along `v` is `α`-Hölder with constant `‖v‖₊`. -/
theorem holderWith_truncatedCusp (hα1 : α ≤ 1) (v : Y) :
    HolderWith ‖v‖₊ α (truncatedCusp hα1 v : E → Y) :=
  funext (truncatedCusp_apply (E := E) hα1 v) ▸ holderWith_min_norm_rpow_smul hα1 v

end TauCeti.HolderSpace
