/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The smooth transition is strictly increasing between its plateaus

The derivative of `Real.smoothTransition` vanishes on `(-∞, 0]` and on `[1, ∞)`. This file shows
that it is positive in between, so the smooth transition is strictly increasing on `[0, 1]`.
Reparametrizing a path over `[0, 1]` by the smooth transition therefore extends it smoothly by
constants outside `[0, 1]`, without creating new critical points in `(0, 1)`.

## Main results

* `Real.smoothTransition.deriv_pos_iff`: `deriv Real.smoothTransition x` is positive exactly for
  `x ∈ (0, 1)`.
* `Real.smoothTransition.strictMonoOn_Icc`: the smooth transition is strictly increasing on
  `[0, 1]`.
-/

public section

open Set

namespace Real.smoothTransition

/-- The derivative of the smooth transition is positive exactly on the open interval `(0, 1)`. -/
theorem deriv_pos_iff {x : ℝ} : 0 < deriv Real.smoothTransition x ↔ x ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun h ↦ ⟨lt_of_not_ge fun h0 ↦ h.ne' (deriv_of_nonpos h0),
    lt_of_not_ge fun h1 ↦ h.ne' (deriv_of_one_le h1)⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  have h1' : 0 < 1 - x := sub_pos.2 h1
  have hg := expNegInvGlue.hasDerivAt x
  have hh := (expNegInvGlue.hasDerivAt (1 - x)).comp_const_sub 1 x
  have hd : HasDerivAt Real.smoothTransition _ x := hg.fun_div (hg.fun_add hh) (pos_denom x).ne'
  rw [hd.deriv]
  have hA := expNegInvGlue.pos_of_pos h0
  have hB := expNegInvGlue.pos_of_pos h1'
  refine div_pos ?_ (pow_pos (pos_denom x) 2)
  have hpos : 0 < expNegInvGlue x * expNegInvGlue (1 - x) * (x⁻¹ ^ 2 + (1 - x)⁻¹ ^ 2) := by
    positivity
  linarith

/-- The smooth transition is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_Icc : StrictMonoOn Real.smoothTransition (Icc 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 1) Real.smoothTransition.continuous.continuousOn
    fun _ hx ↦ deriv_pos_iff.2 (by rwa [interior_Icc] at hx)

end Real.smoothTransition
