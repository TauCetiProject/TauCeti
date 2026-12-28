/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# The gradient of a positive part

A real function `p` on a Hilbert space with `∇p = p v` at a point `x`, for a vector `v`, has a
differentiable positive part `max p 0` there, with `∇(max p 0) = (max p 0) v`. Where `p x = 0` the
gradient of `p` is `0`, so the kink of the maximum does no harm. For a density `p` the vector `v` is
the score `∇p / p`.

## Main statements

* `TauCeti.hasGradientAt_max_zero`: the gradient of the positive part.
-/

public section

open Filter Topology

namespace TauCeti

/-- If the gradient of `p` at `x` is `p x • v`, then the gradient of the positive part `max p 0` at
`x` is `max (p x) 0 • v`: where `p` vanishes, so does its gradient. -/
theorem hasGradientAt_max_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : E → ℝ} {x v : E} (hp : HasGradientAt p (p x • v) x) :
    HasGradientAt (fun x ↦ max (p x) 0) (max (p x) 0 • v) x := by
  have hc : ContinuousAt p x := hp.hasFDerivAt.continuousAt
  rcases lt_trichotomy (p x) 0 with h | h | h
  · rw [max_eq_right h.le, zero_smul]
    refine (hasGradientAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually_lt_const h] with y hy using max_eq_right hy.le
  · rw [hasGradientAt_iff_isLittleO] at hp ⊢
    simp only [h, zero_smul, inner_zero_left, sub_zero, max_self] at hp ⊢
    refine (Asymptotics.isBigO_of_le _ fun y ↦ ?_).trans_isLittleO hp
    simpa using abs_max_sub_max_le_abs (p y) 0 0
  · rw [max_eq_left h.le]
    refine hp.congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually_const_lt h] with y hy using max_eq_left hy.le

end TauCeti
