/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Bounds from the sign change of a derivative `w (e^φ - 1)`

When two functions with positive derivatives are compared, the derivative of their difference can
be written `w (e^φ - 1)`, where `w > 0` and `φ` is the logarithm of the ratio of the derivatives.
It has the sign of `φ`. If `φ` changes sign at most once on `(a, ∞)`, then the difference is
monotone on each side of the change, and so it is bounded on one side by its values at `a` and at
infinity.

## Main results

* `TauCeti.lt_apply_of_tendsto_atTop_of_hasDerivAt_mul_exp_sub_one`: `L < f x` for `x > a`, if `f`
  has limit `L` at infinity, `L ≤ f a`, and `φ` changes sign from positive to negative;
* `TauCeti.apply_lt_of_tendsto_atTop_of_hasDerivAt_mul_exp_sub_one`: `f x < L` for `x > a`, if `f`
  has limit `L` at infinity, `f a ≤ L`, and `φ` changes sign from negative to positive.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {f w φ : ℝ → ℝ} {a x L : ℝ}

/-- Let `f` be continuous on `[a, ∞)` with limit `L` at `+∞` and `L ≤ f a`, and with derivative
`w (e^φ - 1)` on `(a, ∞)`, where `w > 0`. If `φ` is negative beyond any point where it is
nonpositive, then `L < f x` for `x > a`. -/
theorem lt_apply_of_tendsto_atTop_of_hasDerivAt_mul_exp_sub_one (hax : a < x)
    (hfc : ContinuousOn f (Ici a))
    (hf : ∀ y, a < y → HasDerivAt f (w y * (Real.exp (φ y) - 1)) y) (hw : ∀ y, a < y → 0 < w y)
    (ha : L ≤ f a) (hlim : Tendsto f atTop (𝓝 L))
    (hφ : ∀ y z, a < y → y < z → φ y ≤ 0 → φ z < 0) : L < f x := by
  refine lt_of_tendsto_atTop_of_hasDerivAt_nonpos_imp_neg hax hfc hf ha hlim fun y z hy hyz h => ?_
  refine mul_neg_of_pos_of_neg (hw z (hy.trans hyz))
    (sub_neg.2 (Real.exp_lt_one_iff.2 (hφ y z hy hyz ?_)))
  exact Real.exp_le_one_iff.1 (sub_nonpos.1 (nonpos_of_mul_nonpos_right h (hw y hy)))

/-- Let `f` be continuous on `[a, ∞)` with limit `L` at `+∞` and `f a ≤ L`, and with derivative
`w (e^φ - 1)` on `(a, ∞)`, where `w > 0`. If `φ` is positive beyond any point where it is
nonnegative, then `f x < L` for `x > a`. -/
theorem apply_lt_of_tendsto_atTop_of_hasDerivAt_mul_exp_sub_one (hax : a < x)
    (hfc : ContinuousOn f (Ici a))
    (hf : ∀ y, a < y → HasDerivAt f (w y * (Real.exp (φ y) - 1)) y) (hw : ∀ y, a < y → 0 < w y)
    (ha : f a ≤ L) (hlim : Tendsto f atTop (𝓝 L))
    (hφ : ∀ y z, a < y → y < z → 0 ≤ φ y → 0 < φ z) : f x < L := by
  -- `-f` has derivative `(w e^φ) (e^{-φ} - 1)`.
  refine neg_lt_neg_iff.1 (lt_apply_of_tendsto_atTop_of_hasDerivAt_mul_exp_sub_one
    (f := fun y => -f y) (w := fun y => w y * Real.exp (φ y)) (φ := fun y => -φ y) hax hfc.neg
    (fun y hy => (hf y hy).fun_neg.congr_deriv ?_)
    (fun y hy => mul_pos (hw y hy) (Real.exp_pos _)) (neg_le_neg ha) hlim.neg
    fun y z hy hyz h => neg_lt_zero.2 (hφ y z hy hyz (neg_nonpos.1 h)))
  have h : Real.exp (φ y) * Real.exp (-φ y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -w y * h

end TauCeti
