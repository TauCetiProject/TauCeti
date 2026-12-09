/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.Gronwall.Power

/-!
# A Riccati differential inequality

A real function `φ` with `φ ^ 2 ≤ ν * φ'` on an interval `[a, b]`, for a constant `ν > 0`, cannot
start too high: `φ a * (b - a) < ν`. Indeed, if `φ a > 0` then `φ` is positive and `-1 / φ` grows
at least at the rate `1 / ν`, so that `1 / φ a ≥ 1 / φ b + (b - a) / ν`; this is the comparison
with the solutions `ν / (c - s)` of the Riccati equation `φ ^ 2 = ν * φ'`, which blow up in finite
time.

## Main results

* `TauCeti.mul_sub_lt_of_sq_le_mul_hasDerivAt`: if `φ` is continuous on `[a, b]`, has
  derivative `φ'` on `(a, b)` and satisfies `φ ^ 2 ≤ ν * φ'` there, with `ν > 0` and `a ≤ b`, then
  `φ a * (b - a) < ν`.
-/

public section

open Set

namespace TauCeti

/-- **A Riccati differential inequality.** Let `φ` be continuous on `[a, b]`, with derivative
`φ' s` at every `s ∈ (a, b)`, and suppose `φ s ^ 2 ≤ ν * φ' s` on `(a, b)` for a constant
`ν > 0`. Then `φ a * (b - a) < ν`. -/
theorem mul_sub_lt_of_sq_le_mul_hasDerivAt {φ φ' : ℝ → ℝ} {a b ν : ℝ} (hab : a ≤ b)
    (hν : 0 < ν) (hcont : ContinuousOn φ (Icc a b))
    (hderiv : ∀ s ∈ Ioo a b, HasDerivAt φ (φ' s) s) (h : ∀ s ∈ Ioo a b, φ s ^ 2 ≤ ν * φ' s) :
    φ a * (b - a) < ν := by
  rcases le_or_gt (φ a) 0 with ha | ha
  · exact (mul_nonpos_of_nonpos_of_nonneg ha (sub_nonneg.2 hab)).trans_lt hν
  -- `φ` is nondecreasing, hence positive on `[a, b]`.
  have hmono : MonotoneOn φ (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont (fun s hs ↦ ?_) fun s hs ↦ ?_
    · rw [interior_Icc] at hs
      exact (hderiv s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hderiv s hs).deriv]
      exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h s hs)) hν
  have hpos : ∀ s ∈ Icc a b, 0 < φ s := fun s hs ↦
    ha.trans_le (hmono (left_mem_Icc.2 hab) hs hs.1)
  -- Apply Bihari's power inequality to the time-reversed function, with exponent `2`.
  have hrev : ∀ s ∈ Icc a b, a + b - s ∈ Icc a b := fun s hs ↦ by
    constructor <;> linarith [hs.1, hs.2]
  have hrev' : ∀ s ∈ Ioo a b, a + b - s ∈ Ioo a b := fun s hs ↦ by
    constructor <;> linarith [hs.1, hs.2]
  have hle := rpow_one_sub_div_sub_le_of_deriv_le_mul_rpow
    (y := fun s ↦ φ (a + b - s)) (y' := fun s ↦ -φ' (a + b - s))
    (p := 2) (C := -ν⁻¹) hab (by norm_num)
    (hcont.comp (continuous_const.sub continuous_id).continuousOn hrev)
    (fun s hs ↦ hpos _ (hrev s hs))
    (fun s hs ↦ by
      simpa only [Function.comp_def, mul_neg_one] using ((hderiv _ (hrev' s hs)).comp s
        ((hasDerivAt_id s).const_sub (a + b))).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [Real.rpow_two, neg_mul, neg_le_neg_iff, inv_mul_eq_div, div_le_iff₀ hν]
      simpa [mul_comm] using h _ (hrev' s hs))
  norm_num [Real.rpow_neg_one] at hle
  have hb : 0 < (φ b)⁻¹ := inv_pos.2 (hpos b (right_mem_Icc.2 hab))
  have hlt : (b - a) / ν < (φ a)⁻¹ := by
    rw [div_eq_mul_inv]
    linarith
  exact (lt_inv_mul_iff₀ ha).1 ((div_lt_iff₀ hν).1 hlt)

end TauCeti
