/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A Riccati differential inequality

A real function `φ` with `φ ^ 2 ≤ ν * φ'` on an interval `[a, b]`, for a constant `ν > 0`, cannot
start too high: `φ a * (b - a) < ν`. Indeed, if `φ a > 0` then `φ` is positive and `-1 / φ` grows
at least at the rate `1 / ν`, so that `1 / φ a ≥ 1 / φ b + (b - a) / ν`; this is the comparison
with the solutions `ν / (c - s)` of the Riccati equation `φ ^ 2 = ν * φ'`, which blow up in finite
time.

## Main results

* `mul_sub_lt_of_sq_le_mul_hasDerivAt`: if `φ` is continuous on `[a, b]`, has derivative `φ'` on
  `(a, b)` and satisfies `φ ^ 2 ≤ ν * φ'` there, with `ν > 0` and `a ≤ b`, then
  `φ a * (b - a) < ν`.
-/

public section

open Set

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
  -- `s ↦ -1 / φ s - s / ν` is nondecreasing.
  have hG : ∀ s ∈ Ioo a b, HasDerivAt (fun s ↦ -(φ s)⁻¹ - s / ν)
      (-(-φ' s / φ s ^ 2) - 1 / ν) s := fun s hs ↦
    ((hderiv s hs).fun_inv (hpos s (Ioo_subset_Icc_self hs)).ne').neg.sub
      ((hasDerivAt_id s).div_const ν)
  have hGmono : MonotoneOn (fun s ↦ -(φ s)⁻¹ - s / ν) (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      ((hcont.inv₀ fun s hs ↦ (hpos s hs).ne').neg.sub (continuous_id.div_const ν).continuousOn)
      (fun s hs ↦ ?_) fun s hs ↦ ?_
    · rw [interior_Icc] at hs
      exact (hG s hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      rw [(hG s hs).deriv, neg_div, neg_neg, sub_nonneg,
        div_le_div_iff₀ hν (pow_pos (hpos s (Ioo_subset_Icc_self hs)) 2), one_mul, mul_comm]
      exact h s hs
  have hle := hGmono (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have hb : 0 < (φ b)⁻¹ := inv_pos.2 (hpos b (right_mem_Icc.2 hab))
  have hlt : (b - a) / ν < (φ a)⁻¹ := by
    rw [sub_div]
    linarith
  exact (lt_inv_mul_iff₀ ha).1 ((div_lt_iff₀ hν).1 hlt)
