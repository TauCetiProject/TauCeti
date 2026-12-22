/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.IsBounded

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Bounded weights of quadrature rules

A family of quadrature rules, indexed along a filter `l`, with weights `w n i` at the nodes
`i : κ n`, has bounded absolute weight sums `∑ i, |w n i|` as soon as the weights are eventually
nonnegative and the weighted sums `∑ i, w n i * g n i` are eventually bounded above for some
values `g n i` eventually bounded below by a positive constant. Typically `g n i = 1`, or the
values at the nodes of a function on which the rules converge.

This module has no measure-theoretic imports, so the bound is available wherever quadrature
weights are compared, without importing integration theory.

## Main results

* `TauCeti.isBoundedUnder_sum_abs_of_nonneg_of_isBoundedUnder`: eventually nonnegative weights
  have bounded sums `∑ i, |w n i|` when their weighted sums are bounded above for values bounded
  below by a positive constant.
-/

public section

open Filter

namespace TauCeti

/-- If the weights `w n i` are eventually nonnegative and the sums `∑ i, w n i * g n i` are
eventually bounded above, for values `g n i` that are eventually bounded below by a constant
`c > 0`, then the sums `∑ i, |w n i|` are bounded. -/
theorem isBoundedUnder_sum_abs_of_nonneg_of_isBoundedUnder {ι : Type*} {l : Filter ι}
    {κ : ι → Type*} [∀ n, Fintype (κ n)] {w : ∀ n, κ n → ℝ} (hw : ∀ᶠ n in l, ∀ i, 0 ≤ w n i)
    {g : ∀ n, κ n → ℝ} {c : ℝ} (hc : 0 < c) (hg : ∀ᶠ n in l, ∀ i, c ≤ g n i)
    (h : IsBoundedUnder (· ≤ ·) l fun n ↦ ∑ i, w n i * g n i) :
    IsBoundedUnder (· ≤ ·) l fun n ↦ ∑ i, |w n i| := by
  obtain ⟨B, hB⟩ := h.eventually_le
  refine isBoundedUnder_of_eventually_le (a := c⁻¹ * B) ?_
  filter_upwards [hw, hg, hB] with n hwn hgn hBn
  rw [le_inv_mul_iff₀ hc, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ ↦ ?_).trans hBn
  rw [abs_of_nonneg (hwn i), mul_comm]
  exact mul_le_mul_of_nonneg_left (hgn i) (hwn i)

end TauCeti
