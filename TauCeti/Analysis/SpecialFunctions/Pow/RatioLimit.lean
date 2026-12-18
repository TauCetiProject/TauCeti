/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Limits of a power law in the ratio of two radii

A decay estimate `E(r) ≤ C (r / b)^α`, with `0 < α`, for a quantity on a ball of radius `r`
compared with a ball of radius `b ≥ r`, is used in two limits.

* Letting the outer radius `b` tend to infinity: if `x ≤ C (r / b)^α` for every `b ≥ r`, then
  `x ≤ 0` (`Real.nonpos_of_forall_le_mul_div_rpow`). This is how a Liouville theorem shows that a
  finite-energy solution has no energy on a ball.
* Letting the inner radius `r` tend to zero: for every `δ > 0` some `r ∈ (0, b]` has
  `C (r / b)^α < δ` (`Real.exists_mem_Ioc_mul_div_rpow_lt`). This is how energy is shown not to
  concentrate at a point.
-/

public section

open Filter Topology

namespace Real

/-- If `x ≤ C (r / b)^α` for every outer radius `b ≥ r`, where `0 ≤ r` and `0 < α`, then
`x ≤ 0`: the right-hand side `C r^α b^(-α)` tends to zero as `b → ∞`. -/
theorem nonpos_of_forall_le_mul_div_rpow {x C r α : ℝ} (hr : 0 ≤ r) (hα : 0 < α)
    (h : ∀ b, r ≤ b → x ≤ C * (r / b) ^ α) : x ≤ 0 := by
  have hlim : Tendsto (fun b : ℝ ↦ C * (r / b) ^ α) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop hα).const_mul (r ^ α)).const_mul C
    rw [mul_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [Real.div_rpow hr hb.le, Real.rpow_neg hb.le, div_eq_mul_inv]
  exact ge_of_tendsto hlim (by filter_upwards [eventually_ge_atTop r] with b hb using h b hb)

/-- For an outer radius `b > 0`, an exponent `α > 0` and a threshold `δ > 0`, some inner radius
`r ∈ (0, b]` has `C (r / b)^α < δ`: the left-hand side tends to zero as `r → 0⁺`. -/
theorem exists_mem_Ioc_mul_div_rpow_lt (C : ℝ) {b α δ : ℝ} (hb : 0 < b) (hα : 0 < α)
    (hδ : 0 < δ) : ∃ r ∈ Set.Ioc 0 b, C * (r / b) ^ α < δ := by
  have hlim : Tendsto (fun r : ℝ ↦ C * (r / b) ^ α) (𝓝[>] 0) (𝓝 0) := by
    have h : ContinuousAt (fun r : ℝ ↦ C * (r / b) ^ α) 0 :=
      continuousAt_const.mul ((continuousAt_id.div_const _).rpow_const (Or.inr hα.le))
    simpa [Real.zero_rpow hα.ne'] using h.tendsto.mono_left nhdsWithin_le_nhds
  obtain ⟨r, hrδ, hr⟩ := ((hlim.eventually (gt_mem_nhds hδ)).and (Ioc_mem_nhdsGT hb)).exists
  exact ⟨r, hr, hrδ⟩

end Real
