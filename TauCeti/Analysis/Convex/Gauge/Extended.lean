/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.EGauge
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.RCLike.Basic

/-!
# The extended gauge of absolutely convex sets

Mathlib's extended gauge `egauge 𝕜 s x` is the infimum of the extended norms of the scalars `c`
with `x ∈ c • s`. It is infinite when no such scalar exists, so `s` need not be absorbent. Over
`ℝ` or `ℂ` this file proves:

* `AbsConvex.egauge_add_le` and `AbsConvex.egauge_sum_le`: the extended gauge of an absolutely
  convex set is subadditive. For finite sums, which may be empty, the set must be nonempty.
* `TauCeti.egauge_unitClosedBall`: the extended gauge of the closed unit ball of a normed space is
  the extended norm.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.3.a, pp. 193–194.
-/

public section

open Metric Set
open scoped ComplexOrder ENNReal Pointwise

variable {𝕜 : Type*} [RCLike 𝕜]

namespace AbsConvex

variable {E : Type*} [AddCommGroup E] [Module 𝕜 E] {s : Set E}

/-- If `x` and `y` lie in the dilates of an absolutely convex set by `c` and `d`, then `x + y` lies
in its dilate by `‖c‖ + ‖d‖`. -/
theorem add_mem_smul (hs : AbsConvex 𝕜 s) {c d : 𝕜} {x y : E} (hx : x ∈ c • s) (hy : y ∈ d • s) :
    x + y ∈ ((‖c‖ + ‖d‖ : ℝ) : 𝕜) • s := by
  rw [hs.1.smul_congr (b := ((‖c‖ : ℝ) : 𝕜)) (by simp)] at hx
  rw [hs.1.smul_congr (b := ((‖d‖ : ℝ) : 𝕜)) (by simp)] at hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, rfl⟩ := hy
  rcases eq_or_ne (‖c‖ + ‖d‖) 0 with h0 | h0
  · obtain ⟨hc, hd⟩ := (add_eq_zero_iff_of_nonneg_left (norm_nonneg c) (norm_nonneg d)).1 h0
    exact ⟨a, ha, by simp [hc, hd]⟩
  -- The sum is the dilate of the convex combination with weights proportional to the norms.
  refine ⟨((‖c‖ / (‖c‖ + ‖d‖) : ℝ) : 𝕜) • a + ((‖d‖ / (‖c‖ + ‖d‖) : ℝ) : 𝕜) • b,
    hs.2 ha hb (RCLike.ofReal_nonneg.2 (by positivity)) (RCLike.ofReal_nonneg.2 (by positivity))
      ?_, ?_⟩
  · rw [← RCLike.ofReal_add, ← add_div, div_self h0, RCLike.ofReal_one]
  · simp only [smul_add, smul_smul, ← RCLike.ofReal_mul, mul_div_cancel₀ _ h0]

/-- The extended gauge of an absolutely convex set is subadditive. -/
theorem egauge_add_le (hs : AbsConvex 𝕜 s) (x y : E) :
    egauge 𝕜 s (x + y) ≤ egauge 𝕜 s x + egauge 𝕜 s y := by
  refine tsub_le_iff_right.1 (le_egauge_iff.2 fun c hc ↦ ?_)
  rw [tsub_le_iff_tsub_le]
  refine le_egauge_iff.2 fun d hd ↦ tsub_le_iff_left.2 ?_
  refine (egauge_le_of_mem_smul (hs.add_mem_smul hc hd)).trans_eq ?_
  rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
    ENNReal.ofReal_add (norm_nonneg c) (norm_nonneg d), ofReal_norm, ofReal_norm]

/-- The extended gauge of a finite sum with respect to a nonempty absolutely convex set is at most
the sum of the extended gauges. -/
theorem egauge_sum_le (hs : AbsConvex 𝕜 s) (hne : s.Nonempty) {ι : Type*} (t : Finset ι)
    (x : ι → E) : egauge 𝕜 s (∑ i ∈ t, x i) ≤ ∑ i ∈ t, egauge 𝕜 s (x i) :=
  Finset.le_sum_of_subadditive _ (egauge_zero_right 𝕜 hne).le hs.egauge_add_le _ _

end AbsConvex

namespace TauCeti

/-- Over `ℝ` or `ℂ`, the extended gauge of the closed unit ball of a normed space is the extended
norm. -/
@[simp]
theorem egauge_unitClosedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E) :
    egauge 𝕜 (closedBall 0 1) x = ‖x‖ₑ := by
  refine le_antisymm ?_ (le_egauge_unitClosedBall 𝕜 x)
  rcases eq_or_ne x 0 with rfl | hx
  · simp [egauge_zero_right 𝕜 (nonempty_closedBall.2 (zero_le_one' ℝ))]
  have hx' : ((‖x‖ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)
  refine (egauge_le_of_mem_smul (c := ((‖x‖ : ℝ) : 𝕜))
    ⟨((‖x‖ : ℝ) : 𝕜)⁻¹ • x, ?_, smul_inv_smul₀ hx' x⟩).trans_eq ?_
  · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
  · rw [← ofReal_norm, RCLike.norm_ofReal, abs_norm, ofReal_norm]

end TauCeti
