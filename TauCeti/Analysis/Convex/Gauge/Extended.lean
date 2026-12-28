/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.EGauge
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import TauCeti.Analysis.Convex.AbsConvex

/-!
# The extended gauge of absolutely convex sets

Mathlib's extended gauge `egauge 𝕜 s x` is the infimum of the extended norms of the scalars `c`
with `x ∈ c • s`. It is infinite when no such scalar exists, so `s` need not be absorbent. Over
`ℝ` or `ℂ` this file proves:

* `AbsConvex.egauge_add_le` and `AbsConvex.egauge_sum_le`: the extended gauge of an absolutely
  convex set is subadditive. For finite sums, which may be empty, the set must be nonempty.
* `TauCeti.egauge_unitClosedBall`: the extended gauge of the closed unit ball of a seminormed space
  is the extended norm.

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

/-- Over `ℝ` or `ℂ`, the extended gauge of the closed unit ball of a seminormed space is the
extended norm. -/
@[simp]
theorem egauge_unitClosedBall {E : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (x : E) :
    egauge 𝕜 (closedBall 0 1) x = ‖x‖ₑ := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (le_egauge_unitClosedBall 𝕜 x)
  -- The dilate by `‖x‖ + ε` contains `x`, also when `‖x‖ = 0`.
  have h : 0 < ‖x‖ + ε := by positivity
  refine (egauge_le_of_mem_smul (c := ((‖x‖ + ε : ℝ) : 𝕜)) ?_).trans_eq ?_
  · rw [smul_closedBall' (RCLike.ofReal_ne_zero.2 h.ne'), smul_zero, mul_one,
      mem_closedBall_zero_iff, RCLike.norm_ofReal, abs_of_pos h]
    exact le_add_of_nonneg_right ε.coe_nonneg
  · rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_pos h,
      ENNReal.ofReal_add (norm_nonneg x) ε.coe_nonneg, ofReal_norm, ENNReal.ofReal_coe_nnreal]

end TauCeti
