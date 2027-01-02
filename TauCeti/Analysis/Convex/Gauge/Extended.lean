/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.EGauge
public import Mathlib.Analysis.LocallyConvex.AbsConvex
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Convex.AbsConvex

/-!
# The extended gauge of absolutely convex sets

Mathlib's extended gauge `egauge 𝕜 s x` is the infimum of the extended norms of the scalars `c`
with `x ∈ c • s`. It is infinite when no such scalar exists, so `s` need not be absorbent. This file
proves:

* `AbsConvex.egauge_add_le` and `AbsConvex.egauge_sum_le`: over `ℝ` or `ℂ`, the extended gauge of an
  absolutely convex set is subadditive. For finite sums, which may be empty, the set must be
  nonempty.
* `Seminorm.egauge_unitClosedBall`: over a densely normed field, such as `ℚ`, `ℝ` or `ℂ`, the
  extended gauge of the closed unit ball of a seminorm is the seminorm. For the norm of a seminormed
  space this is `TauCeti.egauge_unitClosedBall`.
* `TauCeti.eNorm_le_mul_egauge`: if `s` lies in the closed ball of radius `r ≠ 0`, then the
  extended norm is at most `r` times the extended gauge of `s`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §8.3.a, pp. 193–194.
-/

public section

open Metric Set
open scoped ComplexOrder ENNReal NNReal Pointwise

namespace AbsConvex

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] {s : Set E}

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

/-- Over a densely normed field, the extended gauge of the closed unit ball of a seminorm is the
seminorm. -/
@[simp]
theorem Seminorm.egauge_unitClosedBall {𝕜 E : Type*} [DenselyNormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] (p : Seminorm 𝕜 E) (x : E) :
    egauge 𝕜 (p.closedBall 0 1) x = (p x).toNNReal := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
    (p.le_egauge_unitClosedBall x)
  -- A dilate by a scalar of norm between `p x` and `p x + ε` contains `x`, also when `p x = 0`.
  obtain ⟨c, hxc, hc⟩ :=
    NormedField.exists_lt_nnNorm_lt 𝕜 (lt_add_of_pos_right (p x).toNNReal hε)
  have hxc' : p x < ‖c‖ := by
    simpa only [coe_nnNorm] using (Real.toNNReal_lt_iff_lt_coe (apply_nonneg p x)).1 hxc
  refine (egauge_le_of_mem_smul (c := c) ?_).trans ?_
  · rw [Seminorm.smul_closedBall_zero ((apply_nonneg p x).trans_lt hxc'), mul_one,
      Seminorm.mem_closedBall_zero]
    exact hxc'.le
  · rw [eNorm_eq_nnNorm]
    exact_mod_cast hc.le

namespace TauCeti

/-- If `s` lies in the closed ball of radius `r ≠ 0`, then the extended norm is at most `r` times
the extended gauge of `s`. -/
theorem eNorm_le_mul_egauge {𝕜 E : Type*} [SeminormedAddGroup 𝕜] [SeminormedAddGroup E]
    [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] {s : Set E} {r : ℝ≥0} (hr : r ≠ 0)
    (hs : s ⊆ closedBall 0 r) (x : E) : ‖x‖ₑ ≤ r * egauge 𝕜 s x := by
  rw [← ENNReal.div_le_iff' (by simpa using hr) ENNReal.coe_ne_top, le_egauge_iff]
  rintro c ⟨y, hy, rfl⟩
  have hyr : ‖y‖ₑ ≤ r := by
    simpa [eNorm_eq_nnNorm, ← NNReal.coe_le_coe] using hs hy
  exact ENNReal.div_le_of_le_mul (eNorm_smul_le.trans (by gcongr))

/-- Over a densely normed field, the extended gauge of the closed unit ball of a seminormed space is
the extended norm. -/
@[simp]
theorem egauge_unitClosedBall {𝕜 E : Type*} [DenselyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] (x : E) : egauge 𝕜 (closedBall 0 1) x = ‖x‖ₑ := by
  simpa [eNorm_eq_nnNorm] using (normSeminorm 𝕜 E).egauge_unitClosedBall x

end TauCeti
