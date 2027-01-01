/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm

/-!
# Comparing `Lᵖ` seminorms through the integrals `∫ ‖·‖ ^ p`

For `0 < p < ∞` and `f ∈ Lᵖ`, the seminorm `‖f‖ₚ` is the `p`-th root of the Bochner integral
`∫ ‖f‖ ^ p` (Mathlib's `MeasureTheory.MemLp.eLpNorm_eq_integral_rpow_norm`). Hence an inequality
between two such integrals gives the inequality between the seminorms
(`MeasureTheory.MemLp.eLpNorm_le_eLpNorm_of_integral_rpow_norm_le`). The two functions may live on
different measure spaces and take values in different seminormed groups, as in the comparison of the
moments of two random variables. The form for lower integrals is
`TauCeti.eLpNorm_le_eLpNorm_of_lintegral_rpow_le`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- **Comparison of `Lᵖ` seminorms through the `p`-th moments.** If `f ∈ Lᵖ(μ)`, `p < ∞` and
`∫ ‖f‖ ^ p ∂μ ≤ ∫ ‖g‖ ^ p ∂ν`, then `‖f‖ₚ ≤ ‖g‖ₚ`. Nothing is assumed of `g`: if it is not in
`Lᵖ(ν)`, the right-hand side is infinite for `p ≠ 0`, and for `p = 0` the left-hand side
vanishes. -/
theorem MemLp.eLpNorm_le_eLpNorm_of_integral_rpow_norm_le {α β E F : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β}
    [SeminormedAddGroup E] [SeminormedAddGroup F] {f : α → E} {g : β → F} {p : ℝ≥0∞}
    (hf : MemLp f p μ) (hp : p ≠ ∞)
    (h : ∫ x, ‖f x‖ ^ p.toReal ∂μ ≤ ∫ x, ‖g x‖ ^ p.toReal ∂ν) :
    eLpNorm f p μ ≤ eLpNorm g p ν := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [eLpNorm_exponent_zero hf.aestronglyMeasurable]
    exact zero_le
  by_cases hg : MemLp g p ν
  · -- Mathlib's integral formula needs values in a normed group, so apply it to `‖f‖` and `‖g‖`.
    have hf' := eLpNorm_norm_of_seminormedAddGroup (p := p) f hf.aestronglyMeasurable
    have hg' := eLpNorm_norm_of_seminormedAddGroup (p := p) g hg.aestronglyMeasurable
    rw [memLp_iff_eLpNorm_of_ne_zero hp₀, ← hf', ← memLp_iff_eLpNorm_of_ne_zero hp₀] at hf
    rw [memLp_iff_eLpNorm_of_ne_zero hp₀, ← hg', ← memLp_iff_eLpNorm_of_ne_zero hp₀] at hg
    rw [← hf', ← hg', hf.eLpNorm_eq_integral_rpow_norm hp₀ hp,
      hg.eLpNorm_eq_integral_rpow_norm hp₀ hp]
    simp only [Real.norm_eq_abs, abs_norm]
    gcongr
  · rw [memLp_iff_eLpNorm_of_ne_zero hp₀, not_lt_top_iff] at hg
    exact hg ▸ le_top

end MeasureTheory
