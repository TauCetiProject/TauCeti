/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Comparing radial integrals through the measures of balls

Let `μ` and `ν` be measures on a pseudometric space, `x` a point and `s` a real number with
`ν (B_t(x)) ≤ μ (B_t(x))` for every radius `0 < t < s`. Then the comparison passes to every
radial profile `y ↦ ψ (dist y x)` that is non-increasing, of class `C¹` and vanishes from `s` on:
`∫ ψ (dist y x) dν ≤ ∫ ψ (dist y x) dμ`
(`TauCeti.lintegral_ofReal_comp_dist_le_of_measure_ball_le`).

The proof writes `ψ (dist y x)` as the integral of `-ψ'(s - t)` over `0 < t < s - dist y x`, so
that the layer-cake formula expresses both integrals as averages of the measures of the balls
`B_{s - t}(x)` against the same nonnegative weight.

This is how a bound `‖δV‖(B_t(x)) ≤ Λ ‖V‖(B_t(x))` on the first variation of a varifold, assumed
only for balls about `x`, controls the first variation of the smooth radial cut-off fields of the
monotonicity formula.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §17 and §40.
-/

public section

open MeasureTheory Set Metric
open scoped ENNReal

namespace TauCeti

/-- **Comparison of radial integrals through balls.** If `ν (B_t(x)) ≤ μ (B_t(x))` for every
`0 < t < s`, then `∫ ψ (dist y x) dν ≤ ∫ ψ (dist y x) dμ` for every non-increasing `C¹` profile
`ψ` vanishing on `[s, ∞)`. -/
theorem lintegral_ofReal_comp_dist_le_of_measure_ball_le {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ ν : Measure α} {x : α} {s : ℝ} {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) (hψa : Antitone ψ) (hψs : ∀ t, s ≤ t → ψ t = 0)
    (h : ∀ t ∈ Ioo 0 s, ν (ball x t) ≤ μ (ball x t)) :
    ∫⁻ y, ENNReal.ofReal (ψ (dist y x)) ∂ν ≤ ∫⁻ y, ENNReal.ofReal (ψ (dist y x)) ∂μ := by
  -- `ψ (dist y x)` is the integral of `g t = -ψ'(s - t)` over `0 < t < max (s - dist y x) 0`.
  set g : ℝ → ℝ := fun t ↦ -deriv ψ (s - t)
  set f : α → ℝ := fun y ↦ max (s - dist y x) 0
  have hg : Continuous g :=
    ((hψ.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)).neg
  have hg0 (t : ℝ) : 0 ≤ g t := neg_nonneg.2 hψa.deriv_nonpos
  have hf : Measurable f :=
    ((continuous_const.sub (continuous_id.dist continuous_const)).max continuous_const).measurable
  have hfg (y : α) : ∫ t in 0..f y, g t = ψ (dist y x) := by
    have hd (t : ℝ) : HasDerivAt (fun t ↦ ψ (s - t)) (g t) t := by
      simpa [g, Function.comp_def] using ((hψ.differentiable one_ne_zero) (s - t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_sub s)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (hg.intervalIntegrable _ _), sub_zero, hψs s le_rfl, sub_zero]
    dsimp only [f]
    rcases le_total (dist y x) s with hy | hy
    · rw [max_eq_left (sub_nonneg.2 hy), sub_sub_cancel]
    · rw [max_eq_right (sub_nonpos.2 hy), sub_zero, hψs s le_rfl, hψs _ hy]
  have hset {t : ℝ} (ht : 0 < t) : {y | t < f y} = ball x (s - t) := by
    ext y
    simp only [f, mem_ofPred_eq, lt_max_iff, ht.not_gt, or_false, mem_ball]
    constructor <;> intro <;> linarith
  -- The layer-cake formula in terms of the balls `B_{s - t}(x)`.
  have layer (m : Measure α) : ∫⁻ y, ENNReal.ofReal (ψ (dist y x)) ∂m =
      ∫⁻ t in Ioi 0, m (ball x (s - t)) * ENNReal.ofReal (g t) := by
    simp_rw [← hfg]
    rw [lintegral_comp_eq_lintegral_meas_lt_mul (f := f) m (ae_of_all _ fun y ↦ le_max_right _ _)
      hf.aemeasurable (fun t _ ↦ hg.intervalIntegrable _ _) (ae_of_all _ fun t ↦ hg0 t)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [hset ht]
  rw [layer, layer]
  refine setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_
  gcongr ?_ * _
  rcases lt_or_ge t s with hts | hts
  · exact h _ ⟨sub_pos.2 hts, sub_lt_self s ht⟩
  · simp [ball_eq_empty.2 (sub_nonpos.2 hts)]

end TauCeti
