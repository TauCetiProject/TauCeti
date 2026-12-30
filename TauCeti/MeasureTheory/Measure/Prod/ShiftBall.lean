/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Product measure of a family of translated balls

Every section in the real variable is a ball of the same radius. Its length is independent
of the measurable translation parameter.

Averaging the mass of the balls `ball c r` over all centres `c ∈ ℝ` gives `2 r` times the total
mass, for every measure on `ℝ` (`MeasureTheory.lintegral_measure_ball`).
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

/-- The product measure of a family of real balls with a measurable shift is the common
length times the total measure of the parameter space. -/
theorem volume_prod_setOf_abs_add_sub_lt {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {f : X → ℝ} (hf : Measurable f) (a r : ℝ) :
    (volume.prod μ) {p : ℝ × X | |f p.2 + p.1 - a| < r} =
      ENNReal.ofReal (2 * r) * μ univ := by
  have hm : MeasurableSet {p : ℝ × X | |f p.2 + p.1 - a| < r} :=
    measurableSet_lt (continuous_abs.measurable.comp
      (((hf.comp measurable_snd).add measurable_fst).sub measurable_const)) measurable_const
  rw [Measure.prod_apply_symm hm]
  have he (x : X) : (fun t ↦ (t, x)) ⁻¹' {p : ℝ × X | |f p.2 + p.1 - a| < r} =
      Metric.ball (a - f x) r := by
    ext t
    simp only [mem_preimage, mem_ofPred_eq, Metric.mem_ball, Real.dist_eq]
    rw [sub_sub_eq_add_sub, add_comm t]
  simp_rw [he, Real.volume_ball]
  rw [lintegral_const]

/-- **Averaging the mass of balls over their centre.** For every measure `ρ` on `ℝ`, the masses of
the balls `ball c r`, integrated over the centre `c`, give `2 r` times the total mass of `ρ`. No
s-finiteness is assumed: if `ρ` is not finite on bounded sets, both sides are infinite. -/
theorem lintegral_measure_ball (ρ : Measure ℝ) (r : ℝ) :
    ∫⁻ c, ρ (Metric.ball c r) = ENNReal.ofReal (2 * r) * ρ univ := by
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr, ENNReal.ofReal_eq_zero.2 (by linarith : 2 * r ≤ 0)]
  by_cases hinf : ∃ n : ℤ, ρ (Ico (n • r) ((n + 1) • r)) = ∞
  · -- A cell of length `r` with infinite mass lies in the ball about each of its interior points,
    -- so both sides are infinite.
    obtain ⟨n, hn⟩ := hinf
    rw [measure_mono_top (subset_univ _) hn, ENNReal.mul_top (by simpa using hr)]
    refine top_le_iff.1 (le_trans ?_ (setLIntegral_le_lintegral (Ioo (n • r) ((n + 1) • r)) _))
    rw [setLIntegral_congr_fun measurableSet_Ioo fun c hc ↦ measure_mono_top (fun x hx ↦ by
        rw [add_smul, one_smul] at hc hx
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hc.1, hc.2, hx.1, hx.2]) hn,
      setLIntegral_const, Real.volume_Ioo, add_smul, one_smul, add_sub_cancel_left,
      ENNReal.top_mul (by simpa using hr)]
  · -- Otherwise the cells show that `ρ` is σ-finite, and Tonelli's theorem applies.
    push Not at hinf
    have : SigmaFinite ρ := Measure.sigmaFinite_of_countable
      (countable_range fun n : ℤ ↦ Ico (n • r) ((n + 1) • r))
      (forall_mem_range.2 fun n ↦ (hinf n).lt_top)
      (by simpa only [sUnion_range, zero_add] using iUnion_Ico_add_zsmul hr 0)
    have h := volume_prod_setOf_abs_add_sub_lt (μ := ρ) measurable_neg 0 r
    rw [Measure.prod_apply (measurableSet_lt (by fun_prop) measurable_const)] at h
    rw [← h]
    refine lintegral_congr fun c ↦ congrArg ρ ?_
    ext x
    simp [Real.dist_eq, abs_sub_comm x c, neg_add_eq_sub]

end MeasureTheory
