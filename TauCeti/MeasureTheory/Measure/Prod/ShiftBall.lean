/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Product measure of a family of translated balls

Every section in the real variable is a ball of the same radius. Its length is independent
of the measurable translation parameter.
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

end MeasureTheory
