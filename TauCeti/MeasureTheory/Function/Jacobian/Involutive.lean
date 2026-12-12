/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Change of variables along a differentiable involution

A differentiable involution `f` of a finite-dimensional real normed space maps an additive Haar
measure `μ` to the measure with density `|det f'|` with respect to `μ`, where `f'` is the
derivative of `f` (`Differentiable.map_eq_withDensity_abs_det_fderiv_of_involutive`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → E}

/-- **Change of variables along a differentiable involution.** A differentiable involution `f`
maps an additive Haar measure `μ` to the measure with density `|det f'|` with respect to `μ`. -/
theorem _root_.Differentiable.map_eq_withDensity_abs_det_fderiv_of_involutive
    (hf : Differentiable ℝ f) (hff : Function.Involutive f) :
    μ.map f = μ.withDensity fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det| := by
  set j : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |(fderiv ℝ f x).det|
  -- The change of variables formula says that `f` maps `μ.withDensity j` to `μ`.
  have h : (μ.withDensity j).map f = μ := by
    simpa using hf.map_withDensity_eq_withDensity μ hff.bijective (p := j) (q := 1)
      fun x ↦ by simp [j]
  have hm : Measurable f := hf.continuous.measurable
  -- Apply `f` once more.
  calc μ.map f = ((μ.withDensity j).map f).map f := by rw [h]
    _ = μ.withDensity j := by rw [Measure.map_map hm hm, hff.comp_self, Measure.map_id]

end MeasureTheory
