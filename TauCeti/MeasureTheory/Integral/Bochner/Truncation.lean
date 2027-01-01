/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Integrability of bounded truncations

Clipping a real function to `[-1, 1]` and truncating its square at `1` give integrable
functions for any almost everywhere measurable input on a finite measure space.
-/

public section

open MeasureTheory

namespace TauCeti

/-- An almost everywhere measurable function clipped to `[-1, 1]` is integrable against a
finite measure. -/
theorem integrable_clipUnit_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ) :
    Integrable (fun x ↦ clipUnit (f x)) μ :=
  Integrable.of_bound
    (continuous_clipUnit.measurable.comp_aemeasurable hf).aestronglyMeasurable 1 <|
    .of_forall fun x ↦ by
      simpa [Real.norm_eq_abs] using abs_le.2 (clipUnit_mem_Icc (f x))

/-- Clipping to `[-1, 1]` is integrable against a finite measure. -/
theorem integrable_clipUnit {μ : Measure ℝ} [IsFiniteMeasure μ] :
    Integrable clipUnit μ :=
  integrable_clipUnit_comp aemeasurable_id

/-- Clipping the translate `y - c` to `[-1, 1]` is integrable against a finite measure. -/
theorem integrable_clipUnit_sub_const {μ : Measure ℝ} [IsFiniteMeasure μ] (c : ℝ) :
    Integrable (fun y : ℝ ↦ clipUnit (y - c)) μ :=
  integrable_clipUnit_comp (by fun_prop)

/-- The square of an almost everywhere measurable real function truncated at `1` is integrable
against a finite measure. -/
theorem integrable_min_one_sq_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ) :
    Integrable (fun x ↦ min 1 (f x ^ 2)) μ := by
  have hc : Continuous (fun y : ℝ ↦ min 1 (y ^ 2)) := by fun_prop
  refine Integrable.of_bound (hc.measurable.comp_aemeasurable hf).aestronglyMeasurable 1
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  exact min_le_left _ _

/-- The bounded squared distance to a point is integrable against a finite measure. -/
theorem integrable_min_one_sq_sub {μ : Measure ℝ} [IsFiniteMeasure μ] (c : ℝ) :
    Integrable (fun x : ℝ ↦ min 1 ((x - c) ^ 2)) μ :=
  integrable_min_one_sq_comp (by fun_prop)

/-- The bounded squared difference of two samples is integrable against a product of finite
measures. -/
theorem integrable_prod_min_one_sq_sub {μ ν : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] :
    Integrable (fun p : ℝ × ℝ ↦ min 1 ((p.1 - p.2) ^ 2)) (μ.prod ν) :=
  integrable_min_one_sq_comp (by fun_prop)

end TauCeti
