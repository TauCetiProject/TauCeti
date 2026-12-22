/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Pushing a product measure forward by a product of scaling maps

If measurable maps `e` and `f` scale measures, `μ.map e = c • μ` and `ν.map f = d • ν` with `ν`
s-finite, then `Prod.map e f` scales the product measure by `c * d`
(`MeasureTheory.Measure.map_prodMap_eq_smul`).
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- If measurable maps `e` and `f` scale measures `μ` and `ν` by `c` and `d`, with `ν`
s-finite, then `Prod.map e f` scales `μ.prod ν` by `c * d`. -/
theorem map_prodMap_eq_smul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {e : α → α} {f : β → β}
    (he' : Measurable e) (hf' : Measurable f) {c d : ℝ≥0∞} (he : μ.map e = c • μ)
    (hf : ν.map f = d • ν) :
    (μ.prod ν).map (Prod.map e f) = (c * d) • μ.prod ν := by
  rw [← map_prod_map _ _ he' hf', he, hf, prod_smul_left, prod_smul_right, smul_smul]

end MeasureTheory.Measure
