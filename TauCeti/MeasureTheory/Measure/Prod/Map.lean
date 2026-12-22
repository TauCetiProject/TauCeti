/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Pushing a product measure forward by a square map

If a measurable map `e` scales an s-finite measure, `μ.map e = c • μ` with `c ≠ ∞`, then its
square `Prod.map e e` scales the product measure by `c * c`
(`MeasureTheory.Measure.map_prodMap_self_eq_smul`).
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- The square of a measurable map that scales an s-finite measure `μ` by `c ≠ ∞` scales
`μ.prod μ` by `c * c`. -/
theorem map_prodMap_self_eq_smul {α : Type*} [MeasurableSpace α] {μ : Measure α} [SFinite μ]
    {e : α → α} (hem : Measurable e) {c : ℝ≥0∞} (hc : c ≠ ∞) (he : μ.map e = c • μ) :
    (μ.prod μ).map (Prod.map e e) = (c * c) • μ.prod μ := by
  have : SFinite (c • μ) := by
    lift c to NNReal using hc
    infer_instance
  rw [← map_prod_map _ _ hem hem, he, prod_smul_left, prod_smul_right, smul_smul]

end MeasureTheory.Measure
