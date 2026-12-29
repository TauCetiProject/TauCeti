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

If almost everywhere measurable maps `e` and `f` push measures forward to multiples of other
measures, `μ.map e = c • μ'` and `ν.map f = d • ν'` with `ν` and `ν'` s-finite, then `Prod.map e f`
pushes the product measure forward to `(c * d) • μ'.prod ν'`
(`MeasureTheory.Measure.map_prodMap_eq_smul`). If the pushforwards are only dominated by such
multiples, `μ.map e ≤ c • μ'` and `ν.map f ≤ d • ν'`, then so is the pushforward of the product,
`(μ.prod ν).map (Prod.map e f) ≤ (c * d) • μ'.prod ν'` (`AEMeasurable.map_prodMap_le_smul`).
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- If almost everywhere measurable maps `e` and `f` push `μ` and `ν` forward to `c • μ'` and
`d • ν'`, with `ν` and `ν'` s-finite, then `Prod.map e f` pushes `μ.prod ν` forward to
`(c * d) • μ'.prod ν'`. -/
theorem map_prodMap_eq_smul {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β} {μ' : Measure γ}
    {ν' : Measure δ} [SFinite ν] [SFinite ν'] {e : α → γ} {f : β → δ} (he' : AEMeasurable e μ)
    (hf' : AEMeasurable f ν) {c d : ℝ≥0∞} (he : μ.map e = c • μ') (hf : ν.map f = d • ν') :
    (μ.prod ν).map (Prod.map e f) = (c * d) • μ'.prod ν' := by
  rw [← map_prod_map_of_aemeasurable _ _ he' hf', he, hf, prod_smul_left, prod_smul_right,
    smul_smul]

/-- If almost everywhere measurable maps `e` and `f` push `μ` and `ν` forward to at most `c • μ'`
and `d • ν'`, with `ν` and `ν'` s-finite, then `Prod.map e f` pushes `μ.prod ν` forward to at most
`(c * d) • μ'.prod ν'`. -/
theorem _root_.AEMeasurable.map_prodMap_le_smul {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β}
    {μ' : Measure γ} {ν' : Measure δ} [SFinite ν] [SFinite ν'] {e : α → γ} {f : β → δ}
    (he' : AEMeasurable e μ) (hf' : AEMeasurable f ν) {c d : ℝ≥0∞} (he : μ.map e ≤ c • μ')
    (hf : ν.map f ≤ d • ν') :
    (μ.prod ν).map (Prod.map e f) ≤ (c * d) • μ'.prod ν' := by
  rw [← map_prod_map_of_aemeasurable _ _ he' hf']
  refine (prod_mono he hf).trans_eq ?_
  rw [prod_smul_left, prod_smul_right, smul_smul]

end MeasureTheory.Measure
