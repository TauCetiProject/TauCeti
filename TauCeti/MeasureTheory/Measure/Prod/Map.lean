/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Product measures, pushforwards and scalar multiples

If almost everywhere measurable maps `e` and `f` push measures forward to multiples of other
measures, `μ.map e = c • μ'` and `ν.map f = d • ν'` with `ν` and `ν'` s-finite, then `Prod.map e f`
pushes the product measure forward to `(c * d) • μ'.prod ν'`
(`MeasureTheory.Measure.map_prodMap_eq_smul`). If the pushforwards are only dominated by such
multiples, `μ.map e ≤ c • μ'` and `ν.map f ≤ d • ν'` with `ν'` s-finite, then so is the pushforward
of the product, `(μ.prod ν).map (Prod.map e f) ≤ (c * d) • μ'.prod ν'`
(`AEMeasurable.map_prodMap_le_smul`).

A probability measure that is a multiple of a product measure is the product of its two marginals
(`MeasureTheory.Measure.eq_prod_map_fst_map_snd_of_eq_smul_prod`).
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
and `d • ν'`, with `ν'` s-finite, then `Prod.map e f` pushes `μ.prod ν` forward to at most
`(c * d) • μ'.prod ν'`. If `ν` is not s-finite, its product with `μ` is `0` by convention. -/
theorem _root_.AEMeasurable.map_prodMap_le_smul {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {ν : Measure β}
    {μ' : Measure γ} {ν' : Measure δ} [SFinite ν'] {e : α → γ} {f : β → δ}
    (he' : AEMeasurable e μ) (hf' : AEMeasurable f ν) {c d : ℝ≥0∞} (he : μ.map e ≤ c • μ')
    (hf : ν.map f ≤ d • ν') :
    (μ.prod ν).map (Prod.map e f) ≤ (c * d) • μ'.prod ν' := by
  by_cases hν : SFinite ν
  swap
  · rw [prod_eq_zero_of_not_sfinite hν, Measure.map_zero]
    exact Measure.zero_le _
  rw [← map_prod_map_of_aemeasurable _ _ he' hf']
  refine (prod_mono he hf).trans_eq ?_
  rw [prod_smul_left, prod_smul_right, smul_smul]

/-- A probability measure that is a multiple of a product measure is the product of its two
marginals. -/
theorem eq_prod_map_fst_map_snd_of_eq_smul_prod {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {ρ : Measure (α × β)} [IsProbabilityMeasure ρ] {μ : Measure α}
    {ν : Measure β} [SFinite ν] {c : ℝ≥0∞} (h : ρ = c • μ.prod ν) :
    ρ = (ρ.map Prod.fst).prod (ρ.map Prod.snd) := by
  have h1 : c * (μ Set.univ * ν Set.univ) = 1 := by
    rw [← prod_prod, Set.univ_prod_univ, ← smul_eq_mul, ← smul_apply, ← h, measure_univ]
  rw [h, Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_smul _
    measurable_snd.aemeasurable, map_fst_prod, map_snd_prod, smul_smul, smul_smul, prod_smul_left,
    prod_smul_right, smul_smul]
  congr 1
  exact (mul_one c).symm.trans (by rw [← h1]; ring)

end MeasureTheory.Measure
