/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Measure.GiryMonad
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# Joint measurability of restrictions to sublevel sets

Restricting a measure to a fixed measurable set is measurable in the measure
(`MeasureTheory.Measure.measurable_restrict`). This file lets the set vary with a parameter: for a
measurable map `g : X → ℝ≥0`, the restriction of `μ` to the strict sublevel set `{x | g x < t}`
is jointly measurable in the level `t` and the measure `μ`, for the evaluation σ-algebra on
measures. The measures need not be s-finite.

A typical use is the strict past `μ.restrict (Iio t ×ˢ univ)` of a measure on a product
`ℝ≥0 × E` of times and marks, as a function of the time `t`.

## Main results

* `MeasureTheory.Measure.measurable_restrict_preimage_Iio`: `(t, μ) ↦ μ.restrict (g ⁻¹' Iio t)`
  is measurable.
-/

public section

open Set TopologicalSpace
open scoped NNReal

namespace MeasureTheory.Measure

/-- For a measurable map `g : X → ℝ≥0`, the restriction of a measure `μ` to the strict sublevel
set `g ⁻¹' Iio t` is jointly measurable in `(t, μ)`, for the evaluation σ-algebra on measures.
The measures need not be s-finite. -/
theorem measurable_restrict_preimage_Iio {X : Type*} [MeasurableSpace X] {g : X → ℝ≥0}
    (hg : Measurable g) :
    Measurable fun p : ℝ≥0 × Measure X ↦ p.2.restrict (g ⁻¹' Iio p.1) := by
  obtain ⟨D, hDc, hD⟩ := exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  refine measurable_of_measurable_coe _ fun S hS ↦ ?_
  -- The strict sublevel set at `t` is the union of those at the levels `q ∈ D` below `t`.
  have hU (t : ℝ≥0) : S ∩ g ⁻¹' Iio t = ⋃ q ∈ {q : D | (q : ℝ≥0) < t}, S ∩ g ⁻¹' Iio (q : ℝ≥0) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine ⟨fun ⟨hx, hxt⟩ ↦ ?_, fun ⟨q, hqt, hx, hxq⟩ ↦ ⟨hx, hxq.trans hqt⟩⟩
    obtain ⟨q, hqD, hq⟩ := hD.exists_between hxt
    exact ⟨⟨q, hqD⟩, hq.2, hx, hq.1⟩
  have heq : (fun p : ℝ≥0 × Measure X ↦ p.2.restrict (g ⁻¹' Iio p.1) S) =
      fun p ↦ p.2 (⋃ q ∈ {q : D | (q : ℝ≥0) < p.1}, S ∩ g ⁻¹' Iio (q : ℝ≥0)) :=
    funext fun p ↦ by rw [restrict_apply hS, hU]
  rw [heq]
  exact measurable_snd.measure_biUnion_of_countable (fun _ ↦ hS.inter (hg measurableSet_Iio))
    fun _ ↦ measurable_fst measurableSet_Ioi

end MeasureTheory.Measure
