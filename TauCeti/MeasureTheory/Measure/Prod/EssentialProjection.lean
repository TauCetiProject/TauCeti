/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The essential projection of a set in a product

Let `μ` and `ν` be s-finite measures on `α` and `β`, and let `s` be a measurable set in `α × β`. The
projection of `s` to `β` need not be measurable. The *essential projection* of `s` is the set
`{y | μ {x | (x, y) ∈ s} ≠ 0}` of the points `y` over which `s` has a section of positive measure.
It is contained in the projection, it is measurable, it contains almost every point of almost every
section `{y | (x, y) ∈ s}`, and it is null exactly when `s` is.

## Main results

* `TauCeti.measurableSet_setOf_measure_prodMk_right_ne_zero`: the essential projection is
  measurable.
* `TauCeti.ae_ae_measure_prodMk_right_ne_zero`: for almost every `x`, almost every `y` with
  `(x, y) ∈ s` lies in the essential projection.
* `TauCeti.ae_measure_prodMk_left_le_measure_setOf_measure_prodMk_right_ne_zero`: almost every
  section of `s` has at most the measure of the essential projection.
* `TauCeti.measure_setOf_measure_prodMk_right_ne_zero_eq_zero_iff`: the essential projection is null
  if and only if `s` is.
-/

public section

open MeasureTheory

namespace TauCeti

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [SFinite μ]
  {s : Set (α × β)}

/-- The essential projection `{y | μ {x | (x, y) ∈ s} ≠ 0}` of a measurable set `s` is
measurable. -/
theorem measurableSet_setOf_measure_prodMk_right_ne_zero (hs : MeasurableSet s) :
    MeasurableSet {y | μ {x | (x, y) ∈ s} ≠ 0} :=
  measurable_measure_prodMk_right hs (measurableSet_singleton 0).compl

variable {ν : Measure β} [SFinite ν]

/-- The essential projection of a measurable set `s` contains almost every point of almost every
section of `s`. -/
theorem ae_ae_measure_prodMk_right_ne_zero (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, (x, y) ∈ s → μ {x' | (x', y) ∈ s} ≠ 0 := by
  have hm : MeasurableSet {z : α × β | (z.1, z.2) ∈ s → μ {x' | (x', z.2) ∈ s} ≠ 0} :=
    hs.imp (measurable_snd (measurableSet_setOf_measure_prodMk_right_ne_zero hs))
  refine (Measure.ae_ae_comm hm).2 (.of_forall fun y ↦ ?_)
  by_cases hy : μ {x | (x, y) ∈ s} = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 hy] with x hx hxs using absurd hxs hx
  · exact .of_forall fun _ _ ↦ hy

/-- Almost every section of a measurable set `s` has at most the measure of the essential projection
of `s`. -/
theorem ae_measure_prodMk_left_le_measure_setOf_measure_prodMk_right_ne_zero
    (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, ν {y | (x, y) ∈ s} ≤ ν {y | μ {x' | (x', y) ∈ s} ≠ 0} :=
  (ae_ae_measure_prodMk_right_ne_zero hs).mono fun _ hx ↦ measure_mono_ae hx

/-- The essential projection of a measurable set `s` is null if and only if `s` is null for the
product measure. -/
theorem measure_setOf_measure_prodMk_right_ne_zero_eq_zero_iff (hs : MeasurableSet s) :
    ν {y | μ {x | (x, y) ∈ s} ≠ 0} = 0 ↔ μ.prod ν s = 0 := by
  rw [Measure.prod_apply_symm hs, lintegral_eq_zero_iff (measurable_measure_prodMk_right hs)]
  exact ae_iff.symm

end TauCeti
