/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# Real measures of the slices of a set in a product

Let `s` be a measurable set of finite measure in a product `α × β`. The measures of its vertical
slices `Prod.mk x ⁻¹' s` form an integrable function with integral `(μ.prod ν).real s`: these are
Mathlib's `MeasureTheory.Measure.integrable_measure_prodMk_left` and
`MeasureTheory.integral_measureReal_prodMk_left`. This file records the counterparts for the
horizontal slices `(·, y) ⁻¹' s`, and the resulting Markov inequality: if the vertical slices over
the points of a set `t` have measure at least `r`, then `r * μ.real t ≤ (μ.prod ν).real s`.
These are the double-counting steps for a measurable bipartite graph `s ⊆ α × β`, whose slices are
the neighbourhoods of its vertices.

## Main statements

* `MeasureTheory.Measure.integrable_measure_prodMk_right`,
  `MeasureTheory.integral_measureReal_prodMk_right`: Cavalieri's principle for horizontal slices.
* `MeasureTheory.mul_measureReal_le_measureReal_prod`: the Markov inequality for slices.
-/

public section

open Set

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
  [SFinite μ] [SFinite ν] {s : Set (α × β)}

/-- The measures of the horizontal slices `(·, y) ⁻¹' s` of a measurable set of finite measure in a
product form an integrable function of `y`. -/
theorem Measure.integrable_measure_prodMk_right (hs : MeasurableSet s) (h2s : μ.prod ν s ≠ ⊤) :
    Integrable (fun y ↦ μ.real ((·, y) ⁻¹' s)) ν :=
  integrable_measure_prodMk_left (s := Prod.swap ⁻¹' s) (measurable_swap hs)
    (by rwa [measurePreserving_swap.measure_preimage hs.nullMeasurableSet])

/-- **Cavalieri's principle** for horizontal slices: the measures of the slices `(·, y) ⁻¹' s` of a
measurable set of finite measure in a product integrate to its measure. -/
theorem integral_measureReal_prodMk_right (hs : MeasurableSet s) (h2s : μ.prod ν s ≠ ⊤) :
    ∫ y, μ.real ((·, y) ⁻¹' s) ∂ν = (μ.prod ν).real s :=
  (integral_measureReal_prodMk_left (s := Prod.swap ⁻¹' s) (measurable_swap hs)
    (by rwa [Measure.measurePreserving_swap.measure_preimage hs.nullMeasurableSet])).trans
      (Measure.measurePreserving_swap.measureReal_preimage hs.nullMeasurableSet)

omit [SFinite μ] in
/-- **Markov's inequality for slices**: if the vertical slices of a measurable set `s` of finite
measure in a product over the points of `t` have measure at least `r`, then `s` has measure at
least `r * μ.real t`. The set `t` need not be measurable. -/
theorem mul_measureReal_le_measureReal_prod (hs : MeasurableSet s) (h2s : μ.prod ν s ≠ ⊤)
    {t : Set α} {r : ℝ} (h : ∀ x ∈ t, r ≤ ν.real (Prod.mk x ⁻¹' s)) :
    r * μ.real t ≤ (μ.prod ν).real s := by
  rcases le_or_gt r 0 with hr | hr
  · exact (mul_nonpos_of_nonpos_of_nonneg hr measureReal_nonneg).trans measureReal_nonneg
  have hi := Measure.integrable_measure_prodMk_left hs h2s
  rw [← integral_measureReal_prodMk_left hs h2s]
  exact (mul_le_mul_of_nonneg_left
    (measureReal_mono (fun x hx ↦ h x hx) (hi.measure_ge_lt_top hr).ne) hr.le).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ measureReal_nonneg) hi r)

end MeasureTheory
