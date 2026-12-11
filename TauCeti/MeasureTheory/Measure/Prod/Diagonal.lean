/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Prod

/-!
# Off-diagonal pairs under a product of measures without atoms

When the second factor `ν` gives no mass to points, almost every pair `z` drawn from `μ.prod ν`
has distinct coordinates `z.1 ≠ z.2`
(`MeasureTheory.Measure.ae_fst_ne_snd_of_nullSingletonClass`). This is the almost-everywhere
form of `MeasureTheory.Measure.prod_graph_eq_zero` for the identity map. Neither factor needs to be
s-finite.

## Main results

* `MeasureTheory.Measure.ae_fst_ne_snd_of_nullSingletonClass`: pairs off the diagonal have full
  measure for `μ.prod ν` when `ν` has no atoms.
-/

public section

namespace MeasureTheory.Measure

/-- Almost every pair is off the diagonal for a product measure whose second factor gives no mass
to points. No sigma-finiteness assumption is needed. -/
theorem ae_fst_ne_snd_of_nullSingletonClass {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    {μ ν : Measure α} [NullSingletonClass ν] : ∀ᵐ z ∂μ.prod ν, z.1 ≠ z.2 :=
  (measure_eq_zero_iff_ae_notMem.mp (prod_graph_eq_zero (μ := μ) (ν := ν) measurable_id)).mono
    fun _ hz h ↦ hz h.symm

end MeasureTheory.Measure
