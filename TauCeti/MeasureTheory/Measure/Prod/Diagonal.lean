/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import TauCeti.MeasureTheory.Measure.Prod

/-!
# The diagonal is null for an atomless factor

If the second factor `ν` of a product measure `μ.prod ν` gives no mass to points, then almost
every pair has distinct coordinates (`MeasureTheory.Measure.ae_fst_ne_snd_prod`). This is the
diagonal case of `MeasureTheory.Measure.prod_graph_eq_zero`; no sigma-finiteness is needed. The
same holds for products of probability measures
(`MeasureTheory.ProbabilityMeasure.ae_fst_ne_snd_prod`).
-/

public section

namespace MeasureTheory.Measure

/-- **The diagonal is null.** Under a product measure whose second factor gives no mass to
points, almost every pair has distinct coordinates. No sigma-finiteness assumption is needed. -/
theorem ae_fst_ne_snd_prod {α : Type*} [MeasurableSpace α] [MeasurableEq α] (μ ν : Measure α)
    [NullSingletonClass ν] : ∀ᵐ z ∂μ.prod ν, z.1 ≠ z.2 :=
  (measure_eq_zero_iff_ae_notMem.1 (prod_graph_eq_zero (μ := μ) (ν := ν) measurable_id)).mono
    fun _ hz h ↦ hz h.symm

end MeasureTheory.Measure

namespace MeasureTheory.ProbabilityMeasure

/-- **The diagonal is null** for a product of probability measures whose second factor gives no
mass to points. -/
theorem ae_fst_ne_snd_prod {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (μ ν : ProbabilityMeasure α) [NullSingletonClass (ν : Measure α)] :
    ∀ᵐ z ∂(μ.prod ν : Measure (α × α)), z.1 ≠ z.2 := by
  rw [toMeasure_prod]
  exact Measure.ae_fst_ne_snd_prod _ _

end MeasureTheory.ProbabilityMeasure
