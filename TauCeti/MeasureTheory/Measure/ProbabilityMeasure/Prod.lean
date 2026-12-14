/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import TauCeti.MeasureTheory.Measure.Prod

/-!
# Product of probability measures

Almost-everywhere properties of a probability measure lift to its self-product.

## Main declarations

* `MeasureTheory.ProbabilityMeasure.ae_prod_mem_of_ae_mem`: if `μ`-almost every point lies in `K`,
  then `(μ.prod μ)`-almost every pair has both coordinates in `K`.
-/

public section

namespace MeasureTheory.ProbabilityMeasure

/-- If `μ`-almost every point lies in `K`, then `(μ.prod μ)`-almost every pair has both
coordinates in `K`. -/
theorem ae_prod_mem_of_ae_mem {α : Type*} [MeasurableSpace α] {μ : ProbabilityMeasure α}
    {K : Set α} (hμ : ∀ᵐ x ∂μ.toMeasure, x ∈ K) :
    ∀ᵐ z ∂(μ.prod μ).toMeasure, z.1 ∈ K ∧ z.2 ∈ K := by
  rw [toMeasure_prod]
  exact Measure.ae_prod_fst_and_snd hμ hμ

end MeasureTheory.ProbabilityMeasure
