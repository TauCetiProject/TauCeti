/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Disintegration of a weighted counting product

A joint density on `X × T` for a product with counting measure gives one weighted measure on
`X` for each `t : T`. Integrating over the joint law gives the unconditional sum of the
integrals over these slices. Unlike separating the density into a real scalar multiplier,
this formulation does not require the density to be finite.
-/

public section

open MeasureTheory.Measure
open scoped ENNReal

namespace MeasureTheory

/-- The integral against a weighted product with counting measure is the unconditional sum of
the integrals against its slice measures. The density need not be finite or measurable. -/
theorem hasSum_integral_withDensity_prod_count {X T E : Type*}
    [MeasurableSpace X] [MeasurableSpace T] [Countable T] [MeasurableSingletonClass T]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [SFinite μ]
    {w : X × T → ℝ≥0∞} {F : X × T → E}
    (hF : Integrable F ((μ.prod count).withDensity w)) :
    HasSum (fun t : T ↦ ∫ x, F (x, t) ∂μ.withDensity (fun x ↦ w (x, t)))
      (∫ p, F p ∂(μ.prod count).withDensity w) := by
  have hsplit : (μ.prod count).withDensity w =
      Measure.sum (fun t : T ↦ (μ.withDensity (fun x ↦ w (x, t))).map (fun x ↦ (x, t))) := by
    rw [Measure.count, Measure.prod_sum_right, withDensity_sum]
    congr 1
    funext t
    simp only [Measure.prod_dirac, ← (measurableEmbedding_prod_mk_right t).map_withDensity_comp w,
      Function.comp_def]
  rw [hsplit] at hF ⊢
  exact (hasSum_integral_measure hF).congr_fun fun t ↦
    ((measurableEmbedding_prod_mk_right t).integral_map _).symm

end MeasureTheory
