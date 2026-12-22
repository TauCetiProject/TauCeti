/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Process.Predictable.L2
public import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Restriction of square-integrable predictable processes

Stopping a martingale restricts the measure of its integrands to a predictable interval.
There are two ways to cut down an integrand: change the measure, or multiply by the indicator
of the interval in the original space. We compare these operations for any predictable set
and any measure on time × sample space.

* `TauCeti.L2Predictable.surjective_ofMeasureLE_restrict`: every integrand for the restriction
  lifts to an integrand for the original measure.
* `TauCeti.L2Predictable.norm_ofMeasureLE_restrict`: the norm after restriction is exactly the
  norm of the indicator product.
* `TauCeti.L2Predictable.norm_sub_indicatorMultiplication`: the error of cutting off the
  integrand is its norm for the measure restricted to the complement.

## Provenance

The two operations correspond to the stopping construction in Rémy Degenne's brownian-motion
(https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0,
`BrownianMotion/SquareIntegrable/IntegralStopping.lean` (© 2026 Rémy Degenne).
The proofs here are independent and use the existing `Lp.indicatorMultiplication`.
-/

public section

open MeasureTheory Function Set

namespace TauCeti.L2Predictable

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderClosedTopology ι] [MeasurableSpace ι] [OpensMeasurableSpace ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {𝓕 : Filtration ι mΩ}
  {ν : Measure (ι × Ω)} {s : Set (ι × Ω)}

/-- Restricting the measure before trimming gives the ordinary restriction of an `Lp` class
after transport along `restrict_trim`. -/
theorem castLpₗᵢ_ofMeasureLE_restrict (hs : MeasurableSet[𝓕.predictable] s)
    (f : L2Predictable E 𝓕 ν) :
    letI : MeasurableSpace (ι × Ω) := 𝓕.predictable
    castLpₗᵢ (𝕜 := ℝ) (restrict_trim 𝓕.predictable_le_prod ν hs).symm
        (ofMeasureLE E 𝓕 (Measure.restrict_le_self (s := s)) f) =
      LpToLpRestrictCLM _ E ℝ (ν.trim 𝓕.predictable_le_prod) 2 s f := by
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  apply Lp.ext
  have hle := ae_mono (restrict_trim 𝓕.predictable_le_prod ν hs).le
  refine Filter.EventuallyEq.trans (.of_forall (coeFn_castLpₗᵢ (𝕜 := ℝ) _ _)) ?_
  exact ((coeFn_ofMeasureLE _ f).filter_mono hle).trans (LpToLpRestrictCLM_coeFn ℝ s f).symm

/-- Every predictable integrand on a predictable set extends by zero to the whole space. -/
theorem surjective_ofMeasureLE_restrict (hs : MeasurableSet[𝓕.predictable] s) :
    Surjective (ofMeasureLE E 𝓕 (Measure.restrict_le_self (μ := ν) (s := s))) := by
  intro f
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  let e := castLpₗᵢ (𝕜 := ℝ) (E := E) (p := 2) (restrict_trim 𝓕.predictable_le_prod ν hs).symm
  refine ⟨extendByZeroRestrict ℝ _ hs.nullMeasurableSet (e f), e.injective ?_⟩
  rw [castLpₗᵢ_ofMeasureLE_restrict hs, extendByZeroRestrict_apply,
    LpToLpRestrictCLM_castLpₗᵢ_extendByZeroLpₗᵢ]

/-- The norm for the restricted measure equals the norm of the cutoff integrand. -/
theorem norm_ofMeasureLE_restrict (hs : MeasurableSet[𝓕.predictable] s)
    (f : L2Predictable E 𝓕 ν) :
    letI : MeasurableSpace (ι × Ω) := 𝓕.predictable
    ‖ofMeasureLE E 𝓕 (Measure.restrict_le_self (s := s)) f‖ =
      ‖Lp.indicatorMultiplication ℝ 2 hs f‖ := by
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_ofMeasureLE _ f),
    Lp.eLpNorm_indicatorMultiplication, restrict_trim _ _ hs]

/-- Restricting forgets the values outside the predictable set. -/
@[simp]
theorem ofMeasureLE_restrict_indicatorMultiplication (hs : MeasurableSet[𝓕.predictable] s)
    (f : L2Predictable E 𝓕 ν) :
    letI : MeasurableSpace (ι × Ω) := 𝓕.predictable
    ofMeasureLE E 𝓕 (Measure.restrict_le_self (s := s))
        (Lp.indicatorMultiplication ℝ 2 hs f) =
      ofMeasureLE E 𝓕 (Measure.restrict_le_self (s := s)) f := by
  apply Lp.ext
  refine (coeFn_ofMeasureLE _ _).trans (Filter.EventuallyEq.trans ?_ (coeFn_ofMeasureLE _ f).symm)
  rw [← restrict_trim _ _ hs]
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  exact (Lp.indicatorMultiplication_ae (𝕜 := ℝ) hs f).restrict.trans
    (indicator_ae_eq_restrict hs.nullMeasurableSet)

/-- The cutoff error is exactly the norm on the complement, in particular on the strict
future when the predictable set is the closed interval up to a stopping time. -/
theorem norm_sub_indicatorMultiplication (hs : MeasurableSet[𝓕.predictable] s)
    (f : L2Predictable E 𝓕 ν) :
    letI : MeasurableSpace (ι × Ω) := 𝓕.predictable
    ‖f - Lp.indicatorMultiplication ℝ 2 hs f‖ =
      ‖ofMeasureLE E 𝓕 (Measure.restrict_le_self (s := sᶜ)) f‖ := by
  let : MeasurableSpace (ι × Ω) := 𝓕.predictable
  rw [norm_ofMeasureLE_restrict hs.compl,
    ← eq_sub_of_add_eq' (Lp.indicatorMultiplication_add_compl (𝕜 := ℝ) hs f)]

end TauCeti.L2Predictable
