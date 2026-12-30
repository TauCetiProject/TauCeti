/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Marked predictable integrands

A marked predictable integrand is measurable in time and sample for the predictable
σ-algebra and jointly measurable with the mark. For an adapted random measure, its
restriction to times strictly before the current time is predictable. Hence any measurable
function of time, this strict past and the mark gives a predictable integrand.
-/

public section

open MeasureTheory Set

namespace TauCeti

variable {E : Type*} [MeasurableSpace E] {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-! ### Definitions -/

section

variable {ι : Type*} [Preorder ι] [OrderBot ι]

/-- A **marked predictable integrand**: `H(t, ω, z)` is measurable for the product of the
predictable σ-algebra of `𝓕` on `ι × Ω` with the σ-algebra of the marks. -/
def IsPredictableIntegrand {β : Type*} [MeasurableSpace β] (𝓕 : Filtration ι mΩ)
    (H : ι × Ω × E → β) : Prop :=
  Measurable[(𝓕.predictable).prod inferInstance] fun q : (ι × Ω) × E ↦ H (q.1.1, q.1.2, q.2)

/-- Unfolds `IsPredictableIntegrand`. -/
theorem isPredictableIntegrand_iff {β : Type*} [MeasurableSpace β] {𝓕 : Filtration ι mΩ}
    {H : ι × Ω × E → β} :
    IsPredictableIntegrand 𝓕 H ↔
      Measurable[(𝓕.predictable).prod inferInstance]
        fun q : (ι × Ω) × E ↦ H (q.1.1, q.1.2, q.2) :=
  Iff.rfl

end

section IsPredictableIntegrand

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [MeasurableSpace ι]
  {β : Type*} [MeasurableSpace β] {𝓕 : Filtration ι mΩ}

/-- A deterministic measurable function of time and mark is a predictable integrand. -/
theorem _root_.Measurable.isPredictableIntegrand_deterministic [OrderTopology ι]
    [SecondCountableTopology ι] [BorelSpace ι] {g : ι × E → β} (hg : Measurable g) :
    IsPredictableIntegrand 𝓕 fun q : ι × Ω × E ↦ g (q.1, q.2.2) :=
  hg.comp ((𝓕.measurable_fst_predictable.comp measurable_fst).prodMk measurable_snd)

/-- A predictable integrand is measurable for the ambient product σ-algebra on
`(ι × Ω) × E`. -/
theorem IsPredictableIntegrand.measurable [ClosedIicTopology ι] [OpensMeasurableSpace ι]
    {H : ι × Ω × E → β}
    (hH : IsPredictableIntegrand 𝓕 H) :
    Measurable fun q : (ι × Ω) × E ↦ H (q.1.1, q.1.2, q.2) :=
  hH.mono (MeasurableSpace.prod_mono 𝓕.predictable_le_prod le_rfl) le_rfl

end IsPredictableIntegrand

variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [DenselyOrdered ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]

/-- The strict past of an adapted random measure is predictable. -/
theorem _root_.MeasureTheory.Adapted.measurable_restrict_Iio_predictable
    {𝓕 : Filtration ι mΩ} {N : Ω → Measure (ι × E)}
    (hN : Adapted 𝓕 fun t ω ↦ (N ω).restrict (Iic t ×ˢ univ)) :
    Measurable[𝓕.predictable] fun p : ι × Ω ↦
      (N p.2).restrict (Iio p.1 ×ˢ univ) := by
  refine Measure.measurable_of_measurable_coe _ fun S hS ↦ ?_
  let X := fun (t : ι) (ω : Ω) ↦ (N ω).restrict (Iio t ×ˢ univ) S
  have ha : StronglyAdapted 𝓕 X := by
    intro t
    have hm := (Measure.measurable_coe hS).comp
      ((Measure.measurable_restrict (measurableSet_Iio (a := t) |>.prod .univ)).comp (hN t))
    simpa only [Function.comp_def, Measure.restrict_restrict_of_subset
      (prod_mono (Iio_subset_Iic_self (a := t)) subset_rfl)] using hm.stronglyMeasurable
  refine (ha.isStronglyPredictable_of_isLeftContinuous fun ω ↦ ?_).measurable
  -- The evaluation is the cumulative mass of the time marginal after restricting to S.
  simpa only [X, setLIntegral_one, Measure.fst_apply measurableSet_Iio,
    Measure.restrict_apply hS, Measure.restrict_apply (measurable_fst measurableSet_Iio),
    prod_univ, inter_comm] using
    Measure.isLeftContinuous_setLIntegral_Iio ((N ω).restrict S).fst (fun _ ↦ 1)

/-- A measurable function of time, strict past and mark is predictable. -/
theorem _root_.MeasureTheory.Adapted.isPredictableIntegrand_comp_restrict_Iio
    {β : Type*} [MeasurableSpace β]
    {𝓕 : Filtration ι mΩ} {N : Ω → Measure (ι × E)}
    (hN : Adapted 𝓕 fun t ω ↦ (N ω).restrict (Iic t ×ˢ univ))
    {K : (ι × Measure (ι × E)) × E → β} (hK : Measurable K) :
    IsPredictableIntegrand 𝓕 fun q : ι × Ω × E ↦
      K ((q.1, (N q.2.1).restrict (Iio q.1 ×ˢ univ)), q.2.2) :=
  hK.comp (((𝓕.measurable_fst_predictable.prodMk
    hN.measurable_restrict_Iio_predictable).comp measurable_fst).prodMk measurable_snd)

end TauCeti
