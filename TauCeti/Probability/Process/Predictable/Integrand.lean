/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
public import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.MeasureTheory.Integral.Lebesgue.Cumulative
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Process.AccumulatedEnergy
import TauCeti.Probability.Process.Filtration.Progressive
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Marked predictable integrands

A marked predictable integrand is measurable in time and sample for the predictable
σ-algebra and jointly measurable with the mark. For an adapted random measure, its
restriction to times strictly before the current time is predictable. Hence any measurable
function of time, this strict past and the mark gives a predictable integrand.

The sections of a predictable integrand at a sample point are measurable in time and mark
(`TauCeti.IsPredictableIntegrand.measurable_section`), and the integral of a predictable `f ≥ 0`
over `(0, t] × B` is predictable in `(t, ω)`
(`TauCeti.IsPredictableIntegrand.measurable_setLIntegral_Ioc_prod`).
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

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

/-- The section of a predictable integrand at a sample point is measurable in time and mark. -/
theorem IsPredictableIntegrand.measurable_section [ClosedIicTopology ι] [OpensMeasurableSpace ι]
    {H : ι × Ω × E → β} (hH : IsPredictableIntegrand 𝓕 H) (ω : Ω) :
    Measurable fun p : ι × E ↦ H (p.1, ω, p.2) :=
  hH.measurable.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

end IsPredictableIntegrand

/-- The integral of a predictable `f ≥ 0` over `(0, t] × B` against `dt ⊗ Q(dz)` is predictable in
`(t, ω)`. Neither measurability of `B` nor finiteness is needed. If `Q` is not s-finite, the product
measure is `0` by the convention of Mathlib. -/
theorem IsPredictableIntegrand.measurable_setLIntegral_Ioc_prod {𝓕 : Filtration ℝ≥0 mΩ}
    {f : ℝ≥0 × Ω × E → ℝ≥0∞} (hf : IsPredictableIntegrand 𝓕 f) (Q : Measure E) (B : Set E) :
    Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦
      ∫⁻ q in Ioc 0 p.1 ×ˢ B, f (q.1, p.2, q.2) ∂(nnvolume.prod Q) := by
  by_cases hQ : SFinite Q
  swap
  · simp only [Measure.prod_eq_zero_of_not_sfinite hQ, Measure.restrict_zero,
      lintegral_zero_measure, measurable_const]
  have hF : Measurable[𝓕.predictable] fun p : ℝ≥0 × Ω ↦ ∫⁻ z in B, f (p.1, p.2, z) ∂Q := by
    have h := isPredictableIntegrand_iff.1 hf
    let _ : MeasurableSpace (ℝ≥0 × Ω) := 𝓕.predictable
    exact h.lintegral_prod_right' (ν := Q.restrict B)
  have hprog : IsProgressive 𝓕 fun s ω ↦ ∫⁻ z in B, f (s, ω, z) ∂Q :=
    𝓕.measurable_progressive_iff.1 (hF.mono 𝓕.predictable_le_progressive le_rfl)
  have heq (p : ℝ≥0 × Ω) : ∫⁻ q in Ioc 0 p.1 ×ˢ B, f (q.1, p.2, q.2) ∂(nnvolume.prod Q) =
      ∫⁻ s in Iic p.1, ∫⁻ z in B, f (s, p.2, z) ∂Q ∂nnvolume := by
    have hae : (Ioc 0 p.1 : Set ℝ≥0) =ᵐ[nnvolume] Iic p.1 := by
      rw [← Icc_bot, bot_eq_zero']
      exact Ioc_ae_eq_Icc
    rw [← Measure.prod_restrict, lintegral_prod _ (hf.measurable_section p.2).aemeasurable,
      Measure.restrict_congr_set hae]
  simp only [heq]
  exact (hprog.isStronglyPredictable_setLIntegral_Iic nnvolume).measurable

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
