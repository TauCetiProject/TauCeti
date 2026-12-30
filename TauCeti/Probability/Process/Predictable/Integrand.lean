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

For a random measure on the time axis whose masses of the intervals `(⊥, t]` are adapted, the masses
of the open intervals `(⊥, t)` are predictable
(`MeasureTheory.Adapted.measurable_measure_Ioo_bot_predictable`). The product of a measure in time,
the measure on the sample space and a measure on the marks is σ-finite on the σ-algebra that defines
the marked predictable integrands
(`MeasureTheory.Filtration.sigmaFinite_trim_predictable_prod`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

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

/-- For an adapted random measure `N` on `ι`, the mass `N (⊥, t)` strictly between the initial and
the current time is predictable. Only the masses of the intervals `(⊥, t]` need to be adapted. -/
theorem _root_.MeasureTheory.Adapted.measurable_measure_Ioo_bot_predictable {ι : Type*}
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] {𝓕 : Filtration ι mΩ} {N : Ω → Measure ι}
    (hN : Adapted 𝓕 fun t ω ↦ N ω (Ioc ⊥ t)) :
    Measurable[𝓕.predictable] fun p : ι × Ω ↦ N p.2 (Ioo ⊥ p.1) := by
  -- Every time is a limit from the right, in the wide sense, of times in the countable set `D`.
  obtain ⟨D, -, hDc, hD⟩ := exists_countable_subset_mem_closure_inter_Ici (univ : Set ι)
  have hcover (t : ι) : ⋃ s ∈ D ∩ Iio t, Ioc ⊥ s = Ioo ⊥ t := by
    ext r
    simp only [mem_iUnion, mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo, exists_prop]
    refine ⟨fun ⟨s, ⟨_, hst⟩, hr, hrs⟩ ↦ ⟨hr, hrs.trans_lt hst⟩, fun ⟨hr, hrt⟩ ↦ ?_⟩
    obtain ⟨s, hst, hsD, hrs⟩ := mem_closure_iff.1 (hD r (mem_univ r)) _ isOpen_Iio hrt
    exact ⟨s, ⟨hsD, hst⟩, hr, hrs⟩
  have heq (p : ι × Ω) : N p.2 (Ioo ⊥ p.1) =
      ⨆ s ∈ D, (Ioi s).indicator (fun _ ↦ N p.2 (Ioc ⊥ s)) p.1 := by
    rw [← hcover, measure_biUnion_eq_iSup (hDc.mono inter_subset_left) fun _ hx _ hy ↦
      ⟨max _ _, max_rec' (· ∈ D ∩ Iio p.1) hx hy, Ioc_subset_Ioc_right (le_max_left _ _),
        Ioc_subset_Ioc_right (le_max_right _ _)⟩]
    simp only [mem_inter_iff, iSup_and, indicator_apply, mem_Ioi, mem_Iio]
    refine iSup_congr fun s ↦ iSup_congr fun _ ↦ ?_
    by_cases h : s < p.1 <;> simp [h]
  simp only [heq]
  exact Measurable.biSup D hDc fun s _ ↦
    (𝓕.stronglyMeasurable_indicator_Ioi_predictable s (hN s).stronglyMeasurable).measurable

/-- The product `(ν ⊗ P) ⊗ ρ` of a measure in time, a measure on the sample space and a measure on
the marks remains σ-finite when it is restricted to the product of the predictable σ-algebra with
the σ-algebra of the marks, if `ν` and `ρ` are σ-finite and `P` is σ-finite on the initial
σ-algebra. -/
theorem _root_.MeasureTheory.Filtration.sigmaFinite_trim_predictable_prod {ι : Type*}
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι] (𝓕 : Filtration ι mΩ)
    (ν : Measure ι) [SigmaFinite ν] (P : Measure Ω) [SigmaFiniteFiltration P 𝓕]
    (ρ : Measure E) [SigmaFinite ρ]
    (hle : 𝓕.predictable.prod (inferInstance : MeasurableSpace E) ≤
      (inferInstance : MeasurableSpace ((ι × Ω) × E))) :
    SigmaFinite (((ν.prod P).prod ρ).trim hle) := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  set S : ℕ → Set Ω := spanningSets (P.trim (𝓕.le ⊥))
  have hT (n : ℕ) : MeasurableSet[𝓕.predictable] (spanningSets ν n ×ˢ S n) :=
    (𝓕.measurable_fst_predictable (measurableSet_spanningSets ν n)).inter
      (𝓕.measurable_snd_predictable (measurableSet_spanningSets _ n))
  refine ⟨⟨⟨fun n ↦ (spanningSets ν n ×ˢ S n) ×ˢ spanningSets ρ n, fun _ ↦ trivial,
    fun n ↦ ?_, iUnion_eq_univ_iff.2 fun q ↦ ?_⟩⟩⟩
  · rw [trim_measurableSet_eq hle ((hT n).prod (measurableSet_spanningSets ρ n)),
      Measure.prod_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (measure_spanningSets_lt_top ν n)
      ((le_trim _).trans_lt (measure_spanningSets_lt_top _ n))) (measure_spanningSets_lt_top ρ n)
  · obtain ⟨n, ⟨h₁, h₂⟩, h₃⟩ := (((eventually_mem_spanningSets ν q.1.1).and
      (eventually_mem_spanningSets (P.trim (𝓕.le ⊥)) q.1.2)).and
      (eventually_mem_spanningSets ρ q.2)).exists
    exact ⟨n, ⟨h₁, h₂⟩, h₃⟩

end TauCeti
