/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Predictable
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.Order.CompleteLattice.Basic
import TauCeti.Topology.Order.WithTop
import TauCeti.MeasureTheory.Measure.Prod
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
(`MeasureTheory.Adapted.measurable_measure_Ioo_bot_predictable`). If the time and mark measures are
σ-finite and the sample measure is σ-finite on the initial σ-algebra, their product is σ-finite
on the marked predictable σ-algebra (`MeasureTheory.Filtration.sigmaFinite_trim_predictable_prod`).
Under these hypotheses, predictable densities with the same expected integrals against all
predictable integrands agree almost everywhere
(`TauCeti.IsPredictableIntegrand.ae_eq_of_forall_lintegral_mul_eq`).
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
  obtain ⟨D, hDc, hD⟩ := WithTop.exists_countable_forall_lt_exists_mem ι
  have heq (p : ι × Ω) : N p.2 (Ioo ⊥ p.1) =
      ⨆ s ∈ D, (Ioi s).indicator (fun _ ↦ N p.2 (Ioc ⊥ s)) p.1 := by
    have hm : Monotone fun s ↦ N p.2 (Ioc ⊥ s) :=
      fun _ _ h ↦ measure_mono (Ioc_subset_Ioc_right h)
    have h := (N p.2).setLIntegral_setOf_lt_coe_lt_eq_iSup (fun _ ↦ 1) ⊥ p.1
    rw [WithTop.biSup_lt_eq_biSup_biSup_le (fun s ↦ hD s p.1)] at h
    simp only [setLIntegral_one, WithTop.coe_lt_coe, biSup_le_eq_of_monotone hm] at h
    rw [← Ioo_def, h]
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

namespace TauCeti

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι]
  [BorelSpace ι] [MeasurableSpace E] {𝓕 : Filtration ι mΩ} {P : Measure Ω} {ν : Measure ι}
  {ρ : Measure E}

/-- **Uniqueness of predictable densities.** Two nonnegative marked predictable integrands `f` and
`g` are equal almost everywhere for `ν ⊗ P ⊗ ρ` if `f * H` and `g * H` have the same expected
integral with respect to `ν ⊗ ρ` for every nonnegative marked predictable integrand `H`.
Here `ν` and `ρ` are σ-finite and `P` is σ-finite on the initial σ-algebra. -/
theorem IsPredictableIntegrand.ae_eq_of_forall_lintegral_mul_eq [SigmaFinite ν]
    [SigmaFiniteFiltration P 𝓕] [SigmaFinite ρ] {f g : ι × Ω × E → ℝ≥0∞}
    (hf : IsPredictableIntegrand 𝓕 f) (hg : IsPredictableIntegrand 𝓕 g)
    (h : ∀ H : ι × Ω × E → ℝ≥0∞, IsPredictableIntegrand 𝓕 H →
      ∫⁻ ω, ∫⁻ p, f (p.1, ω, p.2) * H (p.1, ω, p.2) ∂(ν.prod ρ) ∂P =
        ∫⁻ ω, ∫⁻ p, g (p.1, ω, p.2) * H (p.1, ω, p.2) ∂(ν.prod ρ) ∂P) :
    f =ᵐ[ν.prod (P.prod ρ)] g := by
  have hP : SigmaFinite P := .of_trim (𝓕.le ⊥)
  have hle := MeasurableSpace.prod_mono 𝓕.predictable_le_prod
    (le_refl (inferInstance : MeasurableSpace E))
  have hσ := 𝓕.sigmaFinite_trim_predictable_prod ν P ρ hle
  -- Integrals over predictable sets for the trimmed product measure, as iterated integrals.
  have hset {f : ι × Ω × E → ℝ≥0∞} (hf : IsPredictableIntegrand 𝓕 f) {s : Set ((ι × Ω) × E)}
      (hs : MeasurableSet[𝓕.predictable.prod inferInstance] s) :
      ∫⁻ q in s, f (q.1.1, q.1.2, q.2) ∂((ν.prod P).prod ρ).trim hle =
        ∫⁻ ω, ∫⁻ p, f (p.1, ω, p.2) * s.indicator (fun _ ↦ 1) ((p.1, ω), p.2) ∂(ν.prod ρ) ∂P := by
    have hfs : Measurable fun q : (ι × Ω) × E ↦
        f (q.1.1, q.1.2, q.2) * s.indicator (fun _ ↦ 1) q :=
      hf.measurable.mul (measurable_const.indicator (hle _ hs))
    rw [restrict_trim hle _ hs, lintegral_trim hle (isPredictableIntegrand_iff.1 hf),
      ← lintegral_prod_symm' (fun q : (ι × E) × Ω ↦
        f (q.1.1, q.2, q.1.2) * s.indicator (fun _ ↦ 1) ((q.1.1, q.2), q.1.2))
        (hfs.comp (measurePreserving_prodRightComm ν ρ P).measurable),
      (measurePreserving_prodRightComm ν ρ P).lintegral_comp hfs, ← lintegral_indicator (hle _ hs)]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ s <;> simp [hq]
  have htrim := ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (isPredictableIntegrand_iff.1 hf)
    (isPredictableIntegrand_iff.1 hg) fun s hs _ ↦ (hset hf hs).trans <|
      (h (fun q ↦ s.indicator (fun _ ↦ 1) ((q.1, q.2.1), q.2.2)) <|
        isPredictableIntegrand_iff.2 (measurable_const.indicator hs)).trans (hset hg hs).symm
  rw [← Measure.prodAssoc_prod]
  exact (MeasurableEquiv.prodAssoc.measurableEmbedding.ae_map_iff).2 (ae_eq_of_ae_eq_trim htrim)

end TauCeti
