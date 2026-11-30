/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Conditional expectations and kernel composition

A kernel that gives the conditional probability of an event also gives the mass of that
event in the pushforward of the sample measure restricted to a conditioning event.
Conversely, an equality of restricted laws on every conditioning event identifies
conditional expectations of integrable tests.
-/

public section

open ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- If `κ (X ω)` gives the conditional probability that `Y ω` lies in `B` given `m`, then
on each `m`-measurable event `A`, the law of `Y` under `μ.restrict A` agrees on `B` with
the composition of `κ` and the law of `X` under the same restriction. Both maps need only be
almost everywhere measurable under `μ.restrict A`. The event `Y ⁻¹' B` must be null measurable
and have finite mass under `μ`, and `κ (X ω) B` must be finite almost everywhere on `A`. -/
theorem map_restrict_apply_eq_comp_of_condExp_indicator
    {Ω α β : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) {κ : Kernel α β} {X : Ω → α} {Y : Ω → β}
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    {A : Set Ω} (hA : MeasurableSet[m] A) {B : Set β} (hB : MeasurableSet B)
    (hX : AEMeasurable X (μ.restrict A)) (hY : AEMeasurable Y (μ.restrict A))
    (hYB : NullMeasurableSet (Y ⁻¹' B) μ) (hμYB : μ (Y ⁻¹' B) ≠ ∞)
    (hκB : ∀ᵐ ω ∂μ.restrict A, κ (X ω) B ≠ ∞)
    (h : μ[(Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ] fun ω => (κ (X ω)).real B) :
    (μ.restrict A).map Y B = (κ ∘ₘ (μ.restrict A).map X) B := by
  have hi : Integrable ((Y ⁻¹' B).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_indicator_iff₀ hYB).2 (integrableOn_const hμYB)
  have hκi : Integrable (fun ω => (κ (X ω)).real B) (μ.restrict A) :=
    integrable_condExp.integrableOn.congr (ae_restrict_of_ae h)
  calc
    _ = ENNReal.ofReal (∫ ω in A, (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ) := by
      rw [map_apply_of_aemeasurable hY hB, integral_indicator₀ (hY.nullMeasurableSet_preimage hB),
        setIntegral_one_eq_measureReal, ofReal_measureReal (ne_top_of_le_ne_top hμYB
          (restrict_le_self _))]
    _ = ENNReal.ofReal (∫ ω in A, (κ (X ω)).real B ∂μ) := by
      rw [← setIntegral_condExp (μ := μ) hm hi hA, integral_congr_ae (ae_restrict_of_ae h)]
    _ = _ := by
      rw [bind_apply hB κ.aemeasurable,
        lintegral_map' (κ.measurable_coe hB).aemeasurable hX,
        ofReal_integral_eq_lintegral_ofReal hκi (.of_forall fun _ => ENNReal.toReal_nonneg)]
      exact lintegral_congr_ae (hκB.mono fun _ hω => ENNReal.ofReal_toReal hω)

/-- Suppose `X` agrees `μ`-almost everywhere with an `m`-measurable map and on every
`m`-measurable event the restricted law of `Y` is obtained by applying `κ` to the restricted law
of `X`. Then conditioning an integrable test of `Y` on `m` amounts to integrating that test
against `κ (X ω)`. -/
theorem condExp_ae_eq_integral_of_map_restrict_eq_comp
    {Ω α β E : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) {κ : Kernel α β} {X : Ω → α} {Y : Ω → β}
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    (hX : ∃ X₀, Measurable[m] X₀ ∧ X =ᵐ[μ] X₀) (hY : AEMeasurable Y μ)
    (h : ∀ {A : Set Ω}, MeasurableSet[m] A →
      (μ.restrict A).map Y = κ ∘ₘ (μ.restrict A).map X)
    {f : β → E} (hf : Integrable f (μ.map Y)) :
    μ[fun ω => f (Y ω) | m] =ᵐ[μ] fun ω => ∫ y, f y ∂κ (X ω) := by
  obtain ⟨X₀, hX₀, hXX₀⟩ := hX
  have hX' : AEMeasurable X μ := ⟨X₀, hX₀.mono hm le_rfl, hXX₀⟩
  have huniv := h (A := univ) MeasurableSet.univ
  rw [restrict_univ] at huniv
  have hfκ : Integrable f (κ ∘ₘ μ.map X) := huniv ▸ hf
  have hg := aestronglyMeasurable_integral_bind κ.aemeasurable hfκ.aestronglyMeasurable
  have hgm : AEStronglyMeasurable[m] (fun ω => ∫ y, f y ∂κ (X ω)) μ :=
    ⟨_, hg.stronglyMeasurable_mk.comp_measurable hX₀,
      (ae_eq_comp hX' hg.ae_eq_mk).trans (hXX₀.fun_comp _)⟩
  have hgi := (integrable_integral_bind κ.aemeasurable hfκ).comp_aemeasurable hX'
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hf.comp_aemeasurable hY)
    (fun _ _ _ => hgi.integrableOn) (fun A hA _ => ?_) hgm).symm
  have hfA : Integrable f ((μ.restrict A).map Y) :=
    hf.mono_measure (map_mono_of_aemeasurable restrict_le_self hY)
  have hfκA : Integrable f (κ ∘ₘ (μ.restrict A).map X) := h hA ▸ hfA
  have hgA := aestronglyMeasurable_integral_bind κ.aemeasurable hfκA.aestronglyMeasurable
  simp only [Function.comp_apply]
  rw [← integral_map hX'.restrict hgA, ← integral_bind κ.aemeasurable hfκA,
    ← h hA, integral_map hY.restrict hfA.aestronglyMeasurable]

end MeasureTheory.Measure
