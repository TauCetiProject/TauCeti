/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Kernel.Composition.CompNotation
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Conditional expectations and kernel composition

With the measurability and finiteness hypotheses below, a kernel giving the conditional
probability of an event on a conditioning set also gives the mass of that event in the
restricted pushforward. Conversely, restricted-law identities on every conditioning event
identify conditional expectations of integrable tests. Both directions use a σ-finite trim
to the conditioning σ-algebra.
-/

public section

open ProbabilityTheory Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- For maps almost everywhere measurable under `μ.restrict A` and a measurable event `B`,
equality of the restricted pushforward and kernel mixture on `B` is equivalent to an
integral formula for the mass of `A ∩ Y ⁻¹' B`. -/
theorem map_restrict_apply_eq_comp_iff_measure_inter
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) {κ : Kernel α β} {X : Ω → α} {Y : Ω → β}
    {A : Set Ω} {B : Set β} (hB : MeasurableSet B)
    (hX : AEMeasurable X (μ.restrict A)) (hY : AEMeasurable Y (μ.restrict A)) :
    (μ.restrict A).map Y B = (κ ∘ₘ (μ.restrict A).map X) B ↔
      μ (A ∩ Y ⁻¹' B) = ∫⁻ ω in A, κ (X ω) B ∂μ := by
  have hmap : (μ.restrict A).map Y B = μ (A ∩ Y ⁻¹' B) := calc
    _ = μ.restrict A (Y ⁻¹' B) := map_apply_of_aemeasurable hY hB
    _ = _ := by simpa only [inter_comm] using restrict_apply₀ (hY.nullMeasurableSet_preimage hB)
  have hcomp : (κ ∘ₘ (μ.restrict A).map X) B = ∫⁻ ω in A, κ (X ω) B ∂μ := calc
    _ = ∫⁻ x, κ x B ∂(μ.restrict A).map X := bind_apply hB κ.aemeasurable
    _ = _ := lintegral_map' (κ.measurable_coe hB).aemeasurable hX
  rw [hmap, hcomp]

/-- Suppose the trim of `μ` to `m` is σ-finite and `A` is `m`-measurable. If the conditional
probability of `Y ⁻¹' B` given `m` equals the real-valued kernel mass of `B` almost everywhere
on `A`, integrating the kernel mass over `A` gives the mass of `A ∩ Y ⁻¹' B`. The preimage
must be null measurable with finite mass, and the kernel mass must be finite almost everywhere
on `A`. -/
theorem measure_inter_preimage_eq_setLIntegral_of_condExp_indicator
    {Ω α β : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) {κ : Kernel α β} {X : Ω → α} {Y : Ω → β}
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    {A : Set Ω} (hA : MeasurableSet[m] A) {B : Set β}
    (hYB : NullMeasurableSet (Y ⁻¹' B) μ) (hμYB : μ (Y ⁻¹' B) ≠ ∞)
    (hκB : ∀ᵐ ω ∂μ.restrict A, κ (X ω) B ≠ ∞)
    (h : μ[(Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ.restrict A]
      fun ω => (κ (X ω)).real B) :
    μ (A ∩ Y ⁻¹' B) = ∫⁻ ω in A, κ (X ω) B ∂μ := by
  have hi : Integrable ((Y ⁻¹' B).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_indicator_iff₀ hYB).2 (integrableOn_const hμYB)
  have hκi : Integrable (fun ω => (κ (X ω)).real B) (μ.restrict A) :=
    integrable_condExp.integrableOn.congr h
  have hYBA := hYB.mono (restrict_le_self (s := A))
  calc
    _ = μ.restrict A (Y ⁻¹' B) := by simpa only [inter_comm] using (restrict_apply₀ hYBA).symm
    _ = ENNReal.ofReal (∫ ω in A, (Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) ω ∂μ) := by
      rw [integral_indicator₀ hYBA,
        ofReal_setIntegral_one_of_measure_ne_top (ne_top_of_le_ne_top hμYB (restrict_le_self _))]
    _ = ENNReal.ofReal (∫ ω in A, (κ (X ω)).real B ∂μ) :=
      congrArg ENNReal.ofReal ((setIntegral_condExp hm hi hA).symm.trans (integral_congr_ae h))
    _ = ∫⁻ ω in A, ENNReal.ofReal ((κ (X ω)).real B) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hκi (.of_forall fun _ => ENNReal.toReal_nonneg)
    _ = ∫⁻ ω in A, κ (X ω) B ∂μ :=
      lintegral_congr_ae (hκB.mono fun _ hω => ENNReal.ofReal_toReal hω)

/-- Let `A` be `m`-measurable, let `B` be measurable, and suppose the trim of `μ` to `m` is
σ-finite. If the conditional probability of `Y ⁻¹' B` given `m` agrees almost everywhere
under `μ.restrict A` with the real-valued mass `(κ (X ω)).real B`, the restricted law of
`Y` agrees on `B` with the composition of `κ` and the restricted law of `X`. Both maps need
to be almost everywhere measurable under `μ.restrict A`, `Y ⁻¹' B` needs to be null
measurable with finite mass under `μ`, and `κ (X ω) B` needs to be finite almost everywhere
under `μ.restrict A`. -/
theorem map_restrict_apply_eq_comp_of_condExp_indicator
    {Ω α β : Type*} {m mΩ : MeasurableSpace Ω} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure Ω) {κ : Kernel α β} {X : Ω → α} {Y : Ω → β}
    (hm : m ≤ mΩ) [SigmaFinite (μ.trim hm)]
    {A : Set Ω} (hA : MeasurableSet[m] A) {B : Set β} (hB : MeasurableSet B)
    (hX : AEMeasurable X (μ.restrict A)) (hY : AEMeasurable Y (μ.restrict A))
    (hYB : NullMeasurableSet (Y ⁻¹' B) μ) (hμYB : μ (Y ⁻¹' B) ≠ ∞)
    (hκB : ∀ᵐ ω ∂μ.restrict A, κ (X ω) B ≠ ∞)
    (h : μ[(Y ⁻¹' B).indicator (fun _ => (1 : ℝ)) | m] =ᵐ[μ.restrict A]
      fun ω => (κ (X ω)).real B) :
    (μ.restrict A).map Y B = (κ ∘ₘ (μ.restrict A).map X) B :=
  (μ.map_restrict_apply_eq_comp_iff_measure_inter hB hX hY).mpr
    (μ.measure_inter_preimage_eq_setLIntegral_of_condExp_indicator hm hA hYB hμYB hκB h)

-- The proof generalizes pi's original `IsMarkovChain.condExp_processShift` in
-- `TauCeti/Probability/MarkovChain/Filtered/Path.lean`.
/-- Suppose the trim of `μ` to `m` is σ-finite, `Y` is `μ`-almost everywhere measurable,
and `X` agrees `μ`-almost everywhere with an `m`-measurable map. If on every `m`-measurable
event the restricted law of `Y` is obtained by applying `κ` to the restricted law of `X`,
then the conditional expectation of an integrable test of `Y` agrees `μ`-almost everywhere
with the integral of that test against `κ (X ω)`. -/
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
  calc
    _ = ∫ x, (∫ y, f y ∂κ x) ∂(μ.restrict A).map X := (integral_map hX'.restrict hgA).symm
    _ = ∫ y, f y ∂(κ ∘ₘ (μ.restrict A).map X) := (integral_bind κ.aemeasurable hfκA).symm
    _ = ∫ y, f y ∂(μ.restrict A).map Y := by rw [h hA]
    _ = _ := integral_map hY.restrict hfA.aestronglyMeasurable

end MeasureTheory.Measure
