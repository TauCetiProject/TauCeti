/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.GiryMonad

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import TauCeti.MeasureTheory.Measure.GiryMonad
import TauCeti.Probability.RandomMeasure.AeEq
import TauCeti.Probability.RandomMeasure.Intensity

/-!
# Level occupation measures and almost-everywhere uniqueness

A family of measures `L : β → Measure α` is a family of *level occupation measures* of a map
`g : α → β` disintegrating a measure `μ` on `α` with respect to a base measure `ν` on `β`
(`TauCeti.IsLevelOccupation g μ ν L`) when:

1. each `L a` is carried by the level set `{s | g s = a}`, i.e. `L a {s | g s ≠ a} = 0`;
2. for every measurable `A : Set α`, the map `a ↦ L a A` is measurable; and
3. for every measurable `A : Set α`, `μ A = ∫⁻ a, L a A ∂ν`.

This is the measure-theoretic formulation of level occupation measures along a coding function
(Duquesne–Le Gall, *Random Trees, Lévy Processes and Spatial Branching Processes*, Proposition 1.3.3
and (1.25); Duquesne–Le Gall, *Probabilistic and fractal aspects of Lévy trees*, Theorem 4.2 and
(29)), where `α = [0, 1]`, `β = ℝ`, `μ = c • volume`, and `ν = volume`.

## Main definitions

* `TauCeti.IsLevelOccupation g μ ν L`: `L` is a family of level occupation measures of `g`
  disintegrating `μ` with respect to `ν`.

## Main results

* `TauCeti.isLevelOccupation_iff`: defining restatement of `IsLevelOccupation`.
* `TauCeti.IsLevelOccupation.measurable` and `TauCeti.IsLevelOccupation.eq_bind`: `L` is measurable
  and `μ = ν.bind L`.
* `TauCeti.IsLevelOccupation.lintegral_eq`,
  `TauCeti.IsLevelOccupation.lintegral_comp_eq_of_aemeasurable`, and
  `TauCeti.IsLevelOccupation.lintegral_comp_eq`: the occupation / disintegration formulas for
  `ℝ≥0∞`-valued integrands.
* `TauCeti.IsLevelOccupation.ae_apply_congr`, `TauCeti.IsLevelOccupation.aemeasurable_apply`, and
  `TauCeti.IsLevelOccupation.measure_eq_lintegral_of_nullMeasurableSet`: almost-everywhere
  congruence, a.e. measurability, and integration on `μ`-null-measurable sets.
* `TauCeti.IsLevelOccupation.setLIntegral_eq_of_nullMeasurableSet` and
  `TauCeti.IsLevelOccupation.setLIntegral_eq`: `∫⁻ a in B, L a A ∂ν = μ (A ∩ g ⁻¹' B)`.
* `TauCeti.IsLevelOccupation.map`: pushing forward `L` and `μ` along a measurable map `p` with
  `g = h ∘ p` yields level occupation measures of `h` (on a coded tree, `ℓ^a = p_* L^a` and
  `m = ∫ ℓ^a da`).
* `TauCeti.IsLevelOccupation.ae_eq_apply_of_ne_top` and `TauCeti.IsLevelOccupation.ae_eq_apply`:
  almost-everywhere uniqueness on a single `μ`-null-measurable set.
* `TauCeti.IsLevelOccupation.ae_eq`: when `α` is countably generated, `μ` is σ-finite, and `g` is
  `μ`-a.e. measurable, any two families of level occupation measures agree `ν`-almost everywhere
  (no σ-finiteness assumption on `ν` is needed).

## References

* T. Duquesne and J.-F. Le Gall, *Random Trees, Lévy Processes and Spatial Branching Processes*,
  Astérisque 281 (2002), Proposition 1.3.3 and (1.25).
* T. Duquesne and J.-F. Le Gall, *Probabilistic and fractal aspects of Lévy trees*,
  Probab. Theory Related Fields 131 (2005), 553–603, Theorem 4.2 and (29).
-/

public section

open MeasureTheory MeasurableSpace Set
open scoped ENNReal

namespace TauCeti

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- A family `L : β → Measure α` of level occupation measures of `g : α → β` disintegrating `μ`
with respect to `ν`: each `L a` is carried by `{s | g s = a}`, `a ↦ L a A` is measurable for every
measurable `A`, and `μ A = ∫⁻ a, L a A ∂ν`. -/
structure IsLevelOccupation (g : α → β) (μ : Measure α) (ν : Measure β)
    (L : β → Measure α) : Prop where
  /-- Each `L a` gives zero measure to the complement of the level set `{s | g s = a}`. -/
  measure_ne_eq_zero : ∀ a : β, L a {s | g s ≠ a} = 0
  /-- Evaluation at every measurable set is measurable in the level parameter. -/
  measurable_apply : ∀ A : Set α, MeasurableSet A → Measurable fun a ↦ L a A
  /-- Integrating `L a A` over `ν` recovers `μ A` for every measurable set `A`. -/
  measure_eq_lintegral : ∀ A : Set α, MeasurableSet A → μ A = ∫⁻ a, L a A ∂ν

/-- Defining restatement of `IsLevelOccupation`. -/
theorem isLevelOccupation_iff {g : α → β} {μ : Measure α} {ν : Measure β} {L : β → Measure α} :
    IsLevelOccupation g μ ν L ↔
      (∀ a : β, L a {s | g s ≠ a} = 0) ∧
      ∀ A : Set α, MeasurableSet A →
        Measurable (fun a ↦ L a A) ∧ μ A = ∫⁻ a, L a A ∂ν :=
  ⟨fun h ↦ ⟨h.measure_ne_eq_zero, fun A hA ↦
      ⟨h.measurable_apply A hA, h.measure_eq_lintegral A hA⟩⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1, fun A hA ↦ (h2 A hA).1, fun A hA ↦ (h2 A hA).2⟩⟩

namespace IsLevelOccupation

variable {g : α → β} {μ : Measure α} {ν : Measure β} {L L' : β → Measure α}

/-- A family of level occupation measures is measurable into `Measure α`. -/
theorem measurable (hL : IsLevelOccupation g μ ν L) : Measurable L :=
  Measure.measurable_of_measurable_coe L hL.measurable_apply

/-- The disintegrated measure `μ` is the Giry monad bind `ν.bind L`. -/
theorem eq_bind (hL : IsLevelOccupation g μ ν L) : μ = ν.bind L :=
  Measure.ext fun A hA ↦ by
    rw [Measure.bind_apply hA hL.measurable.aemeasurable, hL.measure_eq_lintegral A hA]

/-- The occupation formula for `μ`-a.e. measurable `ℝ≥0∞`-valued functions: integrating `f` against
`μ` is the `ν`-integral of its level integrals against `L a`. -/
theorem lintegral_eq (hL : IsLevelOccupation g μ ν L) {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) :
    ∫⁻ s, f s ∂μ = ∫⁻ a, ∫⁻ s, f s ∂L a ∂ν := by
  rw [hL.eq_bind]
  exact Measure.lintegral_bind hL.measurable.aemeasurable (hL.eq_bind ▸ hf)

/-- Disintegration formula for `F : β × α → ℝ≥0∞` whose restriction `s ↦ F (g s, s)` is
`μ`-a.e. measurable: because each `L a` is carried by `{s | g s = a}`,
`∫⁻ s, F (g s, s) ∂μ = ∫⁻ a, ∫⁻ s, F (a, s) ∂L a ∂ν`. -/
theorem lintegral_comp_eq_of_aemeasurable (hL : IsLevelOccupation g μ ν L)
    {F : β × α → ℝ≥0∞} (hF : AEMeasurable (fun s ↦ F (g s, s)) μ) :
    ∫⁻ s, F (g s, s) ∂μ = ∫⁻ a, ∫⁻ s, F (a, s) ∂L a ∂ν := by
  rw [hL.lintegral_eq hF]
  refine lintegral_congr fun a ↦ lintegral_congr_ae ?_
  have hae : ∀ᵐ s ∂L a, g s = a := by
    rw [ae_iff]
    exact hL.measure_ne_eq_zero a
  filter_upwards [hae] with s hs
  rw [hs]

/-- Disintegration formula for joint measurable functions `F : β × α → ℝ≥0∞`: because each `L a`
is carried by `{s | g s = a}`, `∫⁻ s, F (g s, s) ∂μ = ∫⁻ a, ∫⁻ s, F (a, s) ∂L a ∂ν`. -/
theorem lintegral_comp_eq (hL : IsLevelOccupation g μ ν L) (hg : AEMeasurable g μ)
    {F : β × α → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ s, F (g s, s) ∂μ = ∫⁻ a, ∫⁻ s, F (a, s) ∂L a ∂ν :=
  hL.lintegral_comp_eq_of_aemeasurable
    (hF.comp_aemeasurable (hg.prodMk measurable_id.aemeasurable))

/-- If `A =ᵐ[μ] A'`, then `L a A = L a A'` for `ν`-almost every `a`. -/
theorem ae_apply_congr (hL : IsLevelOccupation g μ ν L) {A A' : Set α} (hAA' : A =ᵐ[μ] A') :
    ∀ᵐ a ∂ν, L a A = L a A' := by
  filter_upwards [Measure.ae_ae_of_ae_bind hL.measurable.aemeasurable
    (hL.eq_bind ▸ hAA')] with a ha
  exact measure_congr ha

/-- For every `μ`-null-measurable set `A`, `a ↦ L a A` is `ν`-a.e. measurable. -/
theorem aemeasurable_apply (hL : IsLevelOccupation g μ ν L) {A : Set α}
    (hA : NullMeasurableSet A μ) :
    AEMeasurable (fun a ↦ L a A) ν := by
  obtain ⟨A', hA', hAA'⟩ := hA
  exact (hL.measurable_apply A' hA').aemeasurable.congr (hL.ae_apply_congr hAA'.symm)

/-- Integrating `L a A` over `ν` recovers `μ A` for every `μ`-null-measurable set `A`. -/
theorem measure_eq_lintegral_of_nullMeasurableSet (hL : IsLevelOccupation g μ ν L) {A : Set α}
    (hA : NullMeasurableSet A μ) :
    μ A = ∫⁻ a, L a A ∂ν := by
  obtain ⟨A', hA', hAA'⟩ := hA
  rw [measure_congr hAA', hL.measure_eq_lintegral A' hA',
    ← lintegral_congr_ae (hL.ae_apply_congr hAA')]

/-- Integrating `L a A` over a `ν`-null-measurable set `B` of levels with `μ`-null-measurable
preimage `g ⁻¹' B` gives `μ (A ∩ g ⁻¹' B)`. -/
theorem setLIntegral_eq_of_nullMeasurableSet (hL : IsLevelOccupation g μ ν L)
    {A : Set α} (hA : NullMeasurableSet A μ) {B : Set β} (hB : NullMeasurableSet B ν)
    (hgB : NullMeasurableSet (g ⁻¹' B) μ) :
    ∫⁻ a in B, L a A ∂ν = μ (A ∩ g ⁻¹' B) := by
  obtain ⟨A', hA', hAA'⟩ := hA
  rw [lintegral_congr_ae (ae_restrict_of_ae (hL.ae_apply_congr hAA')),
    measure_congr (hAA'.inter (by rfl : (g ⁻¹' B : Set α) =ᵐ[μ] g ⁻¹' B)),
    ← lintegral_indicator_one₀ (hA'.nullMeasurableSet.inter hgB),
    hL.lintegral_eq (measurable_one.aemeasurable.indicator₀
      (hA'.nullMeasurableSet.inter hgB)),
    ← lintegral_indicator₀ hB]
  refine lintegral_congr fun a ↦ ?_
  have hae : ∀ᵐ s ∂L a, g s = a := by rw [ae_iff]; exact hL.measure_ne_eq_zero a
  by_cases ha : a ∈ B
  · rw [indicator_of_mem ha, ← lintegral_indicator_one hA']
    refine (lintegral_congr_ae ?_).symm
    filter_upwards [hae] with s hs
    by_cases hsA : s ∈ A' <;> simp [hsA, hs, ha]
  · rw [indicator_of_notMem ha]
    have h0 : (A' ∩ g ⁻¹' B).indicator (1 : α → ℝ≥0∞) =ᵐ[L a] 0 := by
      filter_upwards [hae] with s hs
      simp [hs, ha]
    simp [lintegral_congr_ae h0]

/-- Integrating `L a A` over a measurable set `B` of levels gives `μ (A ∩ g ⁻¹' B)`. -/
theorem setLIntegral_eq (hL : IsLevelOccupation g μ ν L) (hg : AEMeasurable g μ)
    {A : Set α} (hA : NullMeasurableSet A μ) {B : Set β} (hB : MeasurableSet B) :
    ∫⁻ a in B, L a A ∂ν = μ (A ∩ g ⁻¹' B) :=
  hL.setLIntegral_eq_of_nullMeasurableSet hA hB.nullMeasurableSet
    (hg.nullMeasurableSet_preimage hB)

/-- If `μ A ≠ ⊤`, then `L a A < ⊤` for `ν`-almost every `a`. -/
theorem ae_lt_top (hL : IsLevelOccupation g μ ν L) {A : Set α} (hμA : μ A ≠ ⊤) :
    ∀ᵐ a ∂ν, L a A < ⊤ := by
  have h := Measure.ae_forall_measure_lt_top_of_bind (ι := Unit) (s := fun _ ↦ A)
    hL.measurable.aemeasurable (fun _ ↦ hL.eq_bind ▸ hμA.lt_top)
  filter_upwards [h] with a ha
  exact ha ()

/-- If `μ` is a finite measure, then `L a` is a finite measure for `ν`-almost every `a`. -/
theorem ae_isFiniteMeasure (hL : IsLevelOccupation g μ ν L) [IsFiniteMeasure μ] :
    ∀ᵐ a ∂ν, IsFiniteMeasure (L a) := by
  filter_upwards [hL.ae_lt_top (measure_ne_top μ univ)] with a ha
  exact ⟨ha⟩

/-- Pushing forward a level occupation family along a measurable map `p : α → γ` such that
`g = h ∘ p` and each level-set complement `{y | h y ≠ a}` is measurable yields a level occupation
family for `h` disintegrating `μ.map p`. -/
theorem map (hL : IsLevelOccupation g μ ν L) {p : α → γ} (hp : Measurable p)
    {h : γ → β} (hcomp : ∀ s, h (p s) = g s) (hlevel : ∀ a : β, MeasurableSet {y | h y ≠ a}) :
    IsLevelOccupation h (μ.map p) ν (fun a ↦ (L a).map p) where
  measure_ne_eq_zero a := by
    rw [Measure.map_apply hp (hlevel a)]
    simpa only [preimage_ofPred_eq, hcomp] using hL.measure_ne_eq_zero a
  measurable_apply B hB := by
    simpa only [Measure.map_apply hp hB] using hL.measurable_apply (p ⁻¹' B) (hp hB)
  measure_eq_lintegral B hB := by
    simp only [Measure.map_apply hp hB]
    exact hL.measure_eq_lintegral (p ⁻¹' B) (hp hB)

/-- Scaling a level occupation family by `c : ℝ≥0∞` scales the disintegrated measure by `c`. -/
theorem smul (hL : IsLevelOccupation g μ ν L) (c : ℝ≥0∞) :
    IsLevelOccupation g (c • μ) ν (fun a ↦ c • L a) where
  measure_ne_eq_zero a := by
    simp [hL.measure_ne_eq_zero a]
  measurable_apply A hA := by
    simpa only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using
      (hL.measurable_apply A hA).const_mul c
  measure_eq_lintegral A hA := by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [hL.measure_eq_lintegral A hA, lintegral_const_mul c (hL.measurable_apply A hA)]

/-- On any `μ`-null-measurable set `A` with `μ A ≠ ⊤`, two level occupation families of a `μ`-a.e.
measurable map `g` agree `ν`-almost everywhere (with no σ-finiteness assumption on `ν`). -/
theorem ae_eq_apply_of_ne_top (hL : IsLevelOccupation g μ ν L) (hL' : IsLevelOccupation g μ ν L')
    (hg : AEMeasurable g μ) {A : Set α} (hA : NullMeasurableSet A μ) (hμA : μ A ≠ ⊤) :
    ∀ᵐ a ∂ν, L a A = L' a A := by
  refine AEMeasurable.ae_eq_of_forall_setLIntegral_eq
    (hL.aemeasurable_apply hA) (hL'.aemeasurable_apply hA)
    (hL.measure_eq_lintegral_of_nullMeasurableSet hA ▸ hμA)
    (hL'.measure_eq_lintegral_of_nullMeasurableSet hA ▸ hμA) fun B hB _ ↦ ?_
  rw [hL.setLIntegral_eq hg hA hB, hL'.setLIntegral_eq hg hA hB]

/-- When `ν` is σ-finite, two level occupation families of a `μ`-a.e. measurable map `g` agree
`ν`-almost everywhere on every `μ`-null-measurable set `A`, without assuming `μ A ≠ ⊤`. -/
theorem ae_eq_apply [SigmaFinite ν] (hL : IsLevelOccupation g μ ν L)
    (hL' : IsLevelOccupation g μ ν L') (hg : AEMeasurable g μ) {A : Set α}
    (hA : NullMeasurableSet A μ) :
    ∀ᵐ a ∂ν, L a A = L' a A := by
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite₀
    (hL.aemeasurable_apply hA) (hL'.aemeasurable_apply hA) fun B hB _ ↦ ?_
  rw [hL.setLIntegral_eq hg hA hB, hL'.setLIntegral_eq hg hA hB]

/-- **Uniqueness at almost every level**: when `α` is countably generated, `μ` is σ-finite, and
`g` is `μ`-a.e. measurable, any two families of level occupation measures of `g` disintegrating `μ`
with respect to `ν` agree `ν`-almost everywhere. No σ-finiteness assumption on `ν` is needed. -/
theorem ae_eq [CountablyGenerated α] [SigmaFinite μ] (hL : IsLevelOccupation g μ ν L)
    (hL' : IsLevelOccupation g μ ν L') (hg : AEMeasurable g μ) :
    ∀ᵐ a ∂ν, L a = L' a := by
  have : SigmaFinite (Measure.intensity ν L) := by
    rw [Measure.intensity_def, ← hL.eq_bind]; infer_instance
  obtain ⟨C, hCm, hCd, hCcov, hCfin, hCae⟩ :=
    Measure.exists_partition_intensity_ne_top (P := ν) hL.measurable.aemeasurable
  refine Measure.ae_eq_of_forall_ae_eq_of_cover hCm hCcov (ae_all_iff.mp hCae) fun A hA ↦ ?_
  have hae_part : ∀ᵐ a ∂ν, ∀ n, L a (A ∩ C n) = L' a (A ∩ C n) := by
    rw [ae_all_iff]
    intro n
    refine hL.ae_eq_apply_of_ne_top hL' hg (hA.inter (hCm n)).nullMeasurableSet ?_
    have hμC : μ (C n) ≠ ⊤ := by rw [hL.eq_bind, ← Measure.intensity_def]; exact hCfin n
    exact ne_top_of_le_ne_top hμC (measure_mono inter_subset_right)
  filter_upwards [hae_part] with a ha
  have hdisj : Pairwise (Function.onFun Disjoint fun n ↦ A ∩ C n) :=
    fun i j hij ↦ (hCd hij).mono inter_subset_right inter_subset_right
  have hunion : ⋃ n, A ∩ C n = A := by rw [← inter_iUnion, hCcov, inter_univ]
  rw [← hunion, measure_iUnion hdisj fun n ↦ hA.inter (hCm n),
    measure_iUnion hdisj fun n ↦ hA.inter (hCm n)]
  exact tsum_congr ha

end IsLevelOccupation

end TauCeti
