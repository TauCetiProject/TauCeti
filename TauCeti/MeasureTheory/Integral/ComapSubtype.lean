/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integration and `Lᵖ` norms for subtype pullback measures

For a measurable set `s : Set α` and a measure `μ : Measure α`, the subtype pullback measure
`μ.comap ((↑) : s → α)` pushes forward along `(↑) : s → α` to `μ.restrict s`
(`map_comap_subtype_coe`). Mathlib provides the lower Lebesgue integral, `IntegrableOn`, and
Bochner integral bridges `lintegral_subtype_comap`, `integrableOn_iff_comap_subtypeVal`, and
`integral_subtype_comap`.

This file completes that bridge in three directions:

1. **`AEStronglyMeasurable`, `eLpNorm`, `MemLp`, set integrals and almost everywhere equality on
   `μ.comap (↑)`**: exact subtype counterparts of `μ.restrict s`.
2. **Agreement with ambient integrals and norms**: when `f =ᵐ[μ.restrict sᶜ] 0`, strong
   measurability, `lintegral`, `eLpNorm`, `MemLp`, `Integrable`, and the Bochner integral against
   `μ` on `α` agree with those of `x : s ↦ f x` against `μ.comap (↑)` on `s`.
3. **Independence of the ambient carrier**: if `f` vanishes almost everywhere outside two
   measurable sets `s₁` and `s₂`, all six quantities agree between `(s₁, μ.comap (↑))` and
   `(s₂, μ.comap (↑))`.

## Main results

* `MeasureTheory.aestronglyMeasurable_restrict_iff_comap_subtypeVal`,
  `MeasureTheory.eLpNorm_comp_subtypeVal`, `MeasureTheory.memLp_restrict_iff_comap_subtypeVal`:
  restriction-to-subtype equivalences.
* `MeasureTheory.setIntegral_subtype`: the Bochner integral over a set of the subtype is the
  integral over its image.
* `MeasureTheory.ae_eq_iff_comap_subtypeVal_of_eqOn_compl`: functions agreeing off `s` agree almost
  everywhere exactly when their restrictions to the subtype do.
* `MeasureTheory.aestronglyMeasurable_iff_comap_subtypeVal_of_ae_eq_zero`,
  `MeasureTheory.lintegral_eq_subtype_comap_of_ae_eq_zero`,
  `MeasureTheory.eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero`,
  `MeasureTheory.memLp_iff_comap_subtypeVal_of_ae_eq_zero`,
  `MeasureTheory.integrable_iff_comap_subtypeVal_of_ae_eq_zero`,
  `MeasureTheory.integral_eq_subtype_comap_of_ae_eq_zero`: agreement with ambient quantities when
  `f =ᵐ[μ.restrict sᶜ] 0`, together with the two-carrier congruence corollaries `*_congr`.
* `MeasureTheory.indicator_ae_eq_of_restrict_compl_ae_eq_zero'`,
  `MeasureTheory.setLIntegral_eq_lintegral_of_ae_restrict_compl_eq_zero`,
  `MeasureTheory.integrable_iff_integrableOn_of_ae_restrict_compl_eq_zero`: the ambient indicator
  and set lower Lebesgue integral statements for any `s`, and the integrability statement for a
  null-measurable `s`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s s₁ s₂ : Set α} {p : ℝ≥0∞}

section RestrictBridge

/-- Almost-everywhere strong measurability on `μ.restrict s` is equivalent to almost-everywhere
strong measurability on `(s, μ.comap (↑))`. -/
theorem aestronglyMeasurable_restrict_iff_comap_subtypeVal {β : Type*} [TopologicalSpace β]
    (hs : MeasurableSet s) {f : α → β} :
    AEStronglyMeasurable f (μ.restrict s) ↔
      AEStronglyMeasurable (fun x : s ↦ f x) (μ.comap ((↑) : s → α)) := by
  rw [← map_comap_subtypeVal hs,
    (MeasurableEmbedding.subtypeVal hs).aestronglyMeasurable_map_iff]
  rfl

/-- The essential supremum seminorm on `(s, μ.comap (↑))` agrees with that on `μ.restrict s`. -/
theorem eLpNormEssSup_comp_subtypeVal {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (hs : MeasurableSet s) (f : α → ε) :
    eLpNormEssSup (fun x : s ↦ f x) (μ.comap ((↑) : s → α)) = eLpNormEssSup f (μ.restrict s) := by
  rw [← map_comap_subtypeVal hs,
    (MeasurableEmbedding.subtypeVal hs).eLpNormEssSup_map_measure]
  rfl

/-- The `Lᵖ` seminorm on `(s, μ.comap (↑))` agrees with that on `μ.restrict s`. -/
theorem eLpNorm_comp_subtypeVal {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (hs : MeasurableSet s) (f : α → ε) (p : ℝ≥0∞) :
    eLpNorm (fun x : s ↦ f x) p (μ.comap ((↑) : s → α)) = eLpNorm f p (μ.restrict s) := by
  rw [← map_comap_subtypeVal hs,
    (MeasurableEmbedding.subtypeVal hs).eLpNorm_map_measure]
  rfl

/-- Membership in `Lᵖ` on `μ.restrict s` is equivalent to membership in `Lᵖ` on
`(s, μ.comap (↑))`. -/
theorem memLp_restrict_iff_comap_subtypeVal {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    (hs : MeasurableSet s) {f : α → ε} :
    MemLp f p (μ.restrict s) ↔ MemLp (fun x : s ↦ f x) p (μ.comap ((↑) : s → α)) := by
  rw [← map_comap_subtypeVal hs,
    (MeasurableEmbedding.subtypeVal hs).memLp_map_measure_iff]
  rfl

/-- The Bochner integral over a set `t` of the subtype `s` against `μ.comap (↑)` is the integral
over its image against `μ`. This is the Bochner counterpart of Mathlib's `setLIntegral_subtype`. -/
theorem setIntegral_subtype {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs : MeasurableSet s) (t : Set s) (f : α → E) :
    ∫ x in t, f x ∂(μ.comap ((↑) : s → α)) = ∫ x in (↑) '' t, f x ∂μ := by
  have h := (MeasurableEmbedding.subtypeVal hs).setIntegral_map (μ := μ.comap ((↑) : s → α)) f
    ((↑) '' t)
  rw [map_comap_subtypeVal hs, Measure.restrict_restrict_of_subset (Subtype.coe_image_subset s t),
    Set.preimage_image_eq t Subtype.val_injective] at h
  exact h.symm

/-- Two functions that agree off a measurable set `s` agree `μ`-almost everywhere if and only if
their restrictions to the subtype `s` agree `μ.comap (↑)`-almost everywhere. -/
theorem ae_eq_iff_comap_subtypeVal_of_eqOn_compl {β : Type*} (hs : MeasurableSet s) {f g : α → β}
    (hfg : Set.EqOn f g sᶜ) :
    f =ᵐ[μ] g ↔ (fun x : s ↦ f x) =ᵐ[μ.comap ((↑) : s → α)] fun x ↦ g x := by
  refine ⟨fun h ↦ (ae_restrict_iff_subtype hs (p := fun x ↦ f x = g x)).1 (ae_restrict_of_ae h),
    fun h ↦ ?_⟩
  filter_upwards [(ae_restrict_iff' hs).1 ((ae_restrict_iff_subtype hs (p := fun x ↦ f x = g x)).2
    h)] with x hx
  by_cases hxs : x ∈ s
  · exact hx hxs
  · exact hfg hxs

end RestrictBridge

section AmbientAgreement

/-- Version of `MeasureTheory.indicator_ae_eq_of_restrict_compl_ae_eq_zero` for an arbitrary set:
if `f` vanishes `μ.restrict sᶜ`-almost everywhere, then `s.indicator f` agrees `μ`-almost
everywhere with `f`. -/
theorem indicator_ae_eq_of_restrict_compl_ae_eq_zero' {β : Type*} [Zero β] {f : α → β}
    (hf : f =ᵐ[μ.restrict sᶜ] 0) :
    s.indicator f =ᵐ[μ] f := by
  filter_upwards [ae_imp_of_ae_restrict hf] with x hx
  by_cases hxs : x ∈ s
  · exact Set.indicator_of_mem hxs f
  · rw [Set.indicator_of_notMem hxs, hx (Set.mem_compl hxs), Pi.zero_apply]

/-- If `f` vanishes `μ.restrict sᶜ`-almost everywhere on the complement of a set `s`, its set
lower Lebesgue integral on `s` equals its ambient lower Lebesgue integral. -/
theorem setLIntegral_eq_lintegral_of_ae_restrict_compl_eq_zero {f : α → ℝ≥0∞}
    (hf : f =ᵐ[μ.restrict sᶜ] 0) :
    ∫⁻ x in s, f x ∂μ = ∫⁻ x, f x ∂μ := by
  refine le_antisymm (setLIntegral_le_lintegral s f) ?_
  -- Split the ambient integral over `s ∪ sᶜ`; the part over `sᶜ` vanishes.
  calc ∫⁻ x, f x ∂μ = ∫⁻ x in s ∪ sᶜ, f x ∂μ := by rw [Set.union_compl_self, Measure.restrict_univ]
    _ ≤ ∫⁻ x in s, f x ∂μ + ∫⁻ x in sᶜ, f x ∂μ := lintegral_union_le f s sᶜ
    _ = ∫⁻ x in s, f x ∂μ := by rw [lintegral_congr_ae hf, Pi.zero_def, lintegral_zero, add_zero]

/-- If `f` vanishes `μ.restrict sᶜ`-almost everywhere outside a null-measurable set `s`, then `f`
is integrable on `α` if and only if it is integrable on `s`. -/
theorem integrable_iff_integrableOn_of_ae_restrict_compl_eq_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {f : α → ε} (hs : NullMeasurableSet s μ)
    (hf : f =ᵐ[μ.restrict sᶜ] 0) :
    Integrable f μ ↔ IntegrableOn f s μ :=
  (integrable_congr (indicator_ae_eq_of_restrict_compl_ae_eq_zero' hf)).symm.trans
    (integrable_indicator_iff₀ hs)

/-- A function vanishing `μ`-almost everywhere outside a measurable set `s` is almost everywhere
strongly measurable on `α` if and only if its restriction to `s` is almost everywhere strongly
measurable for `μ.comap (↑)`. -/
theorem aestronglyMeasurable_iff_comap_subtypeVal_of_ae_eq_zero {β : Type*} [TopologicalSpace β]
    [Zero β] (hs : MeasurableSet s) {f : α → β} (hf : f =ᵐ[μ.restrict sᶜ] 0) :
    AEStronglyMeasurable f μ ↔
      AEStronglyMeasurable (fun x : s ↦ f x) (μ.comap ((↑) : s → α)) := by
  rw [← aestronglyMeasurable_congr (indicator_ae_eq_of_restrict_compl_ae_eq_zero hs hf),
    aestronglyMeasurable_indicator_iff hs, aestronglyMeasurable_restrict_iff_comap_subtypeVal hs]

/-- If `f` vanishes `μ`-almost everywhere outside measurable sets `s₁` and `s₂`, almost-everywhere
strong measurability of its restrictions to `(s₁, μ.comap (↑))` and `(s₂, μ.comap (↑))` are
equivalent. -/
theorem aestronglyMeasurable_comap_subtypeVal_congr {β : Type*} [TopologicalSpace β] [Zero β]
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) {f : α → β}
    (hf₁ : f =ᵐ[μ.restrict s₁ᶜ] 0) (hf₂ : f =ᵐ[μ.restrict s₂ᶜ] 0) :
    AEStronglyMeasurable (fun x : s₁ ↦ f x) (μ.comap ((↑) : s₁ → α)) ↔
      AEStronglyMeasurable (fun x : s₂ ↦ f x) (μ.comap ((↑) : s₂ → α)) :=
  (aestronglyMeasurable_iff_comap_subtypeVal_of_ae_eq_zero hs₁ hf₁).symm.trans
    (aestronglyMeasurable_iff_comap_subtypeVal_of_ae_eq_zero hs₂ hf₂)

/-- If `f : α → ℝ≥0∞` vanishes `μ`-almost everywhere outside a measurable set `s`, its ambient
lower Lebesgue integral equals its integral on `(s, μ.comap (↑))`. -/
theorem lintegral_eq_subtype_comap_of_ae_eq_zero (hs : MeasurableSet s) {f : α → ℝ≥0∞}
    (hf : f =ᵐ[μ.restrict sᶜ] 0) :
    ∫⁻ x, f x ∂μ = ∫⁻ x : s, f x ∂(μ.comap ((↑) : s → α)) :=
  (setLIntegral_eq_lintegral_of_ae_restrict_compl_eq_zero hf).symm.trans
    (lintegral_subtype_comap hs f).symm

/-- Independence of the carrier for the lower Lebesgue integral of `f : α → ℝ≥0∞` vanishing almost
everywhere outside `s₁` and `s₂`. -/
theorem lintegral_subtype_comap_congr (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂)
    {f : α → ℝ≥0∞} (hf₁ : f =ᵐ[μ.restrict s₁ᶜ] 0) (hf₂ : f =ᵐ[μ.restrict s₂ᶜ] 0) :
    ∫⁻ x : s₁, f x ∂(μ.comap ((↑) : s₁ → α)) = ∫⁻ x : s₂, f x ∂(μ.comap ((↑) : s₂ → α)) :=
  (lintegral_eq_subtype_comap_of_ae_eq_zero hs₁ hf₁).symm.trans
    (lintegral_eq_subtype_comap_of_ae_eq_zero hs₂ hf₂)

/-- If `f` vanishes `μ`-almost everywhere outside a measurable set `s`, its ambient `Lᵖ` seminorm
equals the `Lᵖ` seminorm of its restriction to `(s, μ.comap (↑))`. -/
theorem eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] (hs : MeasurableSet s) {f : α → ε} (hf : f =ᵐ[μ.restrict sᶜ] 0)
    (p : ℝ≥0∞) :
    eLpNorm f p μ = eLpNorm (fun x : s ↦ f x) p (μ.comap ((↑) : s → α)) := by
  rw [← eLpNorm_congr_ae (indicator_ae_eq_of_restrict_compl_ae_eq_zero hs hf),
    eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet, eLpNorm_comp_subtypeVal hs]

/-- Independence of the carrier for the `Lᵖ` seminorm of a function vanishing almost everywhere
outside `s₁` and `s₂`. -/
theorem eLpNorm_comap_subtypeVal_congr {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) {f : α → ε}
    (hf₁ : f =ᵐ[μ.restrict s₁ᶜ] 0) (hf₂ : f =ᵐ[μ.restrict s₂ᶜ] 0) (p : ℝ≥0∞) :
    eLpNorm (fun x : s₁ ↦ f x) p (μ.comap ((↑) : s₁ → α)) =
      eLpNorm (fun x : s₂ ↦ f x) p (μ.comap ((↑) : s₂ → α)) :=
  (eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero hs₁ hf₁ p).symm.trans
    (eLpNorm_eq_comap_subtypeVal_of_ae_eq_zero hs₂ hf₂ p)

/-- If `f` vanishes `μ`-almost everywhere outside a measurable set `s`, membership in ambient `Lᵖ`
is equivalent to membership in `Lᵖ` on `(s, μ.comap (↑))`. -/
theorem memLp_iff_comap_subtypeVal_of_ae_eq_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] (hs : MeasurableSet s) {f : α → ε} (hf : f =ᵐ[μ.restrict sᶜ] 0) :
    MemLp f p μ ↔ MemLp (fun x : s ↦ f x) p (μ.comap ((↑) : s → α)) := by
  rw [← memLp_congr_ae (indicator_ae_eq_of_restrict_compl_ae_eq_zero hs hf),
    memLp_indicator_iff_restrict hs.nullMeasurableSet, memLp_restrict_iff_comap_subtypeVal hs]

/-- Independence of the carrier for `Lᵖ` membership of a function vanishing almost everywhere
outside `s₁` and `s₂`. -/
theorem memLp_comap_subtypeVal_congr {ε : Type*} [TopologicalSpace ε] [ESeminormedAddMonoid ε]
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) {f : α → ε}
    (hf₁ : f =ᵐ[μ.restrict s₁ᶜ] 0) (hf₂ : f =ᵐ[μ.restrict s₂ᶜ] 0) :
    MemLp (fun x : s₁ ↦ f x) p (μ.comap ((↑) : s₁ → α)) ↔
      MemLp (fun x : s₂ ↦ f x) p (μ.comap ((↑) : s₂ → α)) :=
  (memLp_iff_comap_subtypeVal_of_ae_eq_zero hs₁ hf₁).symm.trans
    (memLp_iff_comap_subtypeVal_of_ae_eq_zero hs₂ hf₂)

/-- If `f` vanishes `μ`-almost everywhere outside a measurable set `s`, ambient integrability is
equivalent to integrability on `(s, μ.comap (↑))`. -/
theorem integrable_iff_comap_subtypeVal_of_ae_eq_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] (hs : MeasurableSet s) {f : α → ε} (hf : f =ᵐ[μ.restrict sᶜ] 0) :
    Integrable f μ ↔ Integrable (fun x : s ↦ f x) (μ.comap ((↑) : s → α)) :=
  (integrable_iff_integrableOn_of_ae_restrict_compl_eq_zero hs.nullMeasurableSet hf).trans
    (integrableOn_iff_comap_subtypeVal hs)

/-- Independence of the carrier for integrability of a function vanishing almost everywhere outside
`s₁` and `s₂`. -/
theorem integrable_comap_subtypeVal_congr {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε]
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) {f : α → ε}
    (hf₁ : f =ᵐ[μ.restrict s₁ᶜ] 0) (hf₂ : f =ᵐ[μ.restrict s₂ᶜ] 0) :
    Integrable (fun x : s₁ ↦ f x) (μ.comap ((↑) : s₁ → α)) ↔
      Integrable (fun x : s₂ ↦ f x) (μ.comap ((↑) : s₂ → α)) :=
  (integrable_iff_comap_subtypeVal_of_ae_eq_zero hs₁ hf₁).symm.trans
    (integrable_iff_comap_subtypeVal_of_ae_eq_zero hs₂ hf₂)

/-- If `f` vanishes `μ`-almost everywhere outside a measurable set `s`, its ambient Bochner
integral equals its Bochner integral on `(s, μ.comap (↑))`. No integrability or completeness
assumption is required. -/
theorem integral_eq_subtype_comap_of_ae_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hs : MeasurableSet s) {f : α → E} (hf : f =ᵐ[μ.restrict sᶜ] 0) :
    ∫ x, f x ∂μ = ∫ x : s, f x ∂(μ.comap ((↑) : s → α)) := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero ((ae_restrict_iff' hs.compl).1 hf),
    integral_subtype_comap hs]

/-- Independence of the carrier for the Bochner integral of a function vanishing almost everywhere
outside `s₁` and `s₂`. -/
theorem integral_subtype_comap_congr {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hs₁ : MeasurableSet s₁) (hs₂ : MeasurableSet s₂) {f : α → E}
    (hf₁ : f =ᵐ[μ.restrict s₁ᶜ] 0) (hf₂ : f =ᵐ[μ.restrict s₂ᶜ] 0) :
    ∫ x : s₁, f x ∂(μ.comap ((↑) : s₁ → α)) = ∫ x : s₂, f x ∂(μ.comap ((↑) : s₂ → α)) :=
  (integral_eq_subtype_comap_of_ae_eq_zero hs₁ hf₁).symm.trans
    (integral_eq_subtype_comap_of_ae_eq_zero hs₂ hf₂)

end AmbientAgreement

end MeasureTheory
