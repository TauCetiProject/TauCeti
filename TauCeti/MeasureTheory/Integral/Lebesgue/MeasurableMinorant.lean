/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Measurable minorants preserving integrals

For an s-finite measure, Mathlib's `MeasureTheory.exists_measurable_le_forall_setLIntegral_eq` gives
every `f : α → ℝ≥0∞` a measurable minorant with the same lower integral over every set. This file
asks more of the minorant.

## Main results

* `MeasureTheory.exists_measurable_le_forall_setLIntegral_eq_and_mul`: one minorant preserves the
  integrals over all sets both of `f` and of `f w`, for a given almost everywhere measurable and
  almost everywhere finite weight `w`.
* `AEMeasurable.exists_measurable_le_ae_eq_forall_setLIntegral_eq`: if `f` is a.e. measurable for a
  second measure, the minorant can be chosen equal to `f` almost everywhere for that measure. So a
  nonmeasurable density can be replaced by a measurable one that has the same integrals and still
  represents `f` for the second measure, which may be singular to the first.
* `MeasureTheory.ae_withDensity_ne_zero`: a density, measurable or not, does not vanish almost
  everywhere for the measure that it defines.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- For an s-finite measure and an almost everywhere measurable and almost everywhere finite weight
`w`, every function `f : α → ℝ≥0∞` has a measurable minorant `g ≤ f` such that `g` has the same
lower integral as `f`, and `g w` the same as `f w`, over every set. -/
theorem exists_measurable_le_forall_setLIntegral_eq_and_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [SFinite μ] {w : α → ℝ≥0∞} (hw : AEMeasurable w μ)
    (hw_top : ∀ᵐ x ∂μ, w x < ∞) (f : α → ℝ≥0∞) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ g ≤ f ∧ (∀ s, ∫⁻ x in s, f x ∂μ = ∫⁻ x in s, g x ∂μ) ∧
      ∀ s, ∫⁻ x in s, f x * w x ∂μ = ∫⁻ x in s, g x * w x ∂μ := by
  have hwd (h : α → ℝ≥0∞) (s : Set α) :
      ∫⁻ x in s, h x ∂μ.withDensity w = ∫⁻ x in s, h x * w x ∂μ := by
    rw [restrict_withDensity' s,
      lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw.restrict
        (ae_restrict_of_ae hw_top)]
    simp only [Pi.mul_apply, mul_comm]
  -- The maximum of a minorant for the first property and one for the second has both.
  obtain ⟨g₁, hg₁, hg₁f, h₁⟩ := exists_measurable_le_forall_setLIntegral_eq μ f
  obtain ⟨g₂, hg₂, hg₂f, h₂⟩ := exists_measurable_le_forall_setLIntegral_eq (μ.withDensity w) f
  simp only [hwd] at h₂
  have hle : g₁ ⊔ g₂ ≤ f := sup_le hg₁f hg₂f
  refine ⟨g₁ ⊔ g₂, hg₁.sup hg₂, hle, fun s ↦ le_antisymm ?_ (lintegral_mono hle),
    fun s ↦ le_antisymm ?_ ?_⟩
  · exact (h₁ s).trans_le (lintegral_mono (le_sup_left : g₁ ≤ g₁ ⊔ g₂))
  · rw [h₂]
    gcongr with x
    exact (le_sup_right : g₂ ≤ g₁ ⊔ g₂) x
  · gcongr with x
    exact hle x

/-- **A measurable minorant for two measures.** Let `h` be a.e. measurable for `μ`, and let `ν` be
s-finite. Then there is a measurable `g ≤ h` that is equal to `h` almost everywhere for `μ` and has
the same lower integral as `h` over every set for `ν`. -/
theorem _root_.AEMeasurable.exists_measurable_le_ae_eq_forall_setLIntegral_eq {α : Type*}
    [MeasurableSpace α] {μ : Measure α} {h : α → ℝ≥0∞} (hh : AEMeasurable h μ) (ν : Measure α)
    [SFinite ν] :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ g ≤ h ∧ g =ᵐ[μ] h ∧
      ∀ s, ∫⁻ x in s, h x ∂ν = ∫⁻ x in s, g x ∂ν := by
  obtain ⟨g, hg, hgh, hgs⟩ := exists_measurable_le_forall_setLIntegral_eq ν h
  -- enlarge `g` by the measurable version of `h` on a set where it agrees with `h`
  obtain ⟨s, hsμ, hs, hsh⟩ := hh.ae_eq_mk.exists_measurable_mem
  have hle : s.indicator (hh.mk h) ≤ h :=
    fun x ↦ Set.indicator_apply_le' (fun hx ↦ (hsh x hx).ge) fun _ ↦ zero_le
  refine ⟨g ⊔ s.indicator (hh.mk h), hg.sup (hh.measurable_mk.indicator hs), sup_le hgh hle, ?_,
    fun t ↦ le_antisymm ((hgs t).trans_le (lintegral_mono fun x ↦ le_sup_left))
      (lintegral_mono (sup_le hgh hle))⟩
  filter_upwards [hsμ] with x hx
  refine (sup_le hgh hle x).antisymm (le_sup_of_le_right ?_)
  rw [Set.indicator_of_mem hx, hsh x hx]

/-- For an s-finite measure `ν` and any function `f`, measurable or not, `f` is almost everywhere
nonzero for the measure with density `f` with respect to `ν`. -/
theorem ae_withDensity_ne_zero {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SFinite ν] (f : α → ℝ≥0∞) : ∀ᵐ x ∂ν.withDensity f, f x ≠ 0 := by
  obtain ⟨g, hg, hgf, hgs⟩ := exists_measurable_le_forall_setLIntegral_eq ν f
  have h : ν.withDensity f = ν.withDensity g := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs, hgs]
  rw [h, ae_withDensity_iff hg]
  exact ae_of_all _ fun x hx h0 ↦ hx (nonpos_iff_eq_zero.1 ((hgf x).trans_eq h0))

end MeasureTheory
