/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Measurable minorants with the same integrals

For an s-finite measure `ν`, every function `h` with values in `[0, ∞]` has a measurable minorant
with the same lower integral over every set
(`MeasureTheory.exists_measurable_le_forall_setLIntegral_eq`). If `h` is a.e. measurable for a
second measure `μ`, the minorant can be chosen equal to `h` almost everywhere for `μ`. So a
nonmeasurable density can be replaced by a measurable one that has the same integrals and still
represents `h` for `μ`.

## Main results

* `AEMeasurable.exists_measurable_le_ae_eq_forall_setLIntegral_eq`: the minorant for two measures.
* `MeasureTheory.ae_withDensity_ne_zero`: a density, measurable or not, does not vanish almost
  everywhere for the measure that it defines.
-/

public section

open MeasureTheory
open scoped ENNReal

/-- **A measurable minorant for two measures.** Let `h` be a.e. measurable for `μ`, and let `ν` be
s-finite. Then there is a measurable `g ≤ h` that is equal to `h` almost everywhere for `μ` and has
the same lower integral as `h` over every set for `ν`. -/
theorem AEMeasurable.exists_measurable_le_ae_eq_forall_setLIntegral_eq {α : Type*}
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
theorem MeasureTheory.ae_withDensity_ne_zero {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [SFinite ν] (f : α → ℝ≥0∞) : ∀ᵐ x ∂ν.withDensity f, f x ≠ 0 := by
  obtain ⟨g, hg, hgf, hgs⟩ := exists_measurable_le_forall_setLIntegral_eq ν f
  have h : ν.withDensity f = ν.withDensity g := by
    ext s hs
    rw [withDensity_apply _ hs, withDensity_apply _ hs, hgs]
  rw [h, ae_withDensity_iff hg]
  exact ae_of_all _ fun x hx h0 ↦ hx (nonpos_iff_eq_zero.1 ((hgf x).trans_eq h0))
