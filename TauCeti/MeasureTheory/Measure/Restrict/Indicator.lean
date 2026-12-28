/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-!
# Functions on a set, extended by zero, up to null sets

This file compares pairs of a set `s` and a function `f` on it by the indicators `s.indicator f`.
Changing `s` and `f` on null sets does not change the indicator almost everywhere
(`MeasureTheory.indicator_ae_eq_indicator`). If `s` is null-measurable and `f` is almost everywhere
measurable on `s`, then up to a null set the indicator is that of a measurable set and a measurable
function without zeros on it (`AEMeasurable.exists_measurable_indicator_ae_eq`).
-/

public section

open MeasureTheory Set

variable {α β : Type*} [MeasurableSpace α] {μ : Measure α} [Zero β] {s t : Set α} {f g : α → β}

/-- If `s` and `t` differ by a null set and `f = g` almost everywhere on `s ∩ t`, then `f` extended
by zero off `s` and `g` extended by zero off `t` agree almost everywhere. -/
theorem MeasureTheory.indicator_ae_eq_indicator (hst : s =ᵐ[μ] t)
    (hfg : ∀ᵐ x ∂μ, x ∈ s ∩ t → f x = g x) : s.indicator f =ᵐ[μ] t.indicator g := by
  filter_upwards [hst.mem_iff, hfg] with x hx hxfg
  by_cases h : x ∈ s
  · rw [indicator_of_mem h, indicator_of_mem (hx.1 h), hxfg ⟨h, hx.1 h⟩]
  · rw [indicator_of_notMem h, indicator_of_notMem fun h' ↦ h (hx.2 h')]

/-- **Normalised data of a function on a set.** Let `f` be almost everywhere measurable on a
null-measurable set `s`, with values in a measurable set `B` almost everywhere on `s`. Up to a null
set, `f` extended by zero off `s` is a measurable function `g` extended by zero off a measurable set
`s' ⊆ s` on which the values of `g` are nonzero and in `B`. -/
theorem AEMeasurable.exists_measurable_indicator_ae_eq [MeasurableSpace β]
    [MeasurableSingletonClass β] (hf : AEMeasurable f (μ.restrict s)) (hs : NullMeasurableSet s μ)
    {B : Set β} (hB : MeasurableSet B) (hfB : ∀ᵐ x ∂μ.restrict s, f x ∈ B) :
    ∃ (s' : Set α) (g : α → β), s' ⊆ s ∧ MeasurableSet s' ∧ Measurable g ∧
      (∀ x ∈ s', g x ≠ 0 ∧ g x ∈ B) ∧ s.indicator f =ᵐ[μ] s'.indicator g := by
  obtain ⟨s₀, hs₀, hs₀m, hs₀ae⟩ := hs.exists_measurable_subset_ae_eq
  let s' : Set α := s₀ ∩ hf.mk f ⁻¹' ({0}ᶜ ∩ B)
  refine ⟨s', hf.mk f, inter_subset_left.trans hs₀, hs₀m.inter
    (hf.measurable_mk ((measurableSet_singleton 0).compl.inter hB)), hf.measurable_mk,
    fun x hx ↦ hx.2, ?_⟩
  filter_upwards [(ae_restrict_iff'₀ hs).1 (hf.ae_eq_mk.and hfB), hs₀ae.mem_iff] with x hx hxs₀
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs, (hx hxs).1]
    by_cases h0 : hf.mk f x = 0
    · rw [indicator_of_notMem fun h : x ∈ s' ↦ h.2.1 h0, h0]
    · rw [indicator_of_mem (show x ∈ s' from ⟨hxs₀.2 hxs, h0, (hx hxs).1 ▸ (hx hxs).2⟩)]
  · rw [indicator_of_notMem hxs, indicator_of_notMem fun h : x ∈ s' ↦ hxs (hs₀ h.1)]
