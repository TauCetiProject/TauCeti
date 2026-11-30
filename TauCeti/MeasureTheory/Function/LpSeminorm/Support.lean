/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# `Lᵖ` norms of functions supported in a set

A function bounded by `C` and vanishing almost everywhere outside a set `s` has
`eLpNorm f p μ ≤ μ s ^ (1/p) C` (`MeasureTheory.eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero`).
This sharpens Mathlib's `MeasureTheory.eLpNorm_le_of_ae_bound`, which has the measure of the
whole space in place of `μ s`, and is the usual way to bound the `Lᵖ` norm of a compactly
supported function. It is derived from the bound `eLpNorm f p μ ≤ C μ s ^ (1/p)` for a bound
`C : ℝ≥0∞` on the extended norm (`MeasureTheory.eLpNorm_le_of_ae_eNorm_bound_of_ae_compl_eq_zero`),
which sharpens `MeasureTheory.eLpNorm_le_of_ae_eNorm_bound` in the same way. The same bound for
the real-valued norm `MeasureTheory.lpNorm`, when `μ s` is finite, is
`MeasureTheory.lpNorm_le_of_ae_bound_of_ae_compl_eq_zero`, and for the norm of the class in
`Lᵖ(μ)` it is `MeasureTheory.MemLp.norm_toLp_le_of_ae_compl_eq_zero`.

A function vanishing almost everywhere outside a set `s` has the same `Lᵖ` norm for `μ` and for
`μ.restrict s` (`MeasureTheory.eLpNorm_restrict_eq_of_ae_compl_eq_zero`), the almost-everywhere
version of Mathlib's `MeasureTheory.eLpNorm_restrict_eq_of_support_subset`. For classes in `Lᵖ`
this says that restricting an element of `Lᵖ(μ|t)` vanishing off `s ⊆ t` to `Lᵖ(μ|s)` preserves
its norm (`MeasureTheory.Lp.norm_eq_norm_of_ae_eq_restrict`).
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] {μ : Measure α}

/-- A function vanishing almost everywhere outside a set `s` has the same `Lᵖ` seminorm for `μ` and
for `μ.restrict s`. Neither `f` nor `s` needs to be measurable. -/
theorem eLpNorm_restrict_eq_of_ae_compl_eq_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {f : α → ε} {s : Set α} {p : ℝ≥0∞}
    (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    eLpNorm f p (μ.restrict s) = eLpNorm f p μ := by
  by_cases hfm : AEStronglyMeasurable f μ
  · -- Pass to a strongly measurable representative `g`. Its `Lᵖ` seminorm for any measure is
    -- carried by the measurable set `u` where `‖g‖ₑ ≠ 0`, and `μ`-almost all of `u` lies in `s`.
    obtain ⟨g, hg, hfg⟩ := hfm
    set u := {x | ‖g x‖ₑ ≠ 0}
    have hu : MeasurableSet u := hg.eNorm (measurableSet_singleton 0).compl
    have key (ν : Measure α) : eLpNorm g p (ν.restrict u) = eLpNorm g p ν := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hu.nullMeasurableSet]
      refine eLpNorm_congr_eNorm_ae (hg.indicator hu).aestronglyMeasurable
        hg.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ u
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx, eNorm_zero]
        exact (not_not.1 hx).symm
    have hus : (u ∩ s : Set α) =ᵐ[μ] u := by
      filter_upwards [hf, hfg] with x hx hxg
      refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, not_not.1 fun hxs ↦ h ?_⟩⟩
      rw [← hxg, hx hxs, eNorm_zero]
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hfg), eLpNorm_congr_ae hfg, ← key (μ.restrict s),
      ← key μ, Measure.restrict_restrict hu, Measure.restrict_congr_set hus]
  · -- Both sides are `∞`: a strongly measurable `g` equal to `f` almost everywhere on `s` would
    -- make `f` almost everywhere equal to the strongly measurable function `g` on `Mᶜ` and `0`
    -- on `M`, where `M` is a measurable hull of `{f ≠ g}`.
    rw [eLpNorm_of_not_aestronglyMeasurable hfm, eLpNorm_of_not_aestronglyMeasurable]
    rintro ⟨g, hg, hfg⟩
    set M := toMeasurable (μ.restrict s) {x | f x ≠ g x}
    have hM : MeasurableSet M := measurableSet_toMeasurable _ _
    have hMs : ∀ᵐ x ∂μ, x ∉ M ∩ s := by
      rw [← measure_eq_zero_iff_ae_notMem, ← Measure.restrict_apply hM, measure_toMeasurable]
      exact ae_iff.1 hfg
    refine hfm ⟨Mᶜ.indicator g, hg.indicator hM.compl, ?_⟩
    filter_upwards [hf, hMs] with x hx hxM
    by_cases hxM' : x ∈ M
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.2 hxM')]
      exact hx fun hxs ↦ hxM ⟨hxM', hxs⟩
    · rw [Set.indicator_of_mem hxM']
      by_contra h
      exact hxM' (subset_toMeasurable _ _ h)

/-- A function bounded by `C` almost everywhere in extended norm and vanishing almost everywhere
outside a set `s` has `Lᵖ` seminorm at most `C μ(s)^(1/p)`. -/
theorem eLpNorm_le_of_ae_eNorm_bound_of_ae_compl_eq_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] {f : α → ε} {s : Set α} {C : ℝ≥0∞} {p : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ C) :
    eLpNorm f p μ ≤ C * μ s ^ p.toReal⁻¹ := by
  rw [← eLpNorm_restrict_eq_of_ae_compl_eq_zero hfs, ← Measure.restrict_apply_univ, ← smul_eq_mul]
  exact eLpNorm_le_of_ae_eNorm_bound hf.restrict (ae_restrict_of_ae hfC)

/-- A function bounded by `C` almost everywhere and vanishing almost everywhere outside a set `s`
has `Lᵖ` seminorm at most `μ(s)^(1/p) C`. -/
theorem eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero {E : Type*} [SeminormedAddGroup E] {f : α → E}
    {s : Set α} {C : ℝ} {p : ℝ≥0∞} (hf : AEStronglyMeasurable f μ)
    (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    eLpNorm f p μ ≤ μ s ^ p.toReal⁻¹ * ENNReal.ofReal C := by
  rw [mul_comm]
  refine eLpNorm_le_of_ae_eNorm_bound_of_ae_compl_eq_zero hf hfs (hfC.mono fun x hx ↦ ?_)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hx

/-- A function bounded by `C ≥ 0` almost everywhere and vanishing almost everywhere outside a set
`s` of finite measure has real `Lᵖ` norm at most `μ(s)^(1/p) C`. No measurability is needed, since
`lpNorm` vanishes on functions that are not almost everywhere strongly measurable. -/
theorem lpNorm_le_of_ae_bound_of_ae_compl_eq_zero {f : α → F} {s : Set α} {C : ℝ} {p : ℝ≥0∞}
    (hs : μ s ≠ ⊤) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) (hC : 0 ≤ C) (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    lpNorm f p μ ≤ (μ s ^ p.toReal⁻¹).toReal * C := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [lpNorm, ← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hs) ENNReal.ofReal_ne_top)
      (eLpNorm_le_of_ae_bound_of_ae_compl_eq_zero hf hfs hfC)
  · rw [lpNorm, eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.toReal_top]
    positivity

/-- The `Lᵖ(μ)` class of a function vanishing almost everywhere outside a set `s` of finite
measure and bounded by `C` almost everywhere has norm at most `μ(s)^(1/p) C`. -/
theorem MemLp.norm_toLp_le_of_ae_compl_eq_zero {f : α → F} {p : ℝ≥0∞} (hf : MemLp f p μ)
    {s : Set α} (hs : μ s ≠ ⊤) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ᵐ x ∂μ, ‖f x‖ ≤ C) :
    ‖hf.toLp f‖ ≤ (μ s ^ p.toReal⁻¹).toReal * C := by
  rw [Lp.norm_toLp]
  exact lpNorm_le_of_ae_bound_of_ae_compl_eq_zero hs hfs hC hfC

/-- Let `s ⊆ t`. If `f ∈ Lᵖ(μ|t)` vanishes almost everywhere off `s`, then every `g ∈ Lᵖ(μ|s)`
agreeing with `f` almost everywhere on `s` has the same norm as `f`. -/
theorem Lp.norm_eq_norm_of_ae_eq_restrict {s t : Set α} {p : ℝ≥0∞} (hst : s ⊆ t)
    {f : Lp F p (μ.restrict t)} {g : Lp F p (μ.restrict s)} (hgf : g =ᵐ[μ.restrict s] f)
    (hf : ∀ᵐ x ∂μ.restrict t, x ∉ s → f x = 0) : ‖g‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hgf, ← Measure.restrict_restrict_of_subset hst,
    eLpNorm_restrict_eq_of_ae_compl_eq_zero hf]

end MeasureTheory
