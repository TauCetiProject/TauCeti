/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Lower integrals of functions controlled on their support

This file collects lower Lebesgue integral facts about a function in terms of its support.

## Positive integrals and non-concentration on zero sets

For a zero or probability measure, a function with positive lower Lebesgue integral
has a zero set of mass strictly less than one. In particular, no zero of the function
can carry all the mass. No measurability assumption on the function is needed.

## Functions vanishing outside a set

If `f` vanishes almost everywhere outside a set `s`, its lower integral over `s` equals its lower
integral over the whole space (`MeasureTheory.setLIntegral_eq_lintegral_of_ae_compl_eq_zero`).
Neither `f` nor `s` need be measurable.
If `f` vanishes at every point of `s` outside a set `t`, its lower integral over `s` is at most
that over `t` (`MeasureTheory.setLIntegral_le_of_inter_support_subset`); here neither `f`, `s`
nor `t` need be measurable.

## Norm-bounded functions supported in a set

A function supported in a measurable set `s` and bounded in norm by `ε` has lower integral of its
norm at most `ε μ(s)` (`MeasureTheory.lintegral_enorm_le_ofReal_mul_measure`).

## Cut-off functions

Multiplying a function `u` by a scalar cutoff `χ` with `‖χ‖ ≤ M` almost everywhere on a set `s`
and `‖χ‖ = 0` almost everywhere outside `s` gives `∫⁻ ‖χ • u‖ₑ ≤ M ∫⁻_s ‖u‖ₑ`
(`TauCeti.lintegral_enorm_smul_le_mul_setLIntegral`). Neither `s`, `χ` nor `u` need be
measurable: for a nonmeasurable function the Lebesgue integral `∫⁻` of its extended norm is the
lower integral (the supremum over measurable minorants), and the statement is about these lower
integrals. For an a.e.-strongly measurable `f`, `∫⁻ ‖f‖ₑ` is the `L¹` seminorm `eLpNorm f 1 μ`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsZeroOrProbabilityMeasure μ]

/-- For a zero or probability measure, a function with positive lower Lebesgue integral
has a zero set of mass less than one. -/
theorem measure_compl_support_lt_one_of_lintegral_pos {f : α → ℝ≥0∞}
    (h : 0 < ∫⁻ u, f u ∂μ) : μ (Function.support f)ᶜ < 1 := by
  obtain ⟨g, hg, hgf, hfg⟩ := exists_measurable_le_lintegral_eq μ f
  have hpos := (lintegral_pos_iff_support hg).1 (hfg ▸ h)
  refine lt_of_le_of_lt (measure_mono ?_) (by
    simpa using prob_compl_lt_one_sub_of_lt_prob hpos (measurableSet_support hg))
  intro x hx
  simp only [Set.mem_compl_iff, Function.mem_support, not_not] at hx ⊢
  exact le_antisymm ((hgf x).trans_eq hx) bot_le

/-- For a zero or probability measure, a zero of a function with positive lower Lebesgue integral
has mass less than one. -/
theorem measure_singleton_lt_one_of_lintegral_pos {f : α → ℝ≥0∞} {a : α}
    (ha : f a = 0) (h : 0 < ∫⁻ u, f u ∂μ) : μ {a} < 1 := by
  refine lt_of_le_of_lt (measure_mono ?_) (μ.measure_compl_support_lt_one_of_lintegral_pos h)
  simpa [Function.support] using ha

end MeasureTheory.Measure

namespace MeasureTheory

/-- If `f` vanishes at `μ`-almost every point outside a set `s`, its set lower Lebesgue integral on
`s` equals its ambient lower Lebesgue integral. Neither `f` nor `s` needs to be measurable. This is
the lower-integral counterpart of Mathlib's `setIntegral_eq_integral_of_ae_compl_eq_zero`. -/
theorem setLIntegral_eq_lintegral_of_ae_compl_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ≥0∞} (hf : ∀ᵐ x ∂μ, x ∉ s → f x = 0) :
    ∫⁻ x in s, f x ∂μ = ∫⁻ x, f x ∂μ :=
  le_antisymm (setLIntegral_le_lintegral s f) <|
    (lintegral_mono_ae (hf.mono fun x hx ↦ by by_cases h : x ∈ s <;> simp [h, hx])).trans
      (lintegral_indicator_le f s)

/-- If `f` vanishes at every point of `s` outside a set `t`, its lower integral over `s` is at most
its lower integral over `t`. Neither `f`, `s` nor `t` needs to be measurable. -/
theorem setLIntegral_le_of_inter_support_subset {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} {f : α → ℝ≥0∞} (hst : s ∩ Function.support f ⊆ t) :
    ∫⁻ x in s, f x ∂μ ≤ ∫⁻ x in t, f x ∂μ := by
  rw [← iSup_lintegral_measurable_le_eq_lintegral]
  refine iSup₂_le fun g hg ↦ iSup_le fun hgf ↦ ?_
  -- A measurable minorant `g` of `f` is supported in `support f`, so `support g ∩ s ⊆ t`.
  have hsupp : Function.support g ∩ s ⊆ Function.support g ∩ t := fun x ⟨hx0, hxs⟩ ↦
    ⟨hx0, hst ⟨hxs, fun h ↦ hx0 (le_antisymm (h ▸ hgf x) zero_le)⟩⟩
  calc ∫⁻ x, g x ∂μ.restrict s = ∫⁻ x in Function.support g ∩ s, g x ∂μ := by
        rw [← Measure.restrict_restrict (measurableSet_support hg),
          setLIntegral_eq_of_support_subset subset_rfl]
    _ ≤ ∫⁻ x in Function.support g ∩ t, g x ∂μ := lintegral_mono_set hsupp
    _ = ∫⁻ x, g x ∂μ.restrict t := by
        rw [← Measure.restrict_restrict (measurableSet_support hg),
          setLIntegral_eq_of_support_subset subset_rfl]
    _ ≤ ∫⁻ x in t, f x ∂μ := lintegral_mono hgf

/-- A function supported in a measurable set `s` and bounded in norm by `ε` has
`∫⁻ ‖f‖ₑ ∂μ ≤ ε μ(s)`. -/
theorem lintegral_enorm_le_ofReal_mul_measure {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] (μ : Measure α) {f : α → G} {s : Set α} (hs : MeasurableSet s)
    (hfs : Function.support f ⊆ s) {ε : ℝ} (hf : ∀ x, ‖f x‖ ≤ ε) :
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal ε * μ s := by
  rw [← lintegral_indicator_const hs]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hf x)
  · rw [Function.notMem_support.1 fun h => hx (hfs h), ← ofReal_norm, norm_zero,
      ENNReal.ofReal_zero]
    exact zero_le

end MeasureTheory

namespace TauCeti

open MeasureTheory Set
open scoped NNReal

/-- Multiplying by a cutoff `χ` whose seminorm is almost everywhere at most `M` on `s` and zero
outside `s` bounds the Lebesgue integral of the extended norm by `M` times that over `s`:
`∫⁻ ‖χ • u‖ₑ ≤ M ∫⁻_s ‖u‖ₑ`. Neither `s` nor the functions need be measurable; for nonmeasurable
functions both integrals are lower integrals. -/
theorem lintegral_enorm_smul_le_mul_setLIntegral {α 𝕜 E : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} [SeminormedAddGroup 𝕜] [SeminormedAddGroup E]
    [SMulZeroClass 𝕜 E] [IsBoundedSMul 𝕜 E] {χ : α → 𝕜} {M : ℝ≥0}
    (hχ : ∀ᵐ x ∂μ, ‖χ x‖₊ ≤ s.indicator (fun _ => M) x) (u : α → E) :
    ∫⁻ x, ‖χ x • u x‖ₑ ∂μ ≤ M * ∫⁻ x in s, ‖u x‖ₑ ∂μ := by
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine (lintegral_mono_ae (hχ.mono fun x hx => eNorm_smul_le.trans ?_)).trans
    (lintegral_indicator_le _ s)
  by_cases hxs : x ∈ s
  · rw [indicator_of_mem hxs] at hx ⊢
    gcongr
    exact eNorm_le_coe.2 hx
  · rw [indicator_of_notMem hxs, nonpos_iff_eq_zero] at hx
    simp [eNorm_eq_nnNorm, hx]

end TauCeti
