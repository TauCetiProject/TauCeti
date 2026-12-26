/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

import TauCeti.MeasureTheory.Function.EssSup.Basic

/-!
# Almost-everywhere vanishing and congruence from superlevel sets

This file characterizes almost-everywhere vanishing of an extended-normed function in terms of the
measures of its positive superlevel sets `{x | t < ‖g x‖ₑ}`, and deduces almost-everywhere
vanishing and congruence under weak-type `(1, 1)` bounds against a Lebesgue integral across
independent input and output measure spaces.

## Main declarations

* `TauCeti.ae_eq_zero_iff_forall_measure_lt_eNorm_eq_zero`: `g =ᵐ[μ] 0` if and only if
  `μ {x | t < ‖g x‖ₑ} = 0` for every `t > 0`.
* `TauCeti.ae_eq_zero_of_forall_mul_measure_lt_eNorm_le_lintegral`: if
  `t * ν {y | t < ‖g y‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ ∂μ` for every `t > 0` and `f =ᵐ[μ] 0`, then
  `g =ᵐ[ν] 0`.
* `TauCeti.ae_eq_of_forall_mul_measure_lt_eNorm_sub_le_lintegral`: if
  `t * ν {y | t < ‖g₁ y - g₂ y‖ₑ} ≤ A * ∫⁻ x, ‖f₁ x - f₂ x‖ₑ ∂μ` for every `t > 0` and
  `f₁ =ᵐ[μ] f₂`, then `g₁ =ᵐ[ν] g₂`.
-/

public section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti

section SuperlevelZero

variable {X Y E F : Type*} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

/-- A function `g` vanishes almost everywhere if and only if every positive superlevel set
`{x | t < ‖g x‖ₑ}` has measure zero. -/
theorem ae_eq_zero_iff_forall_measure_lt_eNorm_eq_zero
    [TopologicalSpace F] [ENormedAddMonoid F] {g : X → F} :
    g =ᵐ[μ] 0 ↔ ∀ t : ℝ≥0, 0 < t → μ {x | (t : ℝ≥0∞) < ‖g x‖ₑ} = 0 := by
  refine ⟨fun hg t _ ↦
      measure_eq_zero_iff_ae_notMem.2 (hg.mono fun x hx hlt ↦ by simp [hx] at hlt), fun h ↦ ?_⟩
  have hle : ∀ᵐ x ∂μ, ‖g x‖ₑ ≤ 0 :=
    ae_le_of_forall_nnreal_measure_setOf_lt_ne_zero fun c hc ↦ by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp
      · exact (hc (h c (pos_iff_ne_zero.2 hc0))).elim
  exact hle.mono fun x hx ↦ eNorm_eq_zero.1 (le_antisymm hx bot_le)

/-- If `t * ν {y | t < ‖g y‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ ∂μ` for every `t > 0` and `f =ᵐ[μ] 0`, then
`g =ᵐ[ν] 0`. -/
theorem ae_eq_zero_of_forall_mul_measure_lt_eNorm_le_lintegral
    [TopologicalSpace E] [ESeminormedAddMonoid E]
    [TopologicalSpace F] [ENormedAddMonoid F]
    {A : ℝ≥0∞} {f : X → E} {g : Y → F}
    (hweak : ∀ t : ℝ≥0, 0 < t →
      (t : ℝ≥0∞) * ν {y | (t : ℝ≥0∞) < ‖g y‖ₑ} ≤ A * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hfae : f =ᵐ[μ] 0) : g =ᵐ[ν] 0 := by
  refine ae_eq_zero_iff_forall_measure_lt_eNorm_eq_zero.2 fun t ht ↦ ?_
  have hzero : ∫⁻ x, ‖f x‖ₑ ∂μ = 0 :=
    lintegral_eq_zero_of_ae_eq_zero (hfae.mono fun x hx ↦ by simp [hx])
  have hw := hweak t ht
  rw [hzero, mul_zero] at hw
  exact (mul_eq_zero.1 (le_antisymm hw bot_le)).resolve_left (ENNReal.coe_ne_zero.2 ht.ne')

/-- If `t * ν {y | t < ‖g₁ y - g₂ y‖ₑ} ≤ A * ∫⁻ x, ‖f₁ x - f₂ x‖ₑ ∂μ` for every `t > 0` and
`f₁ =ᵐ[μ] f₂`, then `g₁ =ᵐ[ν] g₂`. -/
theorem ae_eq_of_forall_mul_measure_lt_eNorm_sub_le_lintegral
    [SeminormedAddGroup E] [NormedAddGroup F]
    {A : ℝ≥0∞} {f₁ f₂ : X → E} {g₁ g₂ : Y → F}
    (hweak : ∀ t : ℝ≥0, 0 < t →
      (t : ℝ≥0∞) * ν {y | (t : ℝ≥0∞) < ‖g₁ y - g₂ y‖ₑ} ≤ A * ∫⁻ x, ‖f₁ x - f₂ x‖ₑ ∂μ)
    (hf : f₁ =ᵐ[μ] f₂) : g₁ =ᵐ[ν] g₂ := by
  have hsub : g₁ - g₂ =ᵐ[ν] 0 :=
    ae_eq_zero_of_forall_mul_measure_lt_eNorm_le_lintegral (f := f₁ - f₂) hweak hf.sub_eq
  exact Filter.eventuallyEq_iff_sub.mpr hsub

end SuperlevelZero

end TauCeti
