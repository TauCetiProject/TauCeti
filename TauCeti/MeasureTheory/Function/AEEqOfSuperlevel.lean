/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Almost-everywhere vanishing and congruence from superlevel sets

This file characterizes almost-everywhere vanishing of an extended-normed function in terms of the
measures of its positive superlevel sets `{x | t < ‖g x‖ₑ}`, and deduces almost-everywhere
vanishing and congruence under weak-type `(1, 1)` bounds against a Lebesgue integral.

## Main declarations

* `TauCeti.ae_eq_zero_iff_forall_measure_lt_eNorm_eq_zero`: `g =ᵐ[μ] 0` if and only if
  `μ {x | t < ‖g x‖ₑ} = 0` for every `t > 0`.
* `TauCeti.ae_eq_zero_of_forall_mul_measure_lt_eNorm_le_lintegral`: if
  `t * μ {x | t < ‖g x‖ₑ} ≤ ∫⁻ x, ‖f x‖ₑ ∂μ` for every `t > 0` and `f =ᵐ[μ] 0`, then
  `g =ᵐ[μ] 0`.
* `TauCeti.ae_eq_of_forall_mul_measure_lt_eNorm_sub_le_lintegral`: if
  `t * μ {x | t < ‖g₁ x - g₂ x‖ₑ} ≤ ∫⁻ x, ‖f₁ x - f₂ x‖ₑ ∂μ` for every `t > 0` and
  `f₁ =ᵐ[μ] f₂`, then `g₁ =ᵐ[μ] g₂`.
-/

public section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti

section SuperlevelZero

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}

/-- A function `g` vanishes almost everywhere if and only if every positive superlevel set
`{x | t < ‖g x‖ₑ}` has measure zero. -/
theorem ae_eq_zero_iff_forall_measure_lt_eNorm_eq_zero
    [TopologicalSpace F] [ENormedAddMonoid F] {g : X → F} :
    g =ᵐ[μ] 0 ↔ ∀ t : ℝ≥0, 0 < t → μ {x | (t : ℝ≥0∞) < ‖g x‖ₑ} = 0 := by
  refine ⟨fun hg t _ ↦
      measure_eq_zero_iff_ae_notMem.2 (hg.mono fun x hx hlt ↦ by simp [hx] at hlt), fun h ↦ ?_⟩
  have hsub : ∀ n : ℕ, μ {x | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < ‖g x‖ₑ} = 0 := fun n ↦ by
    have hpos : (0 : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0)⁻¹ :=
      inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos n))
    simpa [ENNReal.coe_inv (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))] using h _ hpos
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hsub)] with x hx
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (eNorm_ne_zero.2 hne)
  exact hx (mem_iUnion.2 ⟨n, lt_of_le_of_lt
    (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ n)) hn⟩)

/-- If `t * μ {x | t < ‖g x‖ₑ} ≤ ∫⁻ x, ‖f x‖ₑ ∂μ` for every `t > 0` and `f =ᵐ[μ] 0`, then
`g =ᵐ[μ] 0`. -/
theorem ae_eq_zero_of_forall_mul_measure_lt_eNorm_le_lintegral
    [TopologicalSpace E] [ESeminormedAddMonoid E]
    [TopologicalSpace F] [ENormedAddMonoid F]
    {f : X → E} {g : X → F}
    (hweak : ∀ t : ℝ≥0, 0 < t →
      (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖g x‖ₑ} ≤ ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hfae : f =ᵐ[μ] 0) : g =ᵐ[μ] 0 := by
  refine ae_eq_zero_iff_forall_measure_lt_eNorm_eq_zero.2 fun t ht ↦ ?_
  have hzero : ∫⁻ x, ‖f x‖ₑ ∂μ = 0 := by
    have h0e : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] fun _ ↦ 0 := hfae.mono fun x hx ↦ by simp [hx]
    rw [lintegral_congr_ae h0e, lintegral_zero]
  have hw := hweak t ht
  rw [hzero] at hw
  exact (mul_eq_zero.1 (le_antisymm hw bot_le)).resolve_left (ENNReal.coe_ne_zero.2 ht.ne')

/-- If `t * μ {x | t < ‖g₁ x - g₂ x‖ₑ} ≤ ∫⁻ x, ‖f₁ x - f₂ x‖ₑ ∂μ` for every `t > 0` and
`f₁ =ᵐ[μ] f₂`, then `g₁ =ᵐ[μ] g₂`. -/
theorem ae_eq_of_forall_mul_measure_lt_eNorm_sub_le_lintegral
    [SeminormedAddGroup E] [NormedAddGroup F]
    {f₁ f₂ : X → E} {g₁ g₂ : X → F}
    (hweak : ∀ t : ℝ≥0, 0 < t →
      (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖g₁ x - g₂ x‖ₑ} ≤ ∫⁻ x, ‖f₁ x - f₂ x‖ₑ ∂μ)
    (hf : f₁ =ᵐ[μ] f₂) : g₁ =ᵐ[μ] g₂ := by
  have hsub : g₁ - g₂ =ᵐ[μ] 0 :=
    ae_eq_zero_of_forall_mul_measure_lt_eNorm_le_lintegral (f := f₁ - f₂)
      hweak (hf.mono fun x hx ↦ by simp [hx])
  exact hsub.mono fun x hx ↦ sub_eq_zero.1 hx

end SuperlevelZero

end TauCeti
