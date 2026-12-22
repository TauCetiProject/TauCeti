/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Weak-type `(1, 1)` operators vanish on null functions

This file provides the initial almost-everywhere vanishing and congruence ingredients for the
abstract extension step of Coifman and Weiss (1977) from atoms to `H¹_q(X)`. Any function
`g : X → F` whose positive superlevel sets `{x | t < ‖g x‖ₑ}` all have measure zero vanishes
almost everywhere. Consequently, any function `g` controlled by a weak-type `(1, 1)` bound
`t * μ {x | t < ‖g x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ` against a null function `f =ᵐ[μ] 0` satisfies
`g =ᵐ[μ] 0`, and any additive map `T : (X → E) →+ (X → F)` satisfying such a bound preserves
almost-everywhere equality.

## Main declarations

* `TauCeti.ae_eq_zero_of_forall_measure_lt_eNorm_eq_zero`: if `μ {x | t < ‖g x‖ₑ} = 0` for every
  `t > 0`, then `g =ᵐ[μ] 0`.
* `TauCeti.ae_eq_zero_of_weakType`: a weak-type `(1, 1)` bound forces `g =ᵐ[μ] 0` whenever
  `f =ᵐ[μ] 0`.
* `TauCeti.ae_eq_of_weakType`: an additive map satisfying a weak-type `(1, 1)` bound preserves
  almost-everywhere equality.

## References

* R. R. Coifman and G. Weiss, *Extensions of Hardy spaces and their use in analysis*, Bull. Amer.
  Math. Soc. **83** (1977), 569–645.
-/

public section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti

section WeakTypeZero

variable {X E F : Type*} [MeasurableSpace X] {μ : Measure X}

/-- If every positive superlevel set `{x | t < ‖g x‖ₑ}` has measure zero, then `g =ᵐ[μ] 0`. -/
theorem ae_eq_zero_of_forall_measure_lt_eNorm_eq_zero
    [TopologicalSpace F] [ENormedAddMonoid F]
    {g : X → F} (h : ∀ t : ℝ≥0, 0 < t → μ {x | (t : ℝ≥0∞) < ‖g x‖ₑ} = 0) :
    g =ᵐ[μ] 0 := by
  have hsub : ∀ n : ℕ, μ {x | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < ‖g x‖ₑ} = 0 := fun n ↦ by
    have hpos : (0 : ℝ≥0) < ((n + 1 : ℕ) : ℝ≥0)⁻¹ :=
      inv_pos.2 (Nat.cast_pos.2 (Nat.succ_pos n))
    simpa [ENNReal.coe_inv (Nat.cast_ne_zero.2 (Nat.succ_ne_zero n))] using h _ hpos
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_iUnion_null hsub)] with x hx
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (eNorm_ne_zero.2 hne)
  exact hx (mem_iUnion.2 ⟨n, lt_of_le_of_lt
    (ENNReal.inv_le_inv.2 (by exact_mod_cast Nat.le_succ n)) hn⟩)

/-- A function `g` satisfying a weak-type `(1, 1)` bound at all positive thresholds `t > 0`
against an almost-everywhere zero function `f =ᵐ[μ] 0` vanishes almost everywhere. -/
theorem ae_eq_zero_of_weakType
    [TopologicalSpace E] [ESeminormedAddMonoid E]
    [TopologicalSpace F] [ENormedAddMonoid F]
    {C₁ : ℝ≥0∞} {f : X → E} {g : X → F}
    (hweak : ∀ t : ℝ≥0, 0 < t →
      (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖g x‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    (hfae : f =ᵐ[μ] 0) : g =ᵐ[μ] 0 := by
  refine ae_eq_zero_of_forall_measure_lt_eNorm_eq_zero fun t ht ↦ ?_
  have hzero : ∫⁻ x, ‖f x‖ₑ ∂μ = 0 := by
    have h0e : (fun x ↦ ‖f x‖ₑ) =ᵐ[μ] fun _ ↦ 0 := hfae.mono fun x hx ↦ by simp [hx]
    rw [lintegral_congr_ae h0e, lintegral_zero]
  have hw := hweak t ht
  rw [hzero, mul_zero] at hw
  exact (mul_eq_zero.1 (le_antisymm hw bot_le)).resolve_left (ENNReal.coe_ne_zero.2 ht.ne')

/-- An additive map `T` satisfying a weak-type `(1, 1)` bound on `f₁ - f₂` at all positive
thresholds `t > 0` maps almost-everywhere equal functions to almost-everywhere equal functions. -/
theorem ae_eq_of_weakType
    [SeminormedAddGroup E] [NormedAddGroup F]
    {T : (X → E) →+ (X → F)} {C₁ : ℝ≥0∞} {f₁ f₂ : X → E}
    (hweak : ∀ t : ℝ≥0, 0 < t →
      (t : ℝ≥0∞) * μ {x | (t : ℝ≥0∞) < ‖T (f₁ - f₂) x‖ₑ} ≤ C₁ * ∫⁻ x, ‖(f₁ - f₂) x‖ₑ ∂μ)
    (hf : f₁ =ᵐ[μ] f₂) : T f₁ =ᵐ[μ] T f₂ := by
  have hsub : T (f₁ - f₂) =ᵐ[μ] 0 :=
    ae_eq_zero_of_weakType hweak (hf.mono fun x hx ↦ by simp [hx])
  exact hsub.mono fun x hx ↦ sub_eq_zero.1 (by simpa [map_sub] using hx)

end WeakTypeZero

end TauCeti
