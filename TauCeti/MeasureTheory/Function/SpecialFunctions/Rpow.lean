/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Measurability of the base of a real power

Two functions `f * a ^ σ₁` and `f * a ^ σ₂` with `σ₁ ≠ σ₂` determine `a` wherever `f` does not
vanish. So a.e. measurability of the two products gives an a.e. measurable version of `a` there,
although neither `f` nor `a` is assumed to be measurable.

## Main result

* `TauCeti.exists_aemeasurable_eq_of_mul_rpow`: the a.e. measurable version of `a`.
-/

public section

open MeasureTheory

namespace TauCeti

/-- If `f * a ^ σ₁` and `f * a ^ σ₂` are a.e. measurable for some `σ₁ ≠ σ₂`, then the nonnegative
function `a` agrees almost everywhere where `f` does not vanish with an a.e. measurable function. -/
theorem exists_aemeasurable_eq_of_mul_rpow {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f a : X → ℝ} (ha : 0 ≤ᵐ[ν] a) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≠ σ₂)
    (h₁ : AEMeasurable (fun x ↦ f x * a x ^ σ₁) ν) (h₂ : AEMeasurable (fun x ↦ f x * a x ^ σ₂) ν) :
    ∃ b : X → ℝ, AEMeasurable b ν ∧ ∀ᵐ x ∂ν, f x ≠ 0 → b x = a x := by
  have hσ' : σ₂ - σ₁ ≠ 0 := sub_ne_zero.2 hσ.symm
  refine ⟨fun x ↦ (f x * a x ^ σ₂ / (f x * a x ^ σ₁)) ^ (σ₂ - σ₁)⁻¹, (h₂.div h₁).pow_const _, ?_⟩
  filter_upwards [ha] with x hx hf
  rw [mul_div_mul_left _ _ hf]
  rcases hx.eq_or_lt with h0 | hpos
  · -- One of the two exponents is nonzero, so the quotient is `0`.
    rw [Pi.zero_apply] at h0
    rcases eq_or_ne σ₁ 0 with rfl | h
    · simp [← h0, hσ.symm]
    · simp [← h0, h, hσ']
  · rw [← Real.rpow_sub hpos, Real.rpow_rpow_inv hpos.le hσ']

end TauCeti
