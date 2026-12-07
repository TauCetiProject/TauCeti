/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Half-sum and half-difference phases on the circle

The map `(α, γ) ↦ (e^{i(α + γ)/2}, e^{i(α - γ)/2})` sends the rectangle
`[0, 2π) × [-2π, 2π)` bijectively onto `Circle × Circle`. The product of the two phases is
`e^{iα}`, which determines `α ∈ [0, 2π)`; the first phase then determines `γ / 2 ∈ [-π, π)`.
This is the phase part of Euler coordinates on `SU(2)` and on `SU(1, 1)`, whose Euler elements
have the two phases as the arguments of their top-row entries.

## Main results

* `Circle.exists_exp_add_half_and_sub_half`, `Circle.injOn_exp_add_half_sub_half`,
  `Circle.bijOn_exp_add_half_sub_half`: the half-sum and half-difference phase map is a bijection
  from `[0, 2π) × [-2π, 2π)` onto `Circle × Circle`.

The argument is ported from lean-SFVK, `SFVKMathlib/Analysis/Complex/EulerPhases.lean`.
-/

public section

open Set Real

namespace Circle

/-- `γ / 2 ∈ [-π, π)` exactly when `γ ∈ [-2π, 2π)`. -/
private theorem half_mem_Ico_neg_pi_pi {γ : ℝ} :
    γ / 2 ∈ Ico (-π) π ↔ γ ∈ Ico (-(2 * π)) (2 * π) := by
  simp only [mem_Ico]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- **The half-angle phases are onto.** Every pair of phases is attained by a half-sum and a
half-difference of angles `α ∈ [0, 2π)`, `γ ∈ [-2π, 2π)`. -/
theorem exists_exp_add_half_and_sub_half (z w : Circle) :
    ∃ α ∈ Ico 0 (2 * π), ∃ γ ∈ Ico (-(2 * π)) (2 * π),
      exp ((α + γ) / 2) = z ∧ exp ((α - γ) / 2) = w := by
  have hexp (l : ℝ) (u : Circle) : ∃ x ∈ Ico l (l + 2 * π), exp x = u := by
    obtain ⟨x, hx, heq⟩ := periodic_exp.exists_mem_Ico two_pi_pos (Complex.arg u) l
    exact ⟨x, hx, heq.symm.trans (exp_arg u)⟩
  -- The product `z w` fixes `α`; then `z / e^{iα/2}` fixes `γ / 2 ∈ [-π, π)`.
  obtain ⟨α, hα, hzw⟩ := hexp 0 (z * w)
  obtain ⟨δ, hδ, hδz⟩ := hexp (-π) (z / exp (α / 2))
  have hA : exp ((α + 2 * δ) / 2) = z := by
    rw [add_div, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0), exp_add, hδz,
      mul_div_cancel]
  have hsum : (α - 2 * δ) / 2 + (α + 2 * δ) / 2 = α := by ring
  have hB : exp ((α - 2 * δ) / 2) = w := by
    apply mul_right_cancel (b := z)
    rw [← hA, ← exp_add, hsum, hzw, hA, mul_comm]
  refine ⟨α, by simpa only [zero_add] using hα, 2 * δ, ?_, hA, hB⟩
  apply half_mem_Ico_neg_pi_pi.mp
  rw [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  simpa only [two_mul π, neg_add_cancel_left] using hδ

/-- **The half-angle phases are injective** on `[0, 2π) × [-2π, 2π)`: the half-sum and
half-difference phases determine both angles. -/
theorem injOn_exp_add_half_sub_half :
    InjOn (fun p : ℝ × ℝ ↦ (exp ((p.1 + p.2) / 2), exp ((p.1 - p.2) / 2)))
      (Ico 0 (2 * π) ×ˢ Ico (-(2 * π)) (2 * π)) := by
  rintro ⟨α, γ⟩ h ⟨α', γ'⟩ h' heq
  obtain ⟨hα, hγ⟩ := mem_prod.mp h
  obtain ⟨hα', hγ'⟩ := mem_prod.mp h'
  have hpA : exp ((α + γ) / 2) = exp ((α' + γ') / 2) := congrArg Prod.fst heq
  have hpB : exp ((α - γ) / 2) = exp ((α' - γ') / 2) := congrArg Prod.snd heq
  -- The product of the two phases is `e^{iα}`.
  have hsum (a c : ℝ) : (a + c) / 2 + (a - c) / 2 = a := by ring
  have hαeq : α = α' := exp_injOn_Ico (by simp) hα hα' (by
    rw [← hsum α γ, exp_add, hpA, hpB, ← exp_add, hsum])
  subst α'
  have hδ : γ / 2 = γ' / 2 :=
    exp_injOn_Ico (a := -π) (b := π) (by rw [sub_neg_eq_add, two_mul])
      (half_mem_Ico_neg_pi_pi.mpr hγ) (half_mem_Ico_neg_pi_pi.mpr hγ')
      (by simpa only [add_div, exp_add, mul_right_inj] using hpA)
  exact Prod.ext rfl (by linarith)

/-- **The half-angle phase map is a bijection** from `[0, 2π) × [-2π, 2π)` onto
`Circle × Circle`. -/
theorem bijOn_exp_add_half_sub_half :
    BijOn (fun p : ℝ × ℝ ↦ (exp ((p.1 + p.2) / 2), exp ((p.1 - p.2) / 2)))
      (Ico 0 (2 * π) ×ˢ Ico (-(2 * π)) (2 * π)) univ := by
  refine ⟨mapsTo_univ _ _, injOn_exp_add_half_sub_half, fun p _ ↦ ?_⟩
  obtain ⟨α, hα, γ, hγ, hz, hw⟩ := exists_exp_add_half_and_sub_half p.1 p.2
  exact ⟨(α, γ), mem_prod.mpr ⟨hα, hγ⟩, Prod.ext hz hw⟩

end Circle
