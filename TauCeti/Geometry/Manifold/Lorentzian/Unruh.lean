/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Imaginary periodicity of the complexified Rindler worldline

Analytic continuation of the constant-proper-acceleration hyperbola
`(t(τ), x(τ)) = (sinh(a τ) / a, cosh(a τ) / a)` to complex proper time `τ : ℂ`:
- `Rindler.timeC` and `Rindler.spaceC` define the complexified coordinates.
- `Rindler.worldlineC_antiperiodic_pi`: shifting `τ` by `(π / a) * I` negates both coordinates.
- `Rindler.worldlineC_periodic_two_pi`: shifting `τ` by `(2 * π / a) * I` leaves both invariant.
- `Rindler.period_ge`: no positive imaginary period of `spaceC` is shorter than `2 * π / a`.

The real-time kinematic identities (unit-speed future-timelike velocity and constant acceleration
norm) are intentionally omitted here to avoid overlap with the real-worldline PR (#59107) under
`LorentzianGeometry` §3.2.
-/

@[expose] public section

namespace Rindler

open Complex Real

variable {a : ℝ}

/-- The time coordinate of the worldline continued to complex proper time. -/
noncomputable def timeC (a : ℝ) (τ : ℂ) : ℂ := Complex.sinh (a * τ) / a

/-- The space coordinate of the worldline continued to complex proper time. -/
noncomputable def spaceC (a : ℝ) (τ : ℂ) : ℂ := Complex.cosh (a * τ) / a

/-- **Half a period negates the complexified worldline**: `timeC` and `spaceC` are antiperiodic
with antiperiod `(π / a) * I`. -/
lemma worldlineC_antiperiodic_pi (ha : a ≠ 0) :
    Function.Antiperiodic (timeC a) ((π / a : ℝ) * I) ∧
      Function.Antiperiodic (spaceC a) ((π / a : ℝ) * I) := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hpi : ((π / a : ℝ) : ℂ) * I = (a : ℂ)⁻¹ * (π * I) := by
    push_cast
    ring
  rw [hpi]
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
  · simpa [timeC, neg_div] using congrArg (· / (a : ℂ)) (Complex.sinh_antiperiodic.const_mul ha' τ)
  · simpa [spaceC, neg_div] using congrArg (· / (a : ℂ)) (Complex.cosh_antiperiodic.const_mul ha' τ)

/-- **The worldline is periodic in imaginary proper time** with period `(2 * π / a) * I`. -/
lemma worldlineC_periodic_two_pi (ha : a ≠ 0) :
    Function.Periodic (timeC a) ((2 * π / a : ℝ) * I) ∧
      Function.Periodic (spaceC a) ((2 * π / a : ℝ) * I) := by
  have h2 : ((2 * π / a : ℝ) : ℂ) * I = 2 * ((π / a : ℝ) * I) := by
    push_cast
    ring
  rw [h2]
  exact ⟨(worldlineC_antiperiodic_pi ha).1.periodic_two_mul,
    (worldlineC_antiperiodic_pi ha).2.periodic_two_mul⟩

/-- **No positive imaginary period of `spaceC` is shorter than `2π / a`.** -/
lemma period_ge (ha : 0 < a) {β : ℝ} (hβ : 0 < β)
    (hper : Function.Periodic (spaceC a) (β * I)) :
    2 * π / a ≤ β := by
  have h₂ := hper 0
  simp only [spaceC, zero_add, mul_zero, Complex.cosh_zero] at h₂
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hc : Complex.cosh (a * (β * I)) = 1 := by
    field_simp at h₂
    rw [← mul_assoc]
    exact h₂
  have hcos : Real.cos (a * β) = 1 := by
    have h : Complex.cosh (a * (β * I)) = (Real.cos (a * β) : ℂ) := by
      rw [show (a : ℂ) * (β * I) = ((a * β : ℝ) : ℂ) * I by push_cast; ring,
        Complex.cosh_mul_I, Complex.ofReal_cos]
    rw [h] at hc
    exact_mod_cast hc
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).1 hcos
  have hpos : 0 < (n : ℝ) := by
    by_contra h
    replace h := not_lt.mp h
    nlinarith [Real.pi_pos, mul_pos ha hβ]
  have hn1 : (1 : ℝ) ≤ n := by
    have h : (0 : ℤ) < n := by exact_mod_cast hpos
    exact_mod_cast (show (1 : ℤ) ≤ n from h)
  rw [div_le_iff₀ ha]
  nlinarith [Real.pi_pos]

end Rindler
