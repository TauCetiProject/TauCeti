/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Imaginary periods of the complexified hyperbola

The hyperbola `(sinh (a τ) / a, cosh (a τ) / a)` for complex `τ`:

* `hyperbolaTimeC a τ` and `hyperbolaSpaceC a τ` are its two coordinates.
* `hyperbolaC_antiperiodic_pi`: shifting `τ` by `(π / a) * I` negates both coordinates.
* `hyperbolaC_periodic_two_pi`: shifting `τ` by `(2 * π / a) * I` leaves both unchanged.
* `hyperbolaSpaceC_period_ge`: no positive imaginary period of `hyperbolaSpaceC a` is shorter
  than `2 * π / a`.
-/

@[expose] public section

namespace TauCeti

open Complex Real

variable {a : ℝ}

/-- The first coordinate `sinh (a τ) / a` of the hyperbola, for complex `τ`. -/
noncomputable def hyperbolaTimeC (a : ℝ) (τ : ℂ) : ℂ := Complex.sinh (a * τ) / a

/-- The second coordinate `cosh (a τ) / a` of the hyperbola, for complex `τ`. -/
noncomputable def hyperbolaSpaceC (a : ℝ) (τ : ℂ) : ℂ := Complex.cosh (a * τ) / a

/-- Both coordinates of the complexified hyperbola are antiperiodic with antiperiod
`(π / a) * I`. -/
lemma hyperbolaC_antiperiodic_pi :
    Function.Antiperiodic (hyperbolaTimeC a) ((π / a : ℝ) * I) ∧
      Function.Antiperiodic (hyperbolaSpaceC a) ((π / a : ℝ) * I) := by
  rcases eq_or_ne a 0 with rfl | ha
  · refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩ <;> simp [hyperbolaTimeC, hyperbolaSpaceC]
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have hpi : ((π / a : ℝ) : ℂ) * I = (a : ℂ)⁻¹ * (π * I) := by
    push_cast
    ring
  rw [hpi]
  refine ⟨fun τ ↦ ?_, fun τ ↦ ?_⟩
  · simpa [hyperbolaTimeC, neg_div] using
      congrArg (· / (a : ℂ)) (Complex.sinh_antiperiodic.const_mul ha' τ)
  · simpa [hyperbolaSpaceC, neg_div] using
      congrArg (· / (a : ℂ)) (Complex.cosh_antiperiodic.const_mul ha' τ)

/-- Both coordinates of the complexified hyperbola are periodic with period `(2 * π / a) * I`. -/
lemma hyperbolaC_periodic_two_pi :
    Function.Periodic (hyperbolaTimeC a) ((2 * π / a : ℝ) * I) ∧
      Function.Periodic (hyperbolaSpaceC a) ((2 * π / a : ℝ) * I) := by
  have h2 : ((2 * π / a : ℝ) : ℂ) * I = 2 * ((π / a : ℝ) * I) := by
    push_cast
    ring
  rw [h2]
  exact ⟨hyperbolaC_antiperiodic_pi.1.periodic_two_mul,
    hyperbolaC_antiperiodic_pi.2.periodic_two_mul⟩

/-- No positive imaginary period of `hyperbolaSpaceC a` is shorter than `2 * π / a`. -/
lemma hyperbolaSpaceC_period_ge {β : ℝ} (hβ : 0 < β)
    (hper : Function.Periodic (hyperbolaSpaceC a) (β * I)) :
    2 * π / a ≤ β := by
  rcases le_or_gt a 0 with ha | ha
  · exact (div_nonpos_of_nonneg_of_nonpos (by positivity) ha).trans hβ.le
  have h₂ := hper 0
  simp only [hyperbolaSpaceC, zero_add, mul_zero, Complex.cosh_zero] at h₂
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

end TauCeti
