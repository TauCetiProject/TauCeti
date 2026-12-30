/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Rotating one real line of the complex plane onto another

Two distinct real lines `ℝ p₀` and `ℝ p₁` through the origin of `ℂ` differ by a rotation through an
angle in `(0, π)` (`Complex.exists_exp_mul_I_mul_eq_smul_of_linearIndependent`). At a transverse
intersection point of two curves this is the angle from the first tangent line to the second.
-/

public section

open ComplexConjugate Set

namespace Complex

/-- If `p₀` and `p₁` are linearly independent over `ℝ`, a rotation through an angle in `(0, π)`
takes the real line of `p₀` to that of `p₁`. -/
theorem exists_exp_mul_I_mul_eq_smul_of_linearIndependent {p₀ p₁ : ℂ}
    (hp : LinearIndependent ℝ ![p₀, p₁]) :
    ∃ κ ∈ Ioo 0 Real.pi, ∃ r : ℝ, r ≠ 0 ∧ exp (κ * I) * p₀ = r • p₁ := by
  have h₀ : p₀ ≠ 0 := by simpa using hp.ne_zero 0
  have him := TauCeti.linearIndependent_pair_iff_im_conj_mul_ne_zero.1 hp
  -- the sign makes the argument positive
  obtain ⟨σ, hσ, hσi⟩ : ∃ σ : ℝ, σ ≠ 0 ∧ 0 < ((σ : ℂ) * (conj p₀ * p₁)).im := by
    rcases him.lt_or_gt with h | h
    · exact ⟨-1, by simp, by rw [im_ofReal_mul]; linarith⟩
    · exact ⟨1, by simp, by rwa [im_ofReal_mul, one_mul]⟩
  set ζ : ℂ := σ * (conj p₀ * p₁) with hζ_def
  have hζ : ζ ≠ 0 := fun h ↦ by simp [h] at hσi
  have hn : (‖ζ‖ : ℂ) ≠ 0 := by simpa using hζ
  refine ⟨ζ.arg, ⟨arg_pos_of_im_pos hσi, arg_lt_pi_iff.2 (.inr hσi.ne')⟩,
    ‖ζ‖⁻¹ * σ * ‖p₀‖ ^ 2, by positivity, ?_⟩
  rw [← mul_right_inj' hn, ← mul_assoc, norm_mul_exp_arg_mul_I, real_smul]
  push_cast
  rw [← conj_mul', mul_assoc (‖ζ‖ : ℂ)⁻¹, mul_assoc (‖ζ‖ : ℂ)⁻¹, mul_inv_cancel_left₀ hn, hζ_def]
  ring

end Complex
