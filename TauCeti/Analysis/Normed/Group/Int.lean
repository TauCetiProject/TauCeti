/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# The sup norm of an integer vector

The norm on `ℤ` is the restriction of the norm on `ℝ` (`Int.norm_cast_real`), and more generally of
the norm on any seminormed ring `α` with `‖1‖ = 1` and `‖n • a‖ = ‖n‖ * ‖a‖` for `n : ℤ`.
Coordinatewise, the sup norm of an integer vector `z : ι → ℤ` is the sup norm of the vector over
`α` with the same coordinates (`TauCeti.pi_norm_intCast`). A nonzero integer vector has sup norm at
least `1` (`TauCeti.one_le_pi_norm_of_ne_zero`).
-/

public section

namespace TauCeti

/-- The sup norm of an integer vector is the sup norm of its cast to a vector over any seminormed
ring in which the norm of an integer cast is its absolute value, such as `ℝ`, `ℂ`, or `ℤ` itself. -/
theorem pi_norm_intCast {ι α : Type*} [Fintype ι] [SeminormedRing α] [NormOneClass α]
    [NormSMulClass ℤ α] (z : ι → ℤ) : ‖fun i ↦ (z i : α)‖ = ‖z‖ := by
  have h (n : ℤ) : ‖(n : α)‖₊ = ‖n‖₊ := by
    ext
    simp [norm_intCast_eq_abs_mul_norm_one, Int.norm_eq_abs]
  simp only [Pi.norm_def, h]

/-- A nonzero integer vector has sup norm at least `1`. -/
theorem one_le_pi_norm_of_ne_zero {ι : Type*} [Fintype ι] {z : ι → ℤ} (hz : z ≠ 0) :
    1 ≤ ‖z‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  refine le_trans ?_ (norm_le_pi_norm z i)
  rw [Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hi

end TauCeti
