/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Circle.Basic

/-!
# The constant mode in Ehrling's inequality on the circle

Ehrling's inequality on the circle (`TauCeti.CircleSobolev.exists_norm_inclusion_le`) bounds, for
`t < s` and `r ≤ s`, the `H^t` norm by `ε` times the `H^s` norm plus `C_ε` times the `H^r` norm.
The constant mode, the constant function `x`, i.e. the Fourier monomial `single 0 x`, has the same
norm `‖x‖` in every `H^s`, since its Sobolev weight is `1`, so on it the inequality reads
`‖x‖ ≤ ε ‖x‖ + C_ε ‖x‖`. Hence every admissible constant satisfies `C_ε ≥ 1 - ε`, and at `ε = 1/2`
one needs `C_ε ≥ 1/2`: the lower-order term cannot be dropped.
-/

public section

noncomputable section

namespace TauCeti.Examples.CircleEhrling

open TauCeti CircleSobolev

variable {r s t : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]

/-- On the constant mode every term of Ehrling's inequality on the circle is the norm of the
constant, so the constant `C` of the `H^r` term in an inequality
`‖a‖_{H^t} ≤ ε ‖a‖_{H^s} + C ‖a‖_{H^r}` satisfies `1 - ε ≤ C`. -/
theorem one_sub_le_of_forall_norm_inclusion_le (hrs : r ≤ s) (hts : t ≤ s) {ε C : ℝ}
    (h : ∀ a : CircleSobolev s E, ‖inclusion hts a‖ ≤ ε * ‖a‖ + C * ‖inclusion hrs a‖) :
    1 - ε ≤ C := by
  obtain ⟨x, hx⟩ := exists_norm_eq E zero_le_one
  have h₁ := h (single 0 x)
  simp only [inclusion_single, norm_single, weight_zero_right, hx, mul_one] at h₁
  linarith

/-- At `ε = 1/2`, the constant of the `H^r` term in Ehrling's inequality on the circle is at
least `1/2`. -/
theorem one_half_le_of_forall_norm_inclusion_le (hrs : r ≤ s) (hts : t ≤ s) {C : ℝ}
    (h : ∀ a : CircleSobolev s E, ‖inclusion hts a‖ ≤ 1 / 2 * ‖a‖ + C * ‖inclusion hrs a‖) :
    1 / 2 ≤ C := by
  linarith [one_sub_le_of_forall_norm_inclusion_le hrs hts h]

end TauCeti.Examples.CircleEhrling
