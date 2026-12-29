/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# The reflection formula for the reciprocal Gamma function

Euler's reflection formula `Γ(x) Γ(1 - x) = π / sin(πx)` (Mathlib's
`Complex.Gamma_mul_Gamma_one_sub`) becomes, for the entire function `1/Γ`, an identity without
exceptions: `Γ(x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π` for every complex `x`, both sides vanishing at the
integers. With `x Γ(1 + x)⁻¹ = Γ(x)⁻¹` it gives `x Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π`; dividing
by `x` gives `Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/(πx)` for `x ≠ 0`, the form in which the reflection
formula enters series with reciprocal Gamma factors.

## Main results

* `Complex.inv_Gamma_mul_inv_Gamma_one_sub`: `Γ(x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π` (DLMF 5.5.3).
* `Complex.inv_Gamma_one_sub`: `Γ(1 - x)⁻¹ = Γ(x) sin(πx)/π` when `Γ(x) ≠ 0`.
* `Real.abs_inv_Gamma_one_sub_le`: `|Γ(1 - x)⁻¹| ≤ Γ(x)` for `x > 0`.
* `Int.inv_Gamma_one_half_sub`: `Γ(1/2 - k)⁻¹ = (-1)ᵏ Γ(1/2 + k) / π` for `k ∈ ℤ`.
* `Complex.mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub`:
  `x Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π`.

## References

* NIST *Digital Library of Mathematical Functions*, 5.5.3, <https://dlmf.nist.gov/5.5.E3>.
-/

public section

open scoped Real

namespace Complex

/-- The reflection formula for the reciprocal Gamma function (DLMF 5.5.3):
`Γ(x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π` for every complex `x`, including the integers, where both sides
vanish. -/
theorem inv_Gamma_mul_inv_Gamma_one_sub (x : ℂ) :
    (Gamma x)⁻¹ * (Gamma (1 - x))⁻¹ = sin (π * x) / π := by
  rw [← mul_inv, Gamma_mul_Gamma_one_sub, inv_div]

/-- The reflection formula solved for `Γ(1 - x)⁻¹`: `Γ(1 - x)⁻¹ = Γ(x) sin(πx)/π` whenever
`Γ(x) ≠ 0`, that is, for every complex `x` that is not a nonpositive integer. At a positive integer
both sides vanish. -/
theorem inv_Gamma_one_sub {x : ℂ} (hx : Gamma x ≠ 0) :
    (Gamma (1 - x))⁻¹ = Gamma x * (sin (π * x) / π) := by
  rw [← inv_Gamma_mul_inv_Gamma_one_sub, mul_inv_cancel_left₀ hx]

/-- The reflection formula with a shifted argument: `x Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π` for every
complex `x`. Dividing by `x` gives `Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/(πx)` for `x ≠ 0`. -/
theorem mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub (x : ℂ) :
    x * ((Gamma (1 + x))⁻¹ * (Gamma (1 - x))⁻¹) = sin (π * x) / π := by
  rw [← mul_assoc, add_comm, ← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
    inv_Gamma_mul_inv_Gamma_one_sub]

end Complex

open Complex in
/-- The reflection formula at all half-integers:
`Γ(1/2 - k)⁻¹ = (-1)ᵏ Γ(1/2 + k) / π` for every integer `k`.
The product form is B. Braams's `Gamma_half_add_mul_Gamma_half_sub` in
`DLMF/Struve/AngerWeber/LommelSpecialValues.lean` of lean-DLMF (Apache-2.0). -/
theorem Int.inv_Gamma_one_half_sub (k : ℤ) :
    (Gamma (1 / 2 - k))⁻¹ = (-1 : ℂ) ^ k * Gamma (1 / 2 + k) / π := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub (1 / 2 + k)
  -- These forms are the arguments of reflection and sine antiperiodicity, respectively.
  have hsub : (1 : ℂ) - (1 / 2 + k) = 1 / 2 - k := by ring
  have harg : (π : ℂ) * (1 / 2 + k) = π / 2 + k * π := by ring
  rw [hsub, harg, sin_antiperiodic.add_int_mul_eq, sin_pi_div_two,
    Int.cast_negOnePow, mul_one] at h
  have hΓ : Gamma (1 / 2 + k) ≠ 0 := by
    have hn : (-1 : ℂ) ^ k / π ≠ 0 := div_ne_zero (zpow_ne_zero _ (by norm_num))
      (by exact_mod_cast Real.pi_ne_zero)
    have hi : (Gamma (1 / 2 + k))⁻¹ ≠ 0 := left_ne_zero_of_mul (h ▸ hn)
    simpa only [ne_eq, inv_eq_zero] using hi
  calc
    (Gamma (1 / 2 - k))⁻¹ = Gamma (1 / 2 + k) *
        ((Gamma (1 / 2 + k))⁻¹ * (Gamma (1 / 2 - k))⁻¹) :=
      (mul_inv_cancel_left₀ hΓ _).symm
    _ = (-1 : ℂ) ^ k * Gamma (1 / 2 + k) / π := by rw [h]; ring

namespace Real

/-- For `x > 0`, the inverse of `Γ(1 - x)` is at most `Γ(x)` in absolute value. -/
theorem abs_inv_Gamma_one_sub_le {x : ℝ} (hx : 0 < x) : |(Gamma (1 - x))⁻¹| ≤ Gamma x := by
  have hΓ := Gamma_pos_of_pos hx
  by_cases h0 : Gamma (1 - x) = 0
  · simpa [h0] using hΓ.le
  have h := Gamma_mul_Gamma_one_sub x
  have hs : sin (π * x) ≠ 0 := fun hs ↦ by
    rw [hs, div_zero] at h
    exact h0 ((mul_eq_zero.1 h).resolve_left hΓ.ne')
  have h' : (Gamma (1 - x))⁻¹ = Gamma x * sin (π * x) / π := by
    rw [eq_div_iff hs] at h
    rw [eq_div_iff pi_pos.ne', inv_mul_eq_iff_eq_mul₀ h0]
    linear_combination -h
  rw [h', abs_div, abs_mul, abs_of_pos hΓ, abs_of_pos pi_pos, div_le_iff₀ pi_pos]
  calc Gamma x * |sin (π * x)| ≤ Gamma x * 1 := by gcongr; exact abs_sin_le_one _
    _ ≤ Gamma x * π := by gcongr; linarith [two_le_pi]

end Real
