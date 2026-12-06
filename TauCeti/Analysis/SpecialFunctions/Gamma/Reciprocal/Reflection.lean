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

Taking norms also gives `‖Γ(s)‖ ‖sin (πs)‖ = π ‖1 / Γ(1 - s)‖` off the poles.

## Main results

* `Complex.inv_Gamma_mul_inv_Gamma_one_sub`: `Γ(x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π` (DLMF 5.5.3).
* `Int.inv_Gamma_one_half_sub`: `Γ(1/2 - k)⁻¹ = (-1)ᵏ Γ(1/2 + k) / π` for `k ∈ ℤ`.
* `Complex.mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub`:
  `x Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π`.
* `Complex.Gamma_mul_sin_pi_mul`: Euler's reflection formula in reciprocal form,
  `Γ(s) * sin (π * s) = π / Γ(1 - s)` for `s ∉ -ℕ`.
* `Complex.norm_Gamma_mul_norm_sin_pi_mul`: `‖Γ(s)‖ ‖sin (π s)‖ = π ‖1 / Γ(1 - s)‖` for `s ∉ -ℕ`.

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

/-- The reflection formula with a shifted argument: `x Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π` for every
complex `x`. Dividing by `x` gives `Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/(πx)` for `x ≠ 0`. -/
theorem mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub (x : ℂ) :
    x * ((Gamma (1 + x))⁻¹ * (Gamma (1 - x))⁻¹) = sin (π * x) / π := by
  rw [← mul_assoc, add_comm, ← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
    inv_Gamma_mul_inv_Gamma_one_sub]

open scoped Real in
/-- Euler's reflection formula in reciprocal form: for `s ∉ -ℕ`,
`Γ(s) * sin (π * s) = π / Γ(1 - s)`. This identity also holds at positive integers `s = n + 1`,
where both sides vanish (`sin (π * (n + 1)) = 0` and `Γ(-n) = 0`). -/
theorem Gamma_mul_sin_pi_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    Gamma s * sin (π * s) = π / Gamma (1 - s) := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub s
  rw [eq_div_iff (ofReal_ne_zero.2 Real.pi_ne_zero)] at h
  rw [← h]
  field_simp [Gamma_ne_zero hs]

/-- Euler's reflection formula in norm form, valid away from the poles of `Γ`. -/
theorem norm_Gamma_mul_norm_sin_pi_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) :
    ‖Gamma s‖ * ‖sin (π * s)‖ = π * ‖(Gamma (1 - s))⁻¹‖ := by
  rw [← norm_mul, Gamma_mul_sin_pi_mul hs, norm_div, norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, norm_inv, div_eq_mul_inv]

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
