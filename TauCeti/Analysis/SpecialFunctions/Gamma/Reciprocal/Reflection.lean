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
* `Complex.inv_Gamma_one_half_sub_natCast`: `Γ(1/2 - k)⁻¹ = (-1)ᵏ Γ(1/2 + k) / π` for `k ∈ ℕ`.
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

/-- The reflection formula at the half-integers: `Γ(1/2 - k)⁻¹ = (-1)ᵏ Γ(1/2 + k) / π` for every
natural number `k`. -/
theorem inv_Gamma_one_half_sub_natCast (k : ℕ) :
    (Gamma (1 / 2 - k))⁻¹ = (-1) ^ k * Gamma (1 / 2 + k) / π := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub (1 / 2 + k)
  -- `1 - (1/2 + k) = 1/2 - k`, and `sin (π (1/2 + k)) = sin (π/2 + k π) = (-1)ᵏ`.
  rw [show (1 : ℂ) - (1 / 2 + k) = 1 / 2 - k by ring, show (π : ℂ) * (1 / 2 + k) = π / 2 + k * π
    by ring, sin_antiperiodic.add_nat_mul_eq, sin_pi_div_two, mul_one] at h
  have hΓ : Gamma (1 / 2 + k) ≠ 0 := Gamma_ne_zero_of_re_pos (by
    simp only [add_re, div_ofNat_re, one_re, natCast_re]; positivity)
  rw [mul_div_right_comm, ← h, mul_comm, ← mul_assoc, mul_inv_cancel₀ hΓ, one_mul]

/-- The reflection formula with a shifted argument: `x Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/π` for every
complex `x`. Dividing by `x` gives `Γ(1 + x)⁻¹ Γ(1 - x)⁻¹ = sin(πx)/(πx)` for `x ≠ 0`. -/
theorem mul_inv_Gamma_one_add_mul_inv_Gamma_one_sub (x : ℂ) :
    x * ((Gamma (1 + x))⁻¹ * (Gamma (1 - x))⁻¹) = sin (π * x) / π := by
  rw [← mul_assoc, add_comm, ← one_div_Gamma_eq_self_mul_one_div_Gamma_add_one,
    inv_Gamma_mul_inv_Gamma_one_sub]

end Complex
