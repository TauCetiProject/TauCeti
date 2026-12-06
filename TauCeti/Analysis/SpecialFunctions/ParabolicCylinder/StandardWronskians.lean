/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Wronskian
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.Complex.Sqrt

/-!
# Wronskians of the standard parabolic cylinder functions

The Wronskian `𝒲{f, g} = f g' − f' g` of two entire solutions of Weber's equation
`w′′ = (z²/4 + a) w` (DLMF 12.2.2) is constant, so it can be read off from the initial values at
`0`. For Weber's functions `U(a, z)`, `V(a, z)` and the rotated solutions `U(a, −z)`,
`U(−a, ± i z)`, the initial values DLMF 12.2.6–12.2.9 and the reflection and duplication
formulas of the Gamma function give DLMF 12.2.10–12.2.12, for all complex `a` and `z`.

## Main results

* `TauCeti.parabolicCylinderU_mul_deriv_parabolicCylinderV_sub`:
  `𝒲{U(a, z), V(a, z)} = √(2/π)` (DLMF 12.2.10); in particular `U(a, ·)` and `V(a, ·)` are
  linearly independent for every `a`.
* `TauCeti.parabolicCylinderU_mul_deriv_parabolicCylinderU_neg_sub`:
  `𝒲{U(a, z), U(a, −z)} = √(2π)/Γ(½ + a)` (DLMF 12.2.11); at the poles of `Γ(½ + a)` both sides
  are `0`.
* `TauCeti.parabolicCylinderU_mul_deriv_parabolicCylinderU_mul_I_sub`,
  `TauCeti.parabolicCylinderU_mul_deriv_parabolicCylinderU_mul_neg_I_sub`:
  `𝒲{U(a, z), U(−a, ± i z)} = ∓ i e^{± i π (a/2 + ¼)}` (DLMF 12.2.12).

## References

* *NIST Digital Library of Mathematical Functions*, [§12.2](https://dlmf.nist.gov/12.2),
  equations 12.2.10–12.2.12.
* N. M. Temme, *Special Functions*, Wiley, 1996, §7.3.3, p. 179.

The proofs are adapted from B. Braams, `lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>),
file `DLMF/ParabolicCylinder/Basic/Wronskians.lean` (`parabolicCylinderV_wronskian`,
`parabolicCylinderU_wronskian_neg`, `parabolicCylinderU_wronskian_mul_I`,
`parabolicCylinderU_wronskian_mul_neg_I`).
-/

public section

open Complex

open scoped Real

namespace TauCeti

-- Reflection at the two Gamma arguments in the initial values; the factor π avoids division.
private theorem parabolicCylinder_inv_Gamma_mul_cos (a : ℂ) :
    (Gamma (1 / 4 - a / 2))⁻¹ * (Gamma (3 / 4 + a / 2))⁻¹ * π =
      cos (π * (a / 2 + 1 / 4)) := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub (1 / 4 - a / 2)
  -- Normalize the complementary argument and angle for the reflection formula.
  rw [show 1 - (1 / 4 - a / 2) = 3 / 4 + a / 2 by ring,
    show π * (1 / 4 - a / 2) = π / 2 - π * (a / 2 + 1 / 4) by ring,
    sin_pi_div_two_sub] at h
  exact (eq_div_iff (ofReal_ne_zero.2 Real.pi_ne_zero)).mp h

private theorem parabolicCylinder_inv_Gamma_mul_sin (a : ℂ) :
    (Gamma (1 / 4 + a / 2))⁻¹ * (Gamma (3 / 4 - a / 2))⁻¹ * π =
      sin (π * (a / 2 + 1 / 4)) := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub (1 / 4 + a / 2)
  -- Normalize the complementary argument and angle for the reflection formula.
  rw [show 1 - (1 / 4 + a / 2) = 3 / 4 - a / 2 by ring,
    show π * (1 / 4 + a / 2) = π * (a / 2 + 1 / 4) by ring] at h
  exact (eq_div_iff (ofReal_ne_zero.2 Real.pi_ne_zero)).mp h

-- The half-power shift shared by the U/V and U/U(-·) initial-value calculations.
private theorem parabolicCylinder_two_cpow_add_quarter (a : ℂ) :
    (2 : ℂ) ^ (a / 2 + 1 / 4) = 2 ^ (a / 2 - 1 / 4) * 2 ^ (1 / 2 : ℂ) := by
  rw [← cpow_add _ _ two_ne_zero]
  ring_nf

/-- **DLMF 12.2.10**: the Wronskian of Weber's functions is
`U(a, z) V′(a, z) − U′(a, z) V(a, z) = √(2/π)`, for all complex `a` and `z`. -/
theorem parabolicCylinderU_mul_deriv_parabolicCylinderV_sub (a z : ℂ) :
    parabolicCylinderU a z * deriv (parabolicCylinderV a) z -
      deriv (parabolicCylinderU a) z * parabolicCylinderV a z = Real.sqrt (2 / π) := by
  rw [wronskian_eq_of_weber_ode (differentiable_parabolicCylinderU a)
    (differentiable_parabolicCylinderV a) (deriv_deriv_parabolicCylinderU a)
    (deriv_deriv_parabolicCylinderV a) z 0, parabolicCylinderU_zero_right,
    deriv_parabolicCylinderU_zero_right, parabolicCylinderV_zero_right,
    deriv_parabolicCylinderV_zero_right]
  have q₁ := parabolicCylinder_inv_Gamma_mul_cos a
  have q₂ := parabolicCylinder_inv_Gamma_mul_sin a
  have p₁ : (2 : ℂ) ^ (a / 2 + 3 / 4) = 2 ^ (a / 2 + 1 / 4) * 2 ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ two_ne_zero]; ring_nf
  have hR : (Real.sqrt (2 / π) : ℂ) * Real.sqrt π = 2 ^ (1 / 2 : ℂ) := by
    rw [ofNat_cpow_one_half, ← ofReal_mul, ← Real.sqrt_mul (by positivity),
      div_mul_cancel₀ _ Real.pi_ne_zero]
  have hπ := sq_ofReal_sqrt Real.pi_pos.le
  have h₁ := natCast_add_one_cpow_ne_zero 1 (a / 2 - 1 / 4)
  norm_num only [Nat.cast_one, one_add_one_eq_two] at h₁
  rw [p₁, parabolicCylinder_two_cpow_add_quarter, ← hR]
  generalize (2 : ℂ) ^ (a / 2 - 1 / 4) = P at h₁ ⊢
  generalize Gamma (3 / 4 + a / 2) = A at q₁ ⊢
  generalize Gamma (1 / 4 - a / 2) = B at q₁ ⊢
  generalize Gamma (1 / 4 + a / 2) = C at q₂ ⊢
  generalize Gamma (3 / 4 - a / 2) = D at q₂ ⊢
  field_simp
  -- Replace π by (√π)², then use x² − y² = (x + y)(x − y) for each
  -- reflection identity; the remaining sin² + cos² is 1.
  linear_combination (π * ((B⁻¹ * A⁻¹) ^ 2 + (C⁻¹ * D⁻¹) ^ 2)) * hπ +
    (B⁻¹ * A⁻¹ * π + cos (π * (a / 2 + 1 / 4))) * q₁ +
    (C⁻¹ * D⁻¹ * π + sin (π * (a / 2 + 1 / 4))) * q₂ + sin_sq_add_cos_sq (π * (a / 2 + 1 / 4))

/-- **DLMF 12.2.11**: the Wronskian of `U(a, z)` and `U(a, −z)` is
`𝒲{U(a, z), U(a, −z)} = √(2π)/Γ(½ + a)`, for all complex `a` and `z`; at the poles of
`Γ(½ + a)` both sides are `0`. -/
theorem parabolicCylinderU_mul_deriv_parabolicCylinderU_neg_sub (a z : ℂ) :
    parabolicCylinderU a z * deriv (fun w => parabolicCylinderU a (-w)) z -
      deriv (parabolicCylinderU a) z * parabolicCylinderU a (-z) =
        Real.sqrt (2 * π) / Gamma (1 / 2 + a) := by
  rw [wronskian_eq_of_weber_ode (g := fun w => parabolicCylinderU a (-w))
    (differentiable_parabolicCylinderU a)
    ((differentiable_parabolicCylinderU a).comp differentiable_neg)
    (deriv_deriv_parabolicCylinderU a) (weber_ode_comp_neg (deriv_deriv_parabolicCylinderU a))
    z 0, deriv_comp_neg, neg_zero, parabolicCylinderU_zero_right,
    deriv_parabolicCylinderU_zero_right]
  have hd := Gamma_mul_Gamma_add_half (1 / 4 + a / 2)
  rw [show 1 / 4 + a / 2 + 1 / 2 = 3 / 4 + a / 2 by ring,
    show 2 * (1 / 4 + a / 2) = 1 / 2 + a by ring,
    show 1 - (1 / 2 + a) = 1 / 2 - a by ring] at hd
  have p₂ : (2 : ℂ) ^ (a / 2 - 1 / 4) * 2 ^ (a / 2 - 1 / 4) * 2 ^ (1 / 2 - a) = 1 := by
    rw [← cpow_add _ _ two_ne_zero, ← cpow_add _ _ two_ne_zero]; ring_nf; exact cpow_zero 2
  have hQ : (2 : ℂ) ^ (1 / 2 : ℂ) * 2 ^ (1 / 2 : ℂ) = 2 := by
    rw [← cpow_add _ _ two_ne_zero]; norm_num
  have h2π : (Real.sqrt (2 * π) : ℂ) = 2 ^ (1 / 2 : ℂ) * Real.sqrt π := by
    rw [ofNat_cpow_one_half, Real.sqrt_mul zero_le_two, ofReal_mul]
  have hπ₀ := ofReal_sqrt_ne_zero Real.pi_pos
  rw [parabolicCylinder_two_cpow_add_quarter, h2π]
  generalize (2 : ℂ) ^ (a / 2 - 1 / 4) = P at p₂ ⊢
  generalize (2 : ℂ) ^ (1 / 2 : ℂ) = Q at hQ ⊢
  generalize (2 : ℂ) ^ (1 / 2 - a) = T at p₂ hd
  generalize Gamma (3 / 4 + a / 2) = A at hd ⊢
  generalize Gamma (1 / 4 + a / 2) = C at hd ⊢
  generalize Gamma (1 / 2 + a) = G at hd ⊢
  have hP : P ≠ 0 := by rintro rfl; simp at p₂
  have hT : T ≠ 0 := by rintro rfl; simp at p₂
  have hQ₀ : Q ≠ 0 := by rintro rfl; norm_num at hQ
  have hinv : Real.sqrt π * (C⁻¹ * A⁻¹) = P ^ 2 * G⁻¹ := by
    rw [← mul_inv, hd, mul_inv, mul_inv]
    field_simp
    -- Inverting duplication leaves T⁻¹ = P², since P² T = 1 (p₂).
    linear_combination -G⁻¹ * p₂
  simp only [div_eq_mul_inv, mul_inv]
  field_simp
  -- Twice reciprocal duplication gives 2√π/(CA) = 2P²/G; hQ replaces 2 by Q².
  linear_combination 2 * hinv - P ^ 2 * G⁻¹ * hQ

/-- The Wronskian `𝒲{U(a, z), U(−a, c z)}` for a square root `c` of `−1`, from the initial values
at `0` and the reflection formula. -/
private theorem parabolicCylinderU_mul_deriv_parabolicCylinderU_mul_sub {c : ℂ} (hc : c ^ 2 = -1)
    (a z : ℂ) :
    parabolicCylinderU a z * deriv (fun w => parabolicCylinderU (-a) (c * w)) z -
      deriv (parabolicCylinderU a) z * parabolicCylinderU (-a) (c * z) =
        sin (π * (a / 2 + 1 / 4)) - c * cos (π * (a / 2 + 1 / 4)) := by
  have hode (w : ℂ) : deriv^[2] (fun u => parabolicCylinderU (-a) (c * u)) w =
      (w ^ 2 / 4 + a) * parabolicCylinderU (-a) (c * w) := by
    rw [weber_ode_comp_mul_left (deriv_deriv_parabolicCylinderU (-a)),
      show c ^ 4 = (c ^ 2) ^ 2 by ring, hc]
    ring
  rw [wronskian_eq_of_weber_ode (g := fun w => parabolicCylinderU (-a) (c * w))
    (differentiable_parabolicCylinderU a)
    ((differentiable_parabolicCylinderU (-a)).comp (differentiable_id.const_mul c))
    (deriv_deriv_parabolicCylinderU a) hode z 0, deriv_comp_mul_left, smul_eq_mul, mul_zero,
    parabolicCylinderU_zero_right, deriv_parabolicCylinderU_zero_right,
    parabolicCylinderU_zero_right, deriv_parabolicCylinderU_zero_right]
  have q₁ := parabolicCylinder_inv_Gamma_mul_cos a
  have q₂ := parabolicCylinder_inv_Gamma_mul_sin a
  have e₁ : (2 : ℂ) ^ (-a / 2 - 1 / 4) = (2 ^ (a / 2 + 1 / 4))⁻¹ := by
    rw [← cpow_neg]; ring_nf
  have e₂ : (2 : ℂ) ^ (-a / 2 + 1 / 4) = (2 ^ (a / 2 - 1 / 4))⁻¹ := by
    rw [← cpow_neg]; ring_nf
  have hπ := sq_ofReal_sqrt Real.pi_pos.le
  rw [e₁, e₂, show (1 / 4 : ℂ) + -a / 2 = 1 / 4 - a / 2 by ring,
    show (3 / 4 : ℂ) + -a / 2 = 3 / 4 - a / 2 by ring]
  have h₁ := natCast_add_one_cpow_ne_zero 1 (a / 2 + 1 / 4)
  have h₂ := natCast_add_one_cpow_ne_zero 1 (a / 2 - 1 / 4)
  norm_num only [Nat.cast_one, one_add_one_eq_two] at h₁ h₂
  generalize (2 : ℂ) ^ (a / 2 + 1 / 4) = P at h₁ ⊢
  generalize (2 : ℂ) ^ (a / 2 - 1 / 4) = P' at h₂ ⊢
  generalize Gamma (3 / 4 + a / 2) = A at q₁ ⊢
  generalize Gamma (1 / 4 - a / 2) = B at q₁ ⊢
  generalize Gamma (1 / 4 + a / 2) = C at q₂ ⊢
  generalize Gamma (3 / 4 - a / 2) = D at q₂ ⊢
  generalize sin (π * (a / 2 + 1 / 4)) = S at q₂ ⊢
  generalize cos (π * (a / 2 + 1 / 4)) = K at q₁ ⊢
  simp only [div_eq_mul_inv, mul_inv]
  field_simp
  -- The initial products reduce to π(C⁻¹D⁻¹ − cB⁻¹A⁻¹); reflection gives S − cK.
  linear_combination (-c * (B⁻¹ * A⁻¹) + C⁻¹ * D⁻¹) * hπ - c * q₁ + q₂

/-- **DLMF 12.2.12, upper signs**: `𝒲{U(a, z), U(−a, i z)} = −i e^{i π (a/2 + ¼)}`, for all
complex `a` and `z`. -/
theorem parabolicCylinderU_mul_deriv_parabolicCylinderU_mul_I_sub (a z : ℂ) :
    parabolicCylinderU a z * deriv (fun w => parabolicCylinderU (-a) (I * w)) z -
      deriv (parabolicCylinderU a) z * parabolicCylinderU (-a) (I * z) =
        -I * exp (I * π * (a / 2 + 1 / 4)) := by
  rw [parabolicCylinderU_mul_deriv_parabolicCylinderU_mul_sub I_sq,
    show I * π * (a / 2 + 1 / 4) = π * (a / 2 + 1 / 4) * I by ring, exp_mul_I]
  linear_combination sin (π * (a / 2 + 1 / 4)) * I_sq

/-- **DLMF 12.2.12, lower signs**: `𝒲{U(a, z), U(−a, −i z)} = i e^{−i π (a/2 + ¼)}`, for all
complex `a` and `z`. -/
theorem parabolicCylinderU_mul_deriv_parabolicCylinderU_mul_neg_I_sub (a z : ℂ) :
    parabolicCylinderU a z * deriv (fun w => parabolicCylinderU (-a) (-I * w)) z -
      deriv (parabolicCylinderU a) z * parabolicCylinderU (-a) (-I * z) =
        I * exp (-I * π * (a / 2 + 1 / 4)) := by
  rw [parabolicCylinderU_mul_deriv_parabolicCylinderU_mul_sub (by rw [neg_sq, I_sq]),
    show -I * π * (a / 2 + 1 / 4) = -(π * (a / 2 + 1 / 4)) * I by ring, exp_mul_I, cos_neg,
    sin_neg]
  linear_combination sin (π * (a / 2 + 1 / 4)) * I_sq

end TauCeti
