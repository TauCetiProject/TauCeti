/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
import TauCeti.Analysis.Complex.NoZeroDivisors
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Reflection
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.StandardWronskians
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Wronskian

/-!
# Connection formulas for parabolic cylinder functions

The Wronskians of Weber's functions give the connection formulas for reflected and
rotated arguments. Writing the coefficients with reciprocal Gamma makes the formulas
valid at its zeros as well. In formulas with a sign parameter, `ε = 1` selects the upper
signs and `ε = -1` selects the lower signs.

Equations 12.2.19 and 12.2.20 express U and V using quarter-turns of U. They allow
information about U in one angular sector to be transferred to other sectors.

## References

* NIST *Digital Library of Mathematical Functions*, [§12.2(v)](https://dlmf.nist.gov/12.2#v).
-/

public section

open Complex
open scoped Real

namespace TauCeti

private theorem sqrt_two_div_pi_mul_pi : Real.sqrt (2 / π) * π = Real.sqrt (2 * π) := by
  calc
    _ = Real.sqrt (2 / π) * Real.sqrt (π ^ 2) := by rw [Real.sqrt_sq Real.pi_pos.le]
    _ = _ := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp

private theorem parabolicCylinderU_zero_mul_deriv_parabolicCylinderV_zero (a : ℂ) :
    parabolicCylinderU a 0 * deriv (parabolicCylinderV a) 0 =
      Real.sqrt (2 / π) * sin (π * (1 / 4 - a / 2)) ^ 2 := by
  have hΓ := inv_Gamma_mul_inv_Gamma_one_sub (1 / 4 - a / 2)
  rw [show 1 - (1 / 4 - a / 2) = 3 / 4 + a / 2 by ring] at hΓ
  have hpow : (2 : ℂ) ^ (a / 2 + 3 / 4) =
      2 ^ (a / 2 + 1 / 4) * 2 ^ (1 / 2 : ℂ) := by
    rw [← cpow_add _ _ two_ne_zero]
    ring_nf
  have hroot : (2 : ℂ) ^ (1 / 2 : ℂ) = Real.sqrt (2 / π) * Real.sqrt π := by
    rw [ofNat_cpow_one_half, ← ofReal_mul, ← Real.sqrt_mul (by positivity),
      div_mul_cancel₀ _ Real.pi_ne_zero]
  rw [parabolicCylinderU_zero_right, deriv_parabolicCylinderV_zero_right, hpow, hroot]
  have hP : (2 : ℂ) ^ (a / 2 + 1 / 4) ≠ 0 := cpow_ne_zero_iff.2 (.inl two_ne_zero)
  calc
    _ = (Real.sqrt (2 / π) : ℂ) * ((Real.sqrt π : ℂ) ^ 2 * π) *
        ((Gamma (1 / 4 - a / 2))⁻¹ * (Gamma (3 / 4 + a / 2))⁻¹) ^ 2 *
        (((2 : ℂ) ^ (a / 2 + 1 / 4))⁻¹ * 2 ^ (a / 2 + 1 / 4)) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [inv_mul_cancel₀ hP, mul_one, sq_ofReal_sqrt Real.pi_pos.le, hΓ]
      field_simp [ofReal_ne_zero.2 Real.pi_ne_zero]

private theorem parabolicCylinderU_neg_mul_deriv_parabolicCylinderV_sub (a z : ℂ) :
    parabolicCylinderU a (-z) * deriv (parabolicCylinderV a) z -
        deriv (fun w => parabolicCylinderU a (-w)) z * parabolicCylinderV a z =
      -(Real.sqrt (2 / π) : ℂ) * sin (π * a) := by
  rw [wronskian_eq_of_weber_ode (f := fun w => parabolicCylinderU a (-w))
    ((differentiable_parabolicCylinderU a).comp differentiable_neg)
    (differentiable_parabolicCylinderV a)
    (weber_ode_comp_neg (deriv_deriv_parabolicCylinderU a))
    (deriv_deriv_parabolicCylinderV a) z 0, deriv_comp_neg, neg_zero]
  have h := parabolicCylinderU_mul_deriv_parabolicCylinderV_sub a 0
  have hcos := cos_two_mul_eq_one_sub (π * (1 / 4 - a / 2) : ℂ)
  rw [show 2 * (π * (1 / 4 - a / 2)) = π / 2 - π * a by ring, cos_pi_div_two_sub] at hcos
  linear_combination 2 * parabolicCylinderU_zero_mul_deriv_parabolicCylinderV_zero a - h +
    (Real.sqrt (2 / π) : ℂ) * hcos

/-- **DLMF 12.2.15** expresses the reflected U in the basis U, V for every complex parameter. -/
theorem parabolicCylinderU_neg (a z : ℂ) :
    parabolicCylinderU a (-z) =
      -sin (π * a) * parabolicCylinderU a z +
        π / Gamma (1 / 2 + a) * parabolicCylinderV a z := by
  have hu := parabolicCylinderU_mul_deriv_parabolicCylinderU_neg_sub a z
  rw [← sqrt_two_div_pi_mul_pi, ofReal_mul, mul_div_assoc] at hu
  have hv := parabolicCylinderU_neg_mul_deriv_parabolicCylinderV_sub a z
  have huv := parabolicCylinderU_mul_deriv_parabolicCylinderV_sub a z
  have hs : (Real.sqrt (2 / π) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  apply mul_left_cancel₀ hs
  linear_combination parabolicCylinderU a z * hv + parabolicCylinderV a z * hu -
    parabolicCylinderU a (-z) * huv

/-- The solution V expressed in terms of U and its reflection, away from the poles of Γ(½ + a). -/
theorem parabolicCylinderV_eq_gamma_mul_add {a : ℂ} (ha : ∀ n : ℕ, 1 / 2 + a ≠ -(n : ℂ))
    (z : ℂ) :
    parabolicCylinderV a z =
      Gamma (1 / 2 + a) / π *
        (sin (π * a) * parabolicCylinderU a z + parabolicCylinderU a (-z)) := by
  have hΓ : Gamma (1 / 2 + a) ≠ 0 := Gamma_ne_zero ha
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [parabolicCylinderU_neg a z]
  calc
    _ = Gamma (1 / 2 + a) / π * (π / Gamma (1 / 2 + a) * parabolicCylinderV a z) := by
      rw [← mul_assoc, div_mul_div_comm, mul_comm (π : ℂ), div_self (mul_ne_zero hΓ hπ), one_mul]
    _ = _ := by ring

private theorem pi_div_Gamma_half_add_mul_inv_Gamma_half_sub (a : ℂ) :
    π / Gamma (1 / 2 + a) * (Gamma (1 / 2 - a))⁻¹ = cos (π * a) := by
  have h := inv_Gamma_mul_inv_Gamma_one_sub (1 / 2 + a)
  rw [show 1 - (1 / 2 + a) = 1 / 2 - a by ring,
    show π * (1 / 2 + a) = π / 2 + π * a by ring, add_comm ((π : ℂ) / 2), sin_add_pi_div_two] at h
  rw [div_eq_mul_inv, mul_assoc, h, mul_div_cancel₀ _ (ofReal_ne_zero.2 Real.pi_ne_zero)]

-- This reciprocal Gamma factor is nonzero at a = 0, so it cancels between entire functions.
private theorem eq_of_pi_div_Gamma_half_add_mul_eq {f g : ℂ → ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ a, π / Gamma (1 / 2 + a) * f a = π / Gamma (1 / 2 + a) * g a) : f = g := by
  let c : ℂ → ℂ := fun a => π / Gamma (1 / 2 + a)
  have hc : Differentiable ℂ c := by
    simp only [c, div_eq_mul_inv]
    exact (differentiable_one_div_Gamma.comp (by fun_prop)).const_mul _
  have hc₀ : c 0 ≠ 0 := by
    exact div_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero)
      (Gamma_ne_zero_of_re_pos (by norm_num))
  have hprod : (f - g) * c = 0 := by
    ext a
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.zero_apply, c, mul_comm _ (π / Gamma _), mul_sub,
      h, sub_self]
  have hdiff := ((hf.sub hg).eq_zero_or_eq_zero_of_mul_eq_zero hc hprod).resolve_right
    (fun heq => hc₀ (congrFun heq 0))
  exact sub_eq_zero.mp hdiff

/-- **DLMF 12.2.16** expresses the reflected V in the basis U, V for every complex parameter. -/
theorem parabolicCylinderV_neg (a z : ℂ) :
    parabolicCylinderV a (-z) =
      cos (π * a) / Gamma (1 / 2 - a) * parabolicCylinderU a z +
        sin (π * a) * parabolicCylinderV a z := by
  have hright : Differentiable ℂ (fun b : ℂ =>
      cos (π * b) / Gamma (1 / 2 - b) * parabolicCylinderU b z +
        sin (π * b) * parabolicCylinderV b z) := by
    simp_rw [div_eq_mul_inv]
    exact (((differentiable_cos.comp (differentiable_id.const_mul _)).mul
      (differentiable_one_div_Gamma.comp (differentiable_id.const_sub _))).mul
        (differentiable_parabolicCylinderU_left z)).add
        ((differentiable_sin.comp (differentiable_id.const_mul _)).mul
          (differentiable_parabolicCylinderV_left z))
  refine congrFun (eq_of_pi_div_Gamma_half_add_mul_eq
    (differentiable_parabolicCylinderV_left (-z)) hright ?_) a
  intro b
  have h₁ := parabolicCylinderU_neg b (-z)
  rw [neg_neg] at h₁
  have h₂ := parabolicCylinderU_neg b z
  have hΓ := pi_div_Gamma_half_add_mul_inv_Gamma_half_sub b
  have htrig := sin_sq_add_cos_sq (π * b : ℂ)
  -- Compare the coefficients in the reflection formula at z and −z.
  simp only [div_eq_mul_inv] at h₁ h₂ hΓ ⊢
  linear_combination -h₁ + sin (π * b) * h₂ -
    parabolicCylinderU b z * (cos (π * b) * hΓ + htrig)

private theorem parabolicCylinderU_connection_mul_I_reciprocal_upper (a z : ℂ) :
    Real.sqrt (2 * π) / Gamma (1 / 2 + a) * parabolicCylinderU (-a) (I * z) =
      exp (-I * π * (a / 2 - 1 / 4)) * parabolicCylinderU a z +
        exp (I * π * (a / 2 - 1 / 4)) * parabolicCylinderU a (-z) := by
  have hneg := parabolicCylinderU_mul_deriv_parabolicCylinderU_neg_sub a z
  have hrot := parabolicCylinderU_mul_deriv_parabolicCylinderU_mul_I_sub a z
  have href := parabolicCylinderU_mul_deriv_parabolicCylinderU_mul_neg_I_sub a (-z)
  rw [deriv_comp_neg] at hneg
  rw [deriv_comp_mul_left, smul_eq_mul] at hrot href
  rw [neg_mul_neg] at href
  have hphase : I * π * (a / 2 + 1 / 4) = I * π * (a / 2 - 1 / 4) + π / 2 * I := by ring
  have hphase' : -I * π * (a / 2 + 1 / 4) = -I * π * (a / 2 - 1 / 4) + -π / 2 * I := by ring
  have e : -I * exp (I * π * (a / 2 + 1 / 4)) = exp (I * π * (a / 2 - 1 / 4)) := by
    rw [hphase, exp_add, exp_pi_div_two_mul_I]
    linear_combination -exp (I * π * (a / 2 - 1 / 4)) * I_mul_I
  have e' : I * exp (-I * π * (a / 2 + 1 / 4)) = exp (-I * π * (a / 2 - 1 / 4)) := by
    rw [hphase', exp_add, exp_neg_pi_div_two_mul_I]
    linear_combination -exp (-I * π * (a / 2 - 1 / 4)) * I_mul_I
  rw [e] at hrot
  rw [e'] at href
  -- The three Wronskians are the signed minors of the matrix of values and derivatives.
  linear_combination -parabolicCylinderU (-a) (I * z) * hneg +
    parabolicCylinderU a (-z) * hrot + parabolicCylinderU a z * href

/-- **DLMF 12.2.17**, in reciprocal-Gamma form for every complex parameter. -/
theorem parabolicCylinderU_connection_mul_I_reciprocal (a z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    Real.sqrt (2 * π) / Gamma (1 / 2 + a) * parabolicCylinderU (-a) (ε * I * z) =
      exp (-ε * I * π * (a / 2 - 1 / 4)) * parabolicCylinderU a z +
        exp (ε * I * π * (a / 2 - 1 / 4)) * parabolicCylinderU a (-z) := by
  rcases hε with rfl | rfl
  · simpa using parabolicCylinderU_connection_mul_I_reciprocal_upper a z
  · simpa [add_comm] using parabolicCylinderU_connection_mul_I_reciprocal_upper a (-z)

/-- **DLMF 12.2.17**, at parameters away from the poles of Γ(½ + a). -/
theorem parabolicCylinderU_connection_mul_I {a : ℂ} (ha : ∀ n : ℕ, 1 / 2 + a ≠ -(n : ℂ))
    (z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    Real.sqrt (2 * π) * parabolicCylinderU (-a) (ε * I * z) = Gamma (1 / 2 + a) *
      (exp (-ε * I * π * (a / 2 - 1 / 4)) * parabolicCylinderU a z +
        exp (ε * I * π * (a / 2 - 1 / 4)) * parabolicCylinderU a (-z)) := by
  have hΓ : Gamma (1 / 2 + a) ≠ 0 := Gamma_ne_zero ha
  rw [← parabolicCylinderU_connection_mul_I_reciprocal a z ε hε, ← mul_assoc,
    mul_div_cancel₀ _ hΓ]

/-- **DLMF 12.2.18**, in reciprocal-Gamma form for every complex parameter. -/
theorem parabolicCylinderU_connection_rotations_reciprocal (a z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    Real.sqrt (2 * π) / Gamma (1 / 2 - a) * parabolicCylinderU a z =
      exp (-ε * I * π * (a / 2 + 1 / 4)) * parabolicCylinderU (-a) (ε * I * z) +
        exp (ε * I * π * (a / 2 + 1 / 4)) * parabolicCylinderU (-a) (-ε * I * z) := by
  have hε' : -ε = 1 ∨ -ε = -1 := by
    rcases hε with rfl | rfl <;> simp
  have hεsq : ε * ε = 1 := by
    rcases hε with rfl | rfl <;> simp
  have hrot : -ε * I * (ε * I * z) = z := by
    calc
      _ = -(ε * ε * (I * I)) * z := by ring
      _ = z := by simp [hεsq, I_mul_I]
  have h := parabolicCylinderU_connection_mul_I_reciprocal (-a) (ε * I * z) (-ε) hε'
  simp only [neg_neg] at h
  rw [hrot, ← sub_eq_add_neg,
    show ε * I * π * (-a / 2 - 1 / 4) = -ε * I * π * (a / 2 + 1 / 4) by ring,
    show -ε * I * π * (-a / 2 - 1 / 4) = ε * I * π * (a / 2 + 1 / 4) by ring,
    show -(ε * I * z) = -ε * I * z by ring] at h
  exact h

/-- **DLMF 12.2.18**, at parameters away from the poles of Γ(½ − a). -/
theorem parabolicCylinderU_connection_rotations {a : ℂ} (ha : ∀ n : ℕ, 1 / 2 - a ≠ -(n : ℂ))
    (z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    Real.sqrt (2 * π) * parabolicCylinderU a z = Gamma (1 / 2 - a) *
      (exp (-ε * I * π * (a / 2 + 1 / 4)) * parabolicCylinderU (-a) (ε * I * z) +
        exp (ε * I * π * (a / 2 + 1 / 4)) * parabolicCylinderU (-a) (-ε * I * z)) := by
  have hΓ : Gamma (1 / 2 - a) ≠ 0 := Gamma_ne_zero ha
  rw [← parabolicCylinderU_connection_rotations_reciprocal a z ε hε, ← mul_assoc,
    mul_div_cancel₀ _ hΓ]

/-- **DLMF 12.2.19** expresses U(a, z) using U(a, −z) and a quarter-turn of U(−a, ·),
including at the poles of Γ(½ + a). -/
theorem parabolicCylinderU_eq_neg_add_rotation (a z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    parabolicCylinderU a z = ε * I * exp (ε * I * π * a) * parabolicCylinderU a (-z) +
      Real.sqrt (2 * π) / Gamma (1 / 2 + a) * exp (ε * I * π * (a / 2 - 1 / 4)) *
        parabolicCylinderU (-a) (ε * I * z) := by
  have hphase : exp (ε * I * π * a - ε * (π / 2 * I)) = -ε * I * exp (ε * I * π * a) := by
    rw [sub_eq_add_neg, exp_add, mul_comm]
    congr 1
    rcases hε with rfl | rfl
    · simpa only [one_mul, neg_one_mul, neg_div, neg_mul] using exp_neg_pi_div_two_mul_I
    · simpa only [neg_one_mul, neg_neg, one_mul] using exp_pi_div_two_mul_I
  have h := congrArg (exp (ε * I * π * (a / 2 - 1 / 4)) * ·)
    (parabolicCylinderU_connection_mul_I_reciprocal a z ε hε)
  simp only [mul_add, ← mul_assoc, ← exp_add] at h
  rw [show ε * I * π * (a / 2 - 1 / 4) + -ε * I * π * (a / 2 - 1 / 4) = 0 by ring,
    show ε * I * π * (a / 2 - 1 / 4) + ε * I * π * (a / 2 - 1 / 4) =
      ε * I * π * a - ε * (π / 2 * I) by ring,
    exp_zero, one_mul, hphase] at h
  linear_combination -h

/-- **DLMF 12.2.20** expresses V in terms of U and a quarter-turn of U with opposite parameter.
The coefficient of U vanishes at the poles of Γ(½ − a). -/
theorem parabolicCylinderV_eq_add_rotation (a z ε : ℂ) (hε : ε = 1 ∨ ε = -1) :
    parabolicCylinderV a z = -ε * I / Gamma (1 / 2 - a) * parabolicCylinderU a z +
      Real.sqrt (2 / π) * exp (-ε * I * π * (a / 2 - 1 / 4)) *
        parabolicCylinderU (-a) (ε * I * z) := by
  have hright : Differentiable ℂ (fun b : ℂ =>
      -ε * I / Gamma (1 / 2 - b) * parabolicCylinderU b z +
        Real.sqrt (2 / π) * exp (-ε * I * π * (b / 2 - 1 / 4)) *
          parabolicCylinderU (-b) (ε * I * z)) := by
    simp_rw [div_eq_mul_inv]
    exact (((differentiable_one_div_Gamma.comp (differentiable_id.const_sub _)).const_mul _).mul
      (differentiable_parabolicCylinderU_left z)).add
      (((differentiable_exp.comp (by fun_prop)).const_mul _).mul
        ((differentiable_parabolicCylinderU_left _).comp differentiable_neg))
  refine congrFun (eq_of_pi_div_Gamma_half_add_mul_eq
    (differentiable_parabolicCylinderV_left z) hright ?_) a
  intro b
  have hrot := congrArg (exp (-ε * I * π * (b / 2 - 1 / 4)) * ·)
    (parabolicCylinderU_connection_mul_I_reciprocal b z ε hε)
  have hphase : exp (-ε * I * π * (b / 2 - 1 / 4) + -ε * I * π * (b / 2 - 1 / 4)) =
      sin (π * b) + ε * I * cos (π * b) := by
    rw [show -ε * I * π * (b / 2 - 1 / 4) + -ε * I * π * (b / 2 - 1 / 4) =
      (-ε * (π * b - π / 2)) * I by ring, exp_mul_I]
    rcases hε with rfl | rfl <;>
      simp only [neg_one_mul, neg_neg, one_mul, cos_neg, sin_neg, cos_sub_pi_div_two,
        sin_sub_pi_div_two] <;> ring
  simp only [mul_add, ← mul_assoc, ← exp_add] at hrot
  rw [hphase, show -ε * I * π * (b / 2 - 1 / 4) + ε * I * π * (b / 2 - 1 / 4) = 0 by ring,
    exp_zero, one_mul, ← sqrt_two_div_pi_mul_pi, ofReal_mul, mul_div_assoc] at hrot
  have href := parabolicCylinderU_neg b z
  have hΓ := pi_div_Gamma_half_add_mul_inv_Gamma_half_sub b
  simp only [div_eq_mul_inv] at hrot href hΓ ⊢
  linear_combination -hrot - href + ε * I * parabolicCylinderU b z * hΓ

end TauCeti
