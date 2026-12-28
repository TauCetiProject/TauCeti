/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Gamma.CriticalLine.Phase
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.RealSolutions
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Values
import TauCeti.Analysis.SpecialFunctions.Exp.Half
import TauCeti.Analysis.SpecialFunctions.Gamma.CriticalLine.Basic
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Connection
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.RealIntegrals
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.StandardWronskians
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Wronskian

/-!
# Weber's function `U` on a rotated line through the real solutions `W(a, ±x)`

The oscillatory Weber equation `w'' + (x²/4 − a) w = 0`, with `a` real, has the pair of real
solutions `W(a, x)` and `W(a, −x)` (`Real.parabolicCylinderW`) and the complex solution
`U(ia, x e^{−iπ/4})`. This file expresses the second through the first: with
`k = √(1 + e^{2πa}) − e^{πa}` and the phase `φ₂(a) = ph Γ(½ + ia)` (`Real.gammaHalfPhase`),

`k^{−1/2} W(a, x) + i k^{1/2} W(a, −x) = √2 e^{πa/4} e^{i(π/8 + φ₂(a)/2)} U(ia, x e^{−iπ/4})`

for all real `a` and `x`. Since `W` is real, this one complex identity determines both `W(a, x)` and
`W(a, −x)` from the values of `U` on a single line. It is the form of the connection that yields the
behaviour of both functions as `x → +∞`. Its real part is the connection formula DLMF 12.14.4: with
`ρ = π/8 + φ₂(a)/2`,

`W(a, x) = √(k/2) e^{πa/4} (e^{iρ} U(ia, x e^{−iπ/4}) + e^{−iρ} U(−ia, x e^{iπ/4}))`,

where the two terms are complex conjugates of each other.

## Main results

* `Real.parabolicCylinderW_add_I_mul_parabolicCylinderW_neg`: the first displayed identity.
* `Real.parabolicCylinderW_eq`: the connection formula DLMF 12.14.4.
* `Real.parabolicCylinderW_eq_mul_re`: the same as a real part,
  `W(a, x) = 2 √(k/2) e^{πa/4} Re (e^{iρ} U(ia, x e^{−iπ/4}))`.
* `Real.sqrt_one_add_exp_sub_exp_pos`, `Real.inv_sqrt_one_add_exp_sub_exp`: `k > 0` and
  `1/k = √(1 + e^{2πa}) + e^{πa}` (DLMF 12.14.5).

## Implementation notes

Both sides of the first identity solve the same equation, so it is enough to compare values and
derivatives at `x = 0`. The squares of the two values agree by the connection formula DLMF 12.2.17
at `z = 0`, which relates `U(ia, 0)` to its conjugate `U(−ia, 0)`. The values are continuous in `a`
and never `0`, and they agree at `a = 0`, where both have positive real part; so they agree for
every `a`. The derivatives follow, because the Wronskians DLMF 12.2.11 and 12.14.3 at `0` give the
products of value and derivative.

## References

* M. Abramowitz and I. A. Stegun, *Handbook of Mathematical Functions*, §19.17, where the left side
  is the complex solution `E(a, x)`.
* *NIST Digital Library of Mathematical Functions*, [§12.14](https://dlmf.nist.gov/12.14).
-/

public section

noncomputable section

open Complex TauCeti
open scoped Real ComplexConjugate

namespace Real

/-! ### The constant `k` -/

/-- The constant `k = √(1 + e^{2πa}) − e^{πa}` of DLMF 12.14.5 is positive. -/
theorem sqrt_one_add_exp_sub_exp_pos (a : ℝ) :
    0 < √(1 + rexp (2 * π * a)) - rexp (π * a) := by
  rw [sub_pos, Real.lt_sqrt (Real.exp_pos _).le, ← Real.exp_natCast_mul]
  ring_nf
  linarith

/-- The reciprocal of the constant `k = √(1 + e^{2πa}) − e^{πa}` of DLMF 12.14.5 is
`1/k = √(1 + e^{2πa}) + e^{πa}`. -/
theorem inv_sqrt_one_add_exp_sub_exp (a : ℝ) :
    (√(1 + rexp (2 * π * a)) - rexp (π * a))⁻¹ = √(1 + rexp (2 * π * a)) + rexp (π * a) := by
  have h := Real.sq_sqrt (show 0 ≤ 1 + rexp (2 * π * a) by positivity)
  have hE : rexp (2 * π * a) = rexp (π * a) ^ 2 := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  refine inv_eq_of_mul_eq_one_right ?_
  linear_combination h + hE

/-- The constant `k = √(1 + e^{2πa}) − e^{πa}` of DLMF 12.14.5. -/
private def weberK (a : ℝ) : ℝ := √(1 + rexp (2 * π * a)) - rexp (π * a)

/-- `k > 0`. -/
private theorem weberK_pos (a : ℝ) : 0 < weberK a := sqrt_one_add_exp_sub_exp_pos a

/-- `k² = 1 − 2 e^{πa} k`. -/
private theorem weberK_sq (a : ℝ) : weberK a ^ 2 = 1 - 2 * rexp (π * a / 2) ^ 2 * weberK a := by
  have h := mul_inv_cancel₀ (sqrt_one_add_exp_sub_exp_pos a).ne'
  rw [inv_sqrt_one_add_exp_sub_exp] at h
  have hA : rexp (π * a / 2) ^ 2 = rexp (π * a) := by
    rw [sq, Real.exp_half_mul_exp_half]
  rw [hA, weberK]
  linear_combination h

/-- `((k^{−1} + k)/2)² = 1 + e^{2πa}`. -/
private theorem weberK_inv_add_sq (a : ℝ) :
    (((weberK a)⁻¹ + weberK a) / 2) ^ 2 = 1 + (rexp (π * a / 2) ^ 2) ^ 2 := by
  have hk := weberK_pos a
  have h := weberK_sq a
  field_simp
  linear_combination (weberK a ^ 2 - 1 - 2 * rexp (π * a / 2) ^ 2 * weberK a) * h

/-- `(k^{−1/2} + i k^{1/2})² = 2 (e^{πa} + i)`. -/
private theorem weberK_add_sq (a : ℝ) : ((√(weberK a) : ℂ)⁻¹ + I * √(weberK a)) ^ 2 =
    2 * ((rexp (π * a / 2) : ℂ) ^ 2 + I) := by
  have hk := (Real.sqrt_pos.2 (weberK_pos a)).ne'
  have h := weberK_sq a
  nth_rw 1 2 [← Real.sq_sqrt (weberK_pos a).le] at h
  replace h := congrArg (ofReal : ℝ → ℂ) h
  have _ : (√(weberK a) : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  push_cast [-ofReal_exp] at h
  field_simp
  linear_combination -h + (√(weberK a) : ℂ) ^ 4 * I_sq

/-! ### The values at `0` -/

/-- `|Γ(½ + ia)| > 0`. -/
private theorem norm_Gamma_half_pos (a : ℝ) : 0 < ‖Complex.Gamma (1 / 2 + a * I)‖ :=
  norm_pos_iff.2 (Gamma_ne_zero_of_re_pos (by simp))

/-- `|Γ(½ + ia)|² (e^{πa} + e^{−πa}) = 2π`. -/
private theorem norm_Gamma_half_sq_mul (a : ℝ) :
    ‖Complex.Gamma (1 / 2 + a * I)‖ ^ 2 * (rexp (π * a) + rexp (-(π * a))) = 2 * π := by
  have h := norm_Gamma_sq_of_re_eq_one_half (z := 1 / 2 + a * I) (by simp)
  have him : (1 / 2 + a * I : ℂ).im = a := by simp
  have := (Real.cosh_pos (π * a)).ne'
  rw [h, him, show rexp (π * a) + rexp (-(π * a)) = 2 * Real.cosh (π * a) by
    rw [Real.cosh_eq]; ring]
  field_simp

/-- The Wronskian DLMF 12.2.11 at `0`, with the phase of `Γ(½ + ia)` moved to the left. -/
private theorem exp_mul_parabolicCylinderU_mul_deriv (a : ℝ) :
    cexp (gammaHalfPhase a * I) *
      (parabolicCylinderU (I * a) 0 * deriv (parabolicCylinderU (I * a)) 0) =
      -(√(2 * π) / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖)) := by
  have h := parabolicCylinderU_mul_deriv_parabolicCylinderU_neg_sub (I * a) 0
  rw [deriv_comp_neg, neg_zero, mul_comm I, Gamma_one_half_add_mul_I a] at h
  have _ : (‖Complex.Gamma (1 / 2 + a * I)‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (norm_Gamma_half_pos a).ne'
  have _ := Complex.exp_ne_zero (gammaHalfPhase a * I)
  rw [mul_comm I]
  field_simp at h ⊢
  linear_combination -h

/-- `W(a, 0)² = |U(ia, 0)| / (2 |U′(ia, 0)|)`. -/
private theorem parabolicCylinderWZero_sq (a : ℝ) : parabolicCylinderWZero a ^ 2 =
    ‖parabolicCylinderU (I * a) 0‖ / (2 * ‖deriv (parabolicCylinderU (I * a)) 0‖) := by
  have hp (s : ℝ) : ‖(2 : ℂ) ^ (I * a / 2 + s)‖ = 2 ^ s := by
    rw [← ofReal_ofNat, norm_cpow_eq_rpow_re_of_pos two_pos]
    simp
  have h₁ := hp (1 / 4)
  have h₂ := hp (-(1 / 4))
  push_cast at h₁ h₂
  rw [← sub_eq_add_neg] at h₂
  have _ : ‖Complex.Gamma (1 / 4 + I * a / 2)‖ ≠ 0 :=
    norm_ne_zero_iff.2 (Gamma_ne_zero_of_re_pos (by simp))
  have _ : ‖Complex.Gamma (3 / 4 + I * a / 2)‖ ≠ 0 :=
    norm_ne_zero_iff.2 (Gamma_ne_zero_of_re_pos (by simp))
  have h2 : ((2 : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 * 2 * 2 ^ (1 / 4 : ℝ) = 2 ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add_one two_ne_zero,
      ← Real.rpow_add two_pos]
    norm_num
  have hπ : √π ≠ 0 := by positivity
  rw [parabolicCylinderWZero_def, mul_pow, Real.sq_sqrt (norm_nonneg _),
    parabolicCylinderU_zero_right, deriv_parabolicCylinderU_zero_right]
  simp only [norm_div, norm_mul, norm_neg, h₁, h₂, norm_real, Real.norm_of_nonneg (sqrt_nonneg π)]
  rw [← h2]
  field_simp

/-- `√(2π) W(a, 0)² = |Γ(½ + ia)| |U(ia, 0)|²`. -/
private theorem sqrt_mul_parabolicCylinderWZero_sq (a : ℝ) :
    √(2 * π) * parabolicCylinderWZero a ^ 2 =
      ‖Complex.Gamma (1 / 2 + a * I)‖ * ‖parabolicCylinderU (I * a) 0‖ ^ 2 := by
  have hg := norm_Gamma_half_pos a
  have h := exp_mul_parabolicCylinderU_mul_deriv a
  rw [show (-(√(2 * π) / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖)) : ℂ) =
    (-(√(2 * π) / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖)) : ℝ) by push_cast; rfl] at h
  replace h := congrArg (‖·‖) h
  rw [norm_mul, norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_real, norm_neg,
    Real.norm_of_nonneg (by positivity)] at h
  have hu : ‖deriv (parabolicCylinderU (I * a)) 0‖ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact (by positivity : √(2 * π) / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖) ≠ 0) h.symm
  rw [parabolicCylinderWZero_sq]
  generalize ‖Complex.Gamma (1 / 2 + a * I)‖ = g at h hg ⊢
  rw [eq_div_iff (by positivity)] at h
  rw [mul_div_assoc', div_eq_iff (by positivity), ← h]
  ring

/-- DLMF 12.2.17 at `z = 0`, where `U(−ia, 0)` is the conjugate of `U(ia, 0)`. -/
private theorem sqrt_mul_conj_parabolicCylinderU_zero (a : ℝ) :
    √(2 * π) / Complex.Gamma (1 / 2 + a * I) * conj (parabolicCylinderU (I * a) 0) =
      (rexp (π * a / 2) * cexp (π * I / 4) + rexp (-(π * a / 2)) * cexp (-(π * I / 4))) *
        parabolicCylinderU (I * a) 0 := by
  have h := parabolicCylinderU_connection_mul_I_reciprocal (I * a) 0 1 (.inl rfl)
  have hconj : parabolicCylinderU (-(I * a)) 0 = conj (parabolicCylinderU (I * a) 0) := by
    rw [← parabolicCylinderU_conj]
    simp
  have e₁ : cexp (-1 * I * π * (I * a / 2 - 1 / 4)) = rexp (π * a / 2) * cexp (π * I / 4) := by
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (-(π * a / 2) : ℂ) * I_sq
  have e₂ : cexp (1 * I * π * (I * a / 2 - 1 / 4)) =
      rexp (-(π * a / 2)) * cexp (-(π * I / 4)) := by
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    linear_combination (π * a / 2 : ℂ) * I_sq
  rw [mul_zero, neg_zero, hconj, e₁, e₂] at h
  rw [mul_comm (a : ℂ) I, h, add_mul]

/-- The square of `e^{i(π/8 + φ₂/2)} U(ia, 0)` is `W(a, 0)² (e^{πa/2} + i e^{−πa/2})`. -/
private theorem exp_mul_parabolicCylinderU_zero_sq (a : ℝ) :
    (cexp (I * (π / 8 + gammaHalfPhase a / 2)) * parabolicCylinderU (I * a) 0) ^ 2 =
      parabolicCylinderWZero a ^ 2 * (rexp (π * a / 2) + I * rexp (-(π * a / 2))) := by
  have h := sqrt_mul_conj_parabolicCylinderU_zero a
  have e₃ : cexp (I * (π / 8 + gammaHalfPhase a / 2)) ^ 2 =
      cexp (π * I / 4) * cexp (gammaHalfPhase a * I) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  have hic := exp_pi_mul_I_div_four_eq_I_mul_exp_neg_pi_mul_I_div_four.symm
  rw [mul_comm I (a : ℂ), Gamma_one_half_add_mul_I a] at h
  have hW := congrArg (ofReal : ℝ → ℂ) (sqrt_mul_parabolicCylinderWZero_sq a)
  have hG : ‖Complex.Gamma (1 / 2 + a * I)‖ ^ 2 *
      (rexp (π * a / 2) ^ 2 + rexp (-(π * a / 2)) ^ 2) = √(2 * π) ^ 2 := by
    rw [Real.sq_sqrt (by positivity), ← norm_Gamma_half_sq_mul a, sq (rexp _), sq (rexp _),
      Real.exp_half_mul_exp_half, Real.exp_neg_half_mul_exp_neg_half]
  replace hG := congrArg (ofReal : ℝ → ℂ) hG
  have hg : (‖Complex.Gamma (1 / 2 + a * I)‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (norm_Gamma_half_pos a).ne'
  have he := Complex.exp_ne_zero (gammaHalfPhase a * I)
  have hS : (√(2 * π) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hg he)] at h
  simp only [ofReal_mul (√(2 * π)), ofReal_mul (‖_‖), ofReal_mul (‖_‖ ^ 2), ofReal_pow,
    ofReal_add] at hW hG
  rw [← mul_conj', mul_comm I (a : ℂ)] at hW
  rw [mul_pow, e₃, mul_comm I (a : ℂ)]
  refine mul_left_cancel₀ (pow_ne_zero 2 hS) ?_
  generalize (rexp (π * a / 2) : ℂ) = A at h hG ⊢
  generalize (rexp (-(π * a / 2)) : ℂ) = B at h hG ⊢
  generalize parabolicCylinderU (a * I) 0 = u at h hW ⊢
  generalize (‖Complex.Gamma (1 / 2 + a * I)‖ : ℂ) = g at h hW hG
  generalize (√(2 * π) : ℂ) = S at h hW hG ⊢
  generalize cexp (gammaHalfPhase a * I) = e at h ⊢
  generalize cexp (-(π * I / 4)) = c at h hic
  generalize cexp (π * I / 4) = d at h hic ⊢
  linear_combination (-S * (A + I * B)) * hW - (A + I * B) * g * u * h -
    g ^ 2 * e * u ^ 2 * (B ^ 2 * hic + A * B * c * I_sq - A * B * I * hic) - d * e * u ^ 2 * hG

/-- The left side of the comparison of values at `0`: `√2 e^{πa/4} e^{iρ} U(ia, 0)` with
`ρ = π/8 + φ₂(a)/2`. -/
private def rotatedU (a : ℝ) : ℂ :=
  √2 * rexp (π * a / 4) *
    (cexp (I * (π / 8 + gammaHalfPhase a / 2)) * parabolicCylinderU (I * a) 0)

/-- The right side of the comparison of values at `0`: `W(a, 0) (k^{−1/2} + i k^{1/2})`. -/
private def rotatedW (a : ℝ) : ℂ :=
  parabolicCylinderWZero a * ((√(weberK a) : ℂ)⁻¹ + I * √(weberK a))

/-- `rotatedW` has positive real part. -/
private theorem rotatedW_re_pos (a : ℝ) : 0 < (rotatedW a).re := by
  have h : (rotatedW a).re = parabolicCylinderWZero a * (√(weberK a))⁻¹ := by
    simp [rotatedW, ← ofReal_inv]
  rw [h]
  exact mul_pos (parabolicCylinderWZero_pos a) (inv_pos.2 (Real.sqrt_pos.2 (weberK_pos a)))

/-- `(√2 e^{πa/4})² = 2 e^{πa/2}`. -/
private theorem sqrt_two_mul_exp_sq (a : ℝ) :
    ((√2 : ℂ) * rexp (π * a / 4)) ^ 2 = 2 * rexp (π * a / 2) := by
  rw [← ofReal_mul, ← ofReal_pow, mul_pow, Real.sq_sqrt zero_le_two, ← Real.exp_natCast_mul]
  push_cast
  ring_nf

/-- The two values at `0` have the same square. -/
private theorem rotatedU_sq (a : ℝ) : rotatedU a ^ 2 = rotatedW a ^ 2 := by
  have hAB : (rexp (π * a / 2) : ℂ) * rexp (-(π * a / 2)) = 1 := by
    rw [← ofReal_mul, Real.exp_half_mul_exp_neg_half, ofReal_one]
  rw [rotatedU, rotatedW, mul_pow, sqrt_two_mul_exp_sq, exp_mul_parabolicCylinderU_zero_sq,
    mul_pow, weberK_add_sq]
  linear_combination 2 * (parabolicCylinderWZero a : ℂ) ^ 2 * I * hAB

/-- At `a = 0`, `rotatedU` has positive real part. -/
private theorem rotatedU_zero_re_pos : 0 < (rotatedU 0).re := by
  have hpos := (parabolicCylinderU_ofReal_pos (a := 0) (by norm_num) 0).2
  have him := parabolicCylinderU_ofReal_im 0 0
  have hc : 0 < Real.cos (π / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have he : cexp (I * (π / 8)) = cexp ((π / 8 : ℝ) * I) := by
    push_cast
    ring_nf
  rw [ofReal_zero] at him hpos
  simp only [rotatedU, gammaHalfPhase_zero, ofReal_zero, mul_zero, zero_div, add_zero,
    Real.exp_zero, ofReal_one, mul_one, he]
  rw [re_ofReal_mul, mul_re, him, mul_zero, sub_zero, exp_ofReal_mul_I_re]
  positivity

/-- **The values at `0`**: `√2 e^{πa/4} e^{iρ} U(ia, 0) = W(a, 0) (k^{−1/2} + i k^{1/2})` with
`ρ = π/8 + φ₂(a)/2`. -/
private theorem rotatedU_eq_rotatedW (a : ℝ) : rotatedU a = rotatedW a := by
  have hU : Continuous rotatedU := by
    have hU : Continuous fun a : ℝ => parabolicCylinderU (I * a) 0 :=
      (differentiable_parabolicCylinderU_left 0).continuous.comp (by fun_prop)
    unfold rotatedU
    fun_prop
  have hW : Continuous rotatedW := by
    have hk : Continuous fun a => (√(weberK a) : ℂ) := by
      unfold weberK
      fun_prop
    have hk' := hk.inv₀ fun a => ofReal_ne_zero.2 (Real.sqrt_pos.2 (weberK_pos a)).ne'
    exact Continuous.mul (by fun_prop) (hk'.add (by fun_prop))
  -- the squares agree everywhere, and at `a = 0` both real parts are positive
  have h0 : rotatedU 0 = rotatedW 0 := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 (rotatedU_sq 0)).resolve_right fun h => ?_
    have h1 := rotatedU_zero_re_pos
    rw [h, neg_re] at h1
    linarith [rotatedW_re_pos 0]
  exact isPreconnected_univ.eq_of_sq_eq hU.continuousOn hW.continuousOn
    (fun a _ => rotatedU_sq a) (fun {a} _ h => (rotatedW_re_pos a).ne' (by rw [h, zero_re]))
    (Set.mem_univ 0) h0 (Set.mem_univ a)

/-- `e^{πa/2} √(2π) / |Γ(½ + ia)| = (k^{−1} + k)/2`: both sides are `√(1 + e^{2πa})`. -/
private theorem exp_mul_sqrt_div_norm_Gamma_half (a : ℝ) :
    rexp (π * a / 2) * √(2 * π) / ‖Complex.Gamma (1 / 2 + a * I)‖ =
      ((weberK a)⁻¹ + weberK a) / 2 := by
  have hg := norm_Gamma_half_pos a
  have hk := weberK_pos a
  refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  have hA : rexp (π * a / 2) ^ 2 = rexp (π * a) := by
    rw [sq, Real.exp_half_mul_exp_half]
  have hAB : rexp (π * a) * rexp (-(π * a)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [weberK_inv_add_sq, div_pow, mul_pow, Real.sq_sqrt (by positivity),
    ← norm_Gamma_half_sq_mul a, hA, div_eq_iff (by positivity)]
  linear_combination ‖Complex.Gamma (1 / 2 + a * I)‖ ^ 2 * hAB

/-- **The derivatives at `0`**:
`√2 e^{πa/4} e^{iρ} e^{−iπ/4} U′(ia, 0) = W′(a, 0) (k^{−1/2} − i k^{1/2})` with
`ρ = π/8 + φ₂(a)/2`. -/
private theorem exp_mul_deriv_parabolicCylinderU_zero_eq (a : ℝ) :
    √2 * rexp (π * a / 4) * (cexp (I * (π / 8 + gammaHalfPhase a / 2)) *
        (cexp (-(π * I / 4)) * deriv (parabolicCylinderU (I * a)) 0)) =
      parabolicCylinderWDerivZero a * ((√(weberK a) : ℂ)⁻¹ - I * √(weberK a)) := by
  -- multiply by the identity for the values, and use the Wronskians
  refine mul_left_cancel₀ (fun h => (rotatedW_re_pos a).ne' (by rw [h, zero_re]) :
    rotatedW a ≠ 0) ?_
  have hW := congrArg (ofReal : ℝ → ℂ) (parabolicCylinderWZero_mul_parabolicCylinderWDerivZero a)
  have hK := congrArg (ofReal : ℝ → ℂ) (exp_mul_sqrt_div_norm_Gamma_half a)
  have hkk : (weberK a : ℂ) = √(weberK a) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (weberK_pos a).le]
  have hR : rotatedW a *
      (parabolicCylinderWDerivZero a * ((√(weberK a) : ℂ)⁻¹ - I * √(weberK a))) =
      -((rexp (π * a / 2) * √(2 * π) / ‖Complex.Gamma (1 / 2 + a * I)‖ : ℝ) : ℂ) := by
    push_cast [-ofReal_exp] at hW hK ⊢
    rw [rotatedW, hK, hkk]
    linear_combination ((√(weberK a) : ℂ)⁻¹ ^ 2 + √(weberK a) ^ 2) * hW -
      (parabolicCylinderWZero a * parabolicCylinderWDerivZero a * √(weberK a) ^ 2 : ℂ) * I_sq
  rw [hR, ← rotatedU_eq_rotatedW, rotatedU]
  have hA := sqrt_two_mul_exp_sq a
  have he : cexp (I * (π / 8 + gammaHalfPhase a / 2)) ^ 2 * cexp (-(π * I / 4)) =
      cexp (gammaHalfPhase a * I) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  have hu := exp_mul_parabolicCylinderU_mul_deriv a
  rw [← he] at hu
  push_cast [-ofReal_exp]
  generalize (‖Complex.Gamma (1 / 2 + a * I)‖ : ℂ) = g at hu ⊢
  linear_combination ((√2 : ℂ) * rexp (π * a / 4)) ^ 2 * hu - √(2 * π) / (2 * g) * hA

/-! ### The connection -/

/-- **`U` on a rotated line through `W(a, x)` and `W(a, −x)`**: with
`k = √(1 + e^{2πa}) − e^{πa}`,
`k^{−1/2} W(a, x) + i k^{1/2} W(a, −x) = √2 e^{πa/4} e^{i(π/8 + φ₂(a)/2)} U(ia, x e^{−iπ/4})`
for all real `a` and `x`. -/
theorem parabolicCylinderW_add_I_mul_parabolicCylinderW_neg (a x : ℝ) :
    let k := √(1 + rexp (2 * π * a)) - rexp (π * a)
    (√k : ℂ)⁻¹ * parabolicCylinderW a x + I * √k * parabolicCylinderW a (-x) =
      √2 * rexp (π * a / 4) * cexp (I * (π / 8 + gammaHalfPhase a / 2)) *
        parabolicCylinderU (I * a) (x * cexp (-(π * I / 4))) := by
  intro k
  rw [show k = weberK a by rw [weberK]]
  have hc := exp_neg_pi_mul_I_div_four_sq
  have hd : I * (x * cexp (-(π * I / 4))) = cexp (π * I / 4) * x := by
    rw [exp_pi_mul_I_div_four_eq_I_mul_exp_neg_pi_mul_I_div_four]
    ring
  -- `u₁` and `u₂` at `(ia, x e^{−iπ/4})` through their values at `(−ia, e^{iπ/4} x)`
  have hE := parabolicCylinderEven_neg_I_mul (I * a) (x * cexp (-(π * I / 4)))
  have hO := parabolicCylinderOdd_neg_I_mul (I * a) (x * cexp (-(π * I / 4)))
  rw [hd] at hE hO
  have hU := congrFun (eq_parabolicCylinderEven_add_parabolicCylinderOdd
    (differentiable_parabolicCylinderU (I * a)) (deriv_deriv_parabolicCylinderU (I * a)))
    (x * cexp (-(π * I / 4)))
  have h₀ := rotatedU_eq_rotatedW a
  rw [rotatedU, rotatedW] at h₀
  have h₁ := exp_mul_deriv_parabolicCylinderU_zero_eq a
  rw [ofReal_parabolicCylinderW, ofReal_parabolicCylinderW, ofReal_neg, mul_neg,
    parabolicCylinderEven_neg_right, parabolicCylinderOdd_neg_right, hU, hE, hO]
  generalize parabolicCylinderEven (I * a) (x * cexp (-(π * I / 4))) = u₁
  generalize parabolicCylinderOdd (I * a) (x * cexp (-(π * I / 4))) = u₂
  linear_combination -u₁ * h₀ - cexp (-(π * I / 4)) * I * u₂ * h₁ +
    √2 * rexp (π * a / 4) * cexp (I * (π / 8 + gammaHalfPhase a / 2)) *
      deriv (parabolicCylinderU (I * a)) 0 * u₂ * (I * hc - I_sq)

/-- **The connection of `W` with `U`**, in real form: with `k = √(1 + e^{2πa}) − e^{πa}` and
`ρ = π/8 + φ₂(a)/2`,
`W(a, x) = 2 √(k/2) e^{πa/4} Re (e^{iρ} U(ia, x e^{−iπ/4}))` for all real `a` and `x`. The two terms
of DLMF 12.14.4 (`Real.parabolicCylinderW_eq`) are the complex conjugates of each other. -/
theorem parabolicCylinderW_eq_mul_re (a x : ℝ) :
    let k := √(1 + rexp (2 * π * a)) - rexp (π * a)
    let ρ := π / 8 + gammaHalfPhase a / 2
    parabolicCylinderW a x = 2 * √(k / 2) * rexp (π * a / 4) *
      (cexp (I * ρ) * parabolicCylinderU (I * a) (x * cexp (-(π * I / 4)))).re := by
  intro k ρ
  have hk : √k ≠ 0 := (Real.sqrt_pos.2 (sqrt_one_add_exp_sub_exp_pos a)).ne'
  have hk2 : 2 * √(k / 2) = √k * √2 := by
    rw [Real.sqrt_div' k zero_le_two]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  -- the real part of the identity for `W(a, x)` and `W(a, −x)`
  have h : (√k)⁻¹ * parabolicCylinderW a x = √2 * rexp (π * a / 4) *
      (cexp (I * ρ) * parabolicCylinderU (I * a) (x * cexp (-(π * I / 4)))).re := by
    rw [← re_ofReal_mul]
    convert congrArg Complex.re (parabolicCylinderW_add_I_mul_parabolicCylinderW_neg a x) using 1
    · simp [k, ← ofReal_inv]
    · push_cast [ρ]
      ring_nf
  rw [hk2, mul_assoc (√k), mul_assoc (√k), ← h, mul_inv_cancel_left₀ hk]

/-- **The connection of `W` with `U`** (DLMF 12.14.4): with `k = √(1 + e^{2πa}) − e^{πa}` and
`ρ = π/8 + φ₂(a)/2`, where `φ₂ = Real.gammaHalfPhase` is the continuous phase of `Γ(½ + ia)`,
`W(a, x) = √(k/2) e^{πa/4} (e^{iρ} U(ia, x e^{−iπ/4}) + e^{−iρ} U(−ia, x e^{iπ/4}))`
for all real `a` and `x`. -/
theorem parabolicCylinderW_eq (a x : ℝ) :
    let k := √(1 + rexp (2 * π * a)) - rexp (π * a)
    let ρ := π / 8 + gammaHalfPhase a / 2
    (parabolicCylinderW a x : ℂ) = √(k / 2) * rexp (π * a / 4) *
      (cexp (I * ρ) * parabolicCylinderU (I * a) (x * cexp (-(π * I / 4))) +
        cexp (-(I * ρ)) * parabolicCylinderU (-(I * a)) (x * cexp (π * I / 4))) := by
  intro k ρ
  -- the second term is the complex conjugate of the first
  have hc : cexp (-(I * ρ)) * parabolicCylinderU (-(I * a)) (x * cexp (π * I / 4)) =
      conj (cexp (I * ρ) * parabolicCylinderU (I * a) (x * cexp (-(π * I / 4)))) := by
    rw [map_mul, ← parabolicCylinderU_conj, ← exp_conj]
    simp only [map_mul, conj_exp_neg_pi_mul_I_div_four, conj_ofReal, conj_I, neg_mul]
  have h : parabolicCylinderW a x = 2 * √(k / 2) * rexp (π * a / 4) *
      (cexp (I * ρ) * parabolicCylinderU (I * a) (x * cexp (-(π * I / 4)))).re :=
    parabolicCylinderW_eq_mul_re a x
  rw [hc, add_conj, h]
  push_cast
  ring

end Real
