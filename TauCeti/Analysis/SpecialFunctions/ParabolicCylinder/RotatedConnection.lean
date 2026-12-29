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
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values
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
derivatives at `x = 0`. The Gamma duplication and reflection formulas determine
the phase of the squared initial value through the quotient Γ(¼ + ia/2) / Γ(¾ + ia/2).
Its norm fixes the real coefficient using the definition of `W(a, 0)`. The values are continuous
in `a` and never `0`, and they agree at `a = 0`, where both have positive real part. Thus they agree
for every `a`. The derivatives follow from the Wronskians DLMF 12.2.11 and 12.14.3 at `0`
which give the products of value and derivative.

The initial-value calculation follows B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>), `DLMF/ParabolicCylinder/Weber/Solutions.lean`
(`connection_scalar_identities`) and `DLMF/ParabolicCylinder/Weber/Representations.lean`
(`parabolicCylinderW_connection`).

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

/-- `(e^{iρ} U(ia, 0))² = √π / (2 |Γ(½ + ia)|) · e^{iπ/4} Γ(¼ + ia/2) / Γ(¾ + ia/2)`. -/
private theorem exp_mul_parabolicCylinderU_zero_sq_eq_Gamma_quotient (a : ℝ) :
    (cexp (I * (π / 8 + gammaHalfPhase a / 2)) * parabolicCylinderU (I * a) 0) ^ 2 =
      (√π / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖) : ℝ) *
      (cexp (π * I / 4) *
        (Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2))) := by
  have h₃ : Complex.Gamma (3 / 4 + I * a / 2) ≠ 0 := Gamma_ne_zero_of_re_pos (by simp)
  have hn : (‖Complex.Gamma (1 / 2 + a * I)‖ : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (norm_Gamma_half_pos a).ne'
  have he : cexp (I * (π / 8 + gammaHalfPhase a / 2)) ^ 2 =
      cexp (π * I / 4) * cexp (gammaHalfPhase a * I) := by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    push_cast
    ring_nf
  have h2 : (2 : ℂ) * ((2 : ℂ) ^ (-(I * a / 2 + 1 / 4))) ^ 2 = 2 ^ (1 / 2 - I * a) := by
    nth_rw 1 [← cpow_one (2 : ℂ)]
    rw [← cpow_nat_mul, ← cpow_add _ _ two_ne_zero]
    push_cast
    ring_nf
  rw [eq_div_of_mul_eq h₃
      (Gamma_quarter_add_mul_I_div_two_mul_Gamma_three_quarters_add_mul_I_div_two a), ← h2,
    parabolicCylinderU_zero_right, mul_pow, he, cpow_neg]
  push_cast
  generalize Complex.Gamma (3 / 4 + I * a / 2) = g at h₃ ⊢
  generalize (‖Complex.Gamma (1 / 2 + a * I)‖ : ℂ) = n at hn ⊢
  field_simp

/-- `e^{iπ/4} Γ(¼ + ia/2) / Γ(¾ + ia/2)` is a positive multiple of `e^{πa/2} + i e^{−πa/2}`. -/
private theorem exists_Gamma_quotient_eq (a : ℝ) : ∃ c : ℝ, 0 < c ∧
    cexp (π * I / 4) * (Complex.Gamma (1 / 4 + I * a / 2) / Complex.Gamma (3 / 4 + I * a / 2)) =
      c * (Real.exp (π * a / 2) + I * Real.exp (-(π * a / 2))) := by
  have hq := Gamma_quarter_add_mul_I_div_Gamma_three_quarters_add_mul_I (a / 2)
  rw [show I * ((a / 2 : ℝ) : ℂ) = I * a / 2 by push_cast; ring,
    show π * (a / 2) = π * a / 2 by ring] at hq
  have hs : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  have he : cexp (π * I / 4) = √2 * ((1 + I) / 2) := by
    rw [← exp_pi_mul_I_div_four_div_sqrt_two, mul_div_cancel₀ _ hs]
  refine ⟨normSq (Complex.Gamma (1 / 4 + I * a / 2)) / (2 * π),
    div_pos (normSq_pos.2 (Gamma_ne_zero_of_re_pos (by simp))) (by positivity), ?_⟩
  rw [hq, he, ← Real.cosh_sub_sinh, ← Real.cosh_add_sinh]
  generalize Real.cosh (π * a / 2) = C
  generalize Real.sinh (π * a / 2) = S
  generalize normSq (Complex.Gamma (1 / 4 + I * a / 2)) = g
  push_cast
  field_simp
  linear_combination (-(g * S) : ℂ) * I_sq

/-- The square of `e^{i(π/8 + φ₂/2)} U(ia, 0)` is `W(a, 0)² (e^{πa/2} + i e^{−πa/2})`. -/
private theorem exp_mul_parabolicCylinderU_zero_sq (a : ℝ) :
    (cexp (I * (π / 8 + gammaHalfPhase a / 2)) * parabolicCylinderU (I * a) 0) ^ 2 =
      parabolicCylinderWZero a ^ 2 * (rexp (π * a / 2) + I * rexp (-(π * a / 2))) := by
  obtain ⟨c, hc, h⟩ := exists_Gamma_quotient_eq a
  have hn := congrArg (‖·‖) h
  have he : ‖cexp (π * I / 4)‖ = 1 := by
    rw [show (π * I / 4 : ℂ) = (π / 4 : ℝ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  rw [norm_mul, he, one_mul, norm_mul, norm_real, Real.norm_of_nonneg hc.le,
    mul_comm I (rexp _ : ℂ), norm_add_mul_I, sq (rexp _), sq (rexp _), Real.exp_half_mul_exp_half,
    Real.exp_neg_half_mul_exp_neg_half, ← sqrt_two_mul_pi_div_norm_Gamma_one_half_add_mul_I,
    Real.sqrt_mul zero_le_two] at hn
  have h2 : ((2 : ℝ) ^ (-3 / 4 : ℝ)) ^ 2 * (2 * √2) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_one_add' zero_le_two
      (by norm_num), ← Real.rpow_add two_pos]
    norm_num
  rw [exp_mul_parabolicCylinderU_zero_sq_eq_Gamma_quotient, h, ← mul_assoc, ← ofReal_mul,
    ← ofReal_pow, parabolicCylinderWZero_def, mul_pow, Real.sq_sqrt (norm_nonneg _), hn]
  congr 2
  linear_combination -(√π / (2 * ‖Complex.Gamma (1 / 2 + a * I)‖) * c) * h2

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
  rw [weberK_inv_add_sq, mul_div_assoc, sqrt_two_mul_pi_div_norm_Gamma_one_half_add_mul_I,
    mul_pow, Real.sq_sqrt (by positivity), hA]
  linear_combination hAB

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
