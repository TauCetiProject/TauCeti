/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.SpecialFunctions.Gaussian.Laplace.Product
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Connection
import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.LaplaceForm
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Function.Jacobian.OneDim

/-!
# The product of two parabolic cylinder functions as a hyperbolic integral

For `−½ < Re a` and every complex `z`, the product of Weber's functions `U(a, z)` and `U(a, −z)`
is a single integral of an elementary function,

`U(a, z) U(a, −z) = √2/Γ(½ + a) ∫₀^∞ e^{−2at − z² tanh(t)/2}/√(sinh 2t) dt`.

At `−a` and `i z` the left side is, up to a Gamma factor, a sum of two squares
(`TauCeti.parabolicCylinderV_sq_add_sq`). This gives DLMF 12.12.4: for `Re a < ½`,

`U(a, z)² + Ū(a, z)² = 2^{3/2}/π · Γ(½ − a) ∫₀^∞ e^{2at + z² tanh(t)/2}/√(sinh 2t) dt`,

where `Ū(a, z) = Γ(½ − a) V(a, z)` (DLMF 12.2.21). It is the analogue for Weber's equation of
Nicholson's integral for `J_ν² + Y_ν²`.

## Main results

* `TauCeti.integrableOn_cexp_mul_tanh_div_sqrt_sinh`: the integrals converge absolutely.
* `TauCeti.parabolicCylinderU_mul_parabolicCylinderU_neg_eq_integral`: the product formula.
* `TauCeti.parabolicCylinderU_sq_add_sq_eq_integral`: DLMF 12.12.4.

## Proof

Both factors are Laplace integrals (DLMF 12.5.1), so their product is given by
`TauCeti.integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_mul_neg` at `b = ½`. The substitution
`x = e^{2t} − 1` in that integral gives the formula.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.12](https://dlmf.nist.gov/12.12),
  equation 12.12.4, and [§12.2(vi)](https://dlmf.nist.gov/12.2.vi), equation 12.2.21.
-/

public section

open Complex MeasureTheory Set
open scoped Real

namespace TauCeti

/-! ### The substitution `x = e^{2t} - 1` -/

/-- `√x √(2 + x) = √2 eᵗ √(sinh 2t)` for `x = e^{2t} - 1`, inverted. -/
private theorem inv_sqrt_mul_inv_sqrt_exp_two_mul_sub_one {t : ℝ} (ht : 0 < t) :
    (√(Real.exp (2 * t) - 1))⁻¹ * (√(2 + (Real.exp (2 * t) - 1)))⁻¹ =
      (√2 * Real.exp t * √(Real.sinh (2 * t)))⁻¹ := by
  have hsub : 0 < Real.exp (2 * t) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by linarith))
  rw [← mul_inv, ← Real.sqrt_mul hsub.le, ← Real.sqrt_sq (Real.exp_pos t).le,
    ← Real.sqrt_mul zero_le_two, ← Real.sqrt_mul (by positivity), Real.sinh_eq, Real.exp_neg,
    ← Real.exp_natCast_mul, Nat.cast_ofNat]
  congr 2
  field_simp
  ring

/-- The integrand of `TauCeti.integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_mul_neg` at `b = ½`,
after the substitution `x = e^{2t} - 1`. -/
private theorem smul_subordinated_comp (α c : ℂ) {t : ℝ} (ht : 0 < t) :
    (2 * Real.exp (2 * t)) • (((√(Real.exp (2 * t) - 1))⁻¹ : ℝ) *
        (2 * (1 / 2) + (Real.exp (2 * t) - 1 : ℝ) : ℂ) ^ (-α) *
        ((4 * (1 / 2) + (Real.exp (2 * t) - 1 : ℝ) : ℂ) ^ (-(1 / 2) : ℂ) *
          cexp (c / (4 * (1 / 2) + (Real.exp (2 * t) - 1 : ℝ))))) =
      √2 * cexp (c / 2) *
        (cexp ((1 - 2 * α) * t - c * Real.tanh t / 2) / √(Real.sinh (2 * t))) := by
  have hsinh : 0 < Real.sinh (2 * t) := Real.sinh_pos_iff.2 (by linarith)
  have h₁ : (2 * (1 / 2) + (Real.exp (2 * t) - 1 : ℝ) : ℂ) = (Real.exp (2 * t) : ℝ) := by
    push_cast
    ring
  have h₂ : (4 * (1 / 2) + (Real.exp (2 * t) - 1 : ℝ) : ℂ) = (2 + (Real.exp (2 * t) - 1) : ℝ) := by
    push_cast
    ring
  have hpos : 0 ≤ 2 + (Real.exp (2 * t) - 1) := by linarith [Real.exp_pos (2 * t)]
  have hpow : ((Real.exp (2 * t) : ℝ) : ℂ) ^ (-α) = cexp (-(2 * α * t)) := by
    rw [ofReal_exp_cpow]
    push_cast
    ring_nf
  have htanh : (c / (2 + (Real.exp (2 * t) - 1) : ℝ) : ℂ) = c / 2 - c * Real.tanh t / 2 := by
    have h : (2 + (Real.exp (2 * t) - 1))⁻¹ = (1 - Real.tanh t) / 2 := by
      rw [Real.one_sub_tanh_div_two, Real.sigmoid_def, neg_neg]
      congr 1
      ring
    rw [div_eq_mul_inv, ← ofReal_inv, h]
    push_cast
    ring
  have hexp : (Real.exp (2 * t) : ℂ) * cexp (-(2 * α * t)) * cexp (c / 2 - c * Real.tanh t / 2) =
      cexp (c / 2) * Real.exp t * cexp ((1 - 2 * α) * t - c * Real.tanh t / 2) := by
    rw [ofReal_exp, ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add]
    push_cast
    ring_nf
  have hsq : (√2 : ℂ) * √2 = 2 := by
    rw [mul_self_ofReal_sqrt zero_le_two, ofReal_ofNat]
  have hs₀ : (√(Real.sinh (2 * t)) : ℂ) ≠ 0 := ofReal_sqrt_ne_zero hsinh
  have he₀ : (Real.exp t : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.exp_pos t).ne'
  have h2₀ : (√2 : ℂ) ≠ 0 := ofReal_sqrt_ne_zero two_pos
  have hroot' := congrArg ((↑) : ℝ → ℂ) (inv_sqrt_mul_inv_sqrt_exp_two_mul_sub_one ht)
  rw [ofReal_mul, ofReal_inv (_ * _), ofReal_mul, ofReal_mul] at hroot'
  rw [real_smul, h₁, h₂, hpow, cpow_neg, ← ofReal_sqrt_eq_cpow hpos, ← ofReal_inv, htanh,
    mul_mul_mul_comm, hroot', ofReal_mul, ofReal_ofNat]
  generalize cexp (-(2 * α * t)) = A at *
  generalize cexp (c / 2 - c * Real.tanh t / 2) = B at *
  generalize cexp ((1 - 2 * α) * t - c * Real.tanh t / 2) = C at *
  field_simp
  linear_combination 2 * hexp - cexp (c / 2) * Real.exp t * C * hsq

/-- The subordinated integral in the variable `t = log (1 + x) / 2`. -/
private theorem integral_subordinated_eq (α c : ℂ) :
    ∫ x in Ioi (0 : ℝ), ((√x)⁻¹ : ℝ) * (2 * (1 / 2) + x : ℂ) ^ (-α) *
        ((4 * (1 / 2) + x : ℂ) ^ (-(1 / 2) : ℂ) * cexp (c / (4 * (1 / 2) + x))) =
      √2 * cexp (c / 2) * ∫ t in Ioi (0 : ℝ),
        cexp ((1 - 2 * α) * t - c * Real.tanh t / 2) / √(Real.sinh (2 * t)) := by
  rw [← setIntegral_Ioi_comp_exp_mul_sub_one two_pos, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht => smul_subordinated_comp α c ht

/-! ### The product formula -/

/-- The integrand `e^{2at + c tanh(t)/2}/√(sinh 2t)` of DLMF 12.12.4, where `c = z²`, is integrable
on `(0, ∞)` for `Re a < ½` and every complex `c`. -/
theorem integrableOn_cexp_mul_tanh_div_sqrt_sinh {a : ℂ} (ha : a.re < 1 / 2) (c : ℂ) :
    IntegrableOn (fun t : ℝ => cexp (2 * a * t + c * Real.tanh t / 2) / √(Real.sinh (2 * t)))
      (Ioi 0) := by
  have h := integrableOn_inv_sqrt_mul_cpow_mul_cexp_div_Ioi (b := 1 / 2) (α := 1 / 2 - a)
    (by norm_num) (by simpa using ha) (-c)
  rw [← integrableOn_Ioi_comp_exp_mul_sub_one_iff two_pos] at h
  have h' := h.congr_fun (fun t ht => smul_subordinated_comp _ _ ht) measurableSet_Ioi
  rw [IntegrableOn, integrable_const_mul_iff (by simp)] at h'
  refine h'.congr (.of_forall fun t => ?_)
  ring_nf

/-- **A product formula for `U`**: for `−½ < Re a` and every complex `z`,
`U(a, z) U(a, −z) = √2/Γ(½ + a) ∫₀^∞ e^{−2at − z² tanh(t)/2}/√(sinh 2t) dt`. The integral converges
absolutely, by `TauCeti.integrableOn_cexp_mul_tanh_div_sqrt_sinh` at `−a` and `−z²`. -/
theorem parabolicCylinderU_mul_parabolicCylinderU_neg_eq_integral {a : ℂ} (ha : -1 / 2 < a.re)
    (z : ℂ) :
    parabolicCylinderU a z * parabolicCylinderU a (-z) = √2 / Gamma (1 / 2 + a) *
      ∫ t in Ioi (0 : ℝ), cexp (-2 * a * t - z ^ 2 * Real.tanh t / 2) /
        √(Real.sinh (2 * t)) := by
  have hα : 0 < (1 / 2 + a).re := by simp; linarith
  have hΓ := Gamma_ne_zero_of_re_pos hα
  have h := integral_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi_mul_neg (b := 1 / 2) (by norm_num) hα z
  rw [integral_subordinated_eq, show 1 / 2 + a - 1 = a - 1 / 2 by ring,
    show 1 - 2 * (1 / 2 + a) = -2 * a by ring] at h
  simp only [show ∀ s : ℂ, -(1 / 2) * s ^ 2 = -s ^ 2 / 2 by intro s; ring] at h
  have hexp : cexp (-z ^ 2 / 4) * cexp (-z ^ 2 / 4) * cexp (z ^ 2 / 2) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    ring_nf
  rw [parabolicCylinderU_eq_integral ha, parabolicCylinderU_eq_integral ha, neg_sq,
    mul_mul_mul_comm, h]
  generalize ∫ t in Ioi (0 : ℝ), cexp (-2 * a * t - z ^ 2 * Real.tanh t / 2) /
    √(Real.sinh (2 * t)) = J
  generalize Gamma (1 / 2 + a) = G at *
  linear_combination (norm := skip) √2 / G * J * hexp
  field

/-- **The integral for `U² + Ū²`** (DLMF 12.12.4): for `Re a < ½` and every complex `z`,
`U(a, z)² + Ū(a, z)² = 2^{3/2}/π · Γ(½ − a) ∫₀^∞ e^{2at + z² tanh(t)/2}/√(sinh 2t) dt`, where
`Ū(a, z) = Γ(½ − a) V(a, z)` (DLMF 12.2.21). The integral converges absolutely
(`TauCeti.integrableOn_cexp_mul_tanh_div_sqrt_sinh`). -/
theorem parabolicCylinderU_sq_add_sq_eq_integral {a : ℂ} (ha : a.re < 1 / 2) (z : ℂ) :
    parabolicCylinderU a z ^ 2 + (Gamma (1 / 2 - a) * parabolicCylinderV a z) ^ 2 =
      (2 : ℂ) ^ (3 / 2 : ℂ) / π * Gamma (1 / 2 - a) *
        ∫ t in Ioi (0 : ℝ), cexp (2 * a * t + z ^ 2 * Real.tanh t / 2) /
          √(Real.sinh (2 * t)) := by
  have hΓ : Gamma (1 / 2 - a) ≠ 0 := Gamma_ne_zero_of_re_pos (by simpa using ha)
  have hV := parabolicCylinderV_sq_add_sq a z
  have hU := parabolicCylinderU_mul_parabolicCylinderU_neg_eq_integral (a := -a)
    (by simp; linarith) (I * z)
  have hpow : (2 : ℂ) ^ (3 / 2 : ℂ) = 2 * √2 := by
    rw [show (3 / 2 : ℂ) = 1 + 1 / 2 by norm_num, cpow_add _ _ two_ne_zero, cpow_one,
      ofNat_cpow_one_half 2]
  have hint : ∫ t in Ioi (0 : ℝ), cexp (-2 * -a * t - (I * z) ^ 2 * Real.tanh t / 2) /
      √(Real.sinh (2 * t)) = ∫ t in Ioi (0 : ℝ), cexp (2 * a * t + z ^ 2 * Real.tanh t / 2) /
        √(Real.sinh (2 * t)) := by
    simp only [mul_pow, I_sq]
    ring_nf
  rw [hint, ← sub_eq_add_neg] at hU
  rw [hU] at hV
  rw [hpow]
  generalize ∫ t in Ioi (0 : ℝ), cexp (2 * a * t + z ^ 2 * Real.tanh t / 2) /
    √(Real.sinh (2 * t)) = J at *
  generalize Gamma (1 / 2 - a) = G at *
  field_simp at hV ⊢
  linear_combination hV

end TauCeti
