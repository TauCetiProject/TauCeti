/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Analysis.SpecialFunctions.ParabolicCylinder.Functions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.ParabolicCylinder
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.HalfLineExpKernel

/-!
# Half-line integrals of Weber's function with an algebraic kernel

For `Re z > 0`, Weber's function `U(a, z)` (`TauCeti.parabolicCylinderU`) has the integral
representations

* `U(a, z) = z e^{−z²/4} / Γ(a/2 + ¼) · ∫₀^∞ t^{a/2−¾} e^{−t} (z² + 2t)^{−a/2−¾} dt` for
  `Re a > −½` (DLMF 12.5.2);
* `U(a, z) = e^{−z²/4} / Γ(a/2 + ¾) · ∫₀^∞ t^{a/2−¼} e^{−t} (z² + 2t)^{−a/2−¼} dt` for
  `Re a > −3/2` (DLMF 12.5.3).

The powers are principal. They are holomorphic in `z` on the half-plane `Re z > 0`, which squares
into the plane slit along the negative real axis.

## Main results

* `TauCeti.integrableOn_cpow_mul_cexp_neg_mul_add_two_mul_cpow_iff`: for `w` in the slit plane and
  every `p`, the integrand `t^s e^{−t} (w + 2t)^p` is integrable on `(0, ∞)` exactly when
  `Re s > −1`. With `w = z²` this covers both formulas.
* `TauCeti.parabolicCylinderU_eq_mul_integral_cpow`: DLMF 12.5.2.
* `TauCeti.parabolicCylinderU_eq_integral_cpow`: DLMF 12.5.3.

## Implementation notes

Apply the slit-plane integral `Complex.kummerU_eq_cpow_mul_integral` at `z²/2` with lower parameters
`½` and `3/2`. Extracting the factor of two from the shifted power gives the two kernels.

## References

* *NIST Digital Library of Mathematical Functions*, [§12.5(i)](https://dlmf.nist.gov/12.5.i),
  equations 12.5.2 and 12.5.3.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions
  of Mathematical Physics*, 3rd ed., Springer, 1966, §8.1.4, p. 328.

The proofs are adapted from `DLMF/ParabolicCylinder/IntegralTools.lean` and
`DLMF/ParabolicCylinder/Integrals/Representations.lean` of B. Braams, `lean-DLMF`
(<https://github.com/bjbraams/lean-DLMF>).
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

/-! ### The integral as a function of the base point -/

/-- Extract the scale factor to put the kernel in the slit-plane integral form. -/
private theorem cpow_mul_cexp_neg_mul_add_two_mul_cpow (s p w : ℂ) (t : ℝ) :
    (t : ℂ) ^ s * cexp (-t) * (w + 2 * t) ^ p =
      2 ^ p * ((t : ℂ) ^ s * cexp (-t) * ((t : ℂ) + w / 2) ^ p) := by
  rw [show w + 2 * t = ((2 : ℝ) : ℂ) * (t + w / 2) by push_cast; ring,
    ofReal_mul_cpow zero_le_two, ofReal_ofNat]
  ring

/-- For `w` in the slit plane and every `p`, the integrand `t^s e^{−t} (w + 2t)^p` of DLMF 12.5.2
and 12.5.3 is integrable on `(0, ∞)` exactly when `Re s > −1`. -/
theorem integrableOn_cpow_mul_cexp_neg_mul_add_two_mul_cpow_iff {s w : ℂ} (p : ℂ)
    (hw : w ∈ slitPlane) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s * cexp (-t) * (w + 2 * t) ^ p) (Ioi 0) ↔ -1 < s.re := by
  simp_rw [cpow_mul_cexp_neg_mul_add_two_mul_cpow]
  rw [IntegrableOn, integrable_const_mul_iff
    (isUnit_iff_ne_zero.2 (cpow_ne_zero_iff.mpr (Or.inl two_ne_zero))), ← IntegrableOn]
  exact integrableOn_cpow_mul_cexp_neg_mul_add_cpow_iff p
    (by simpa using div_ofReal_mem_slitPlane hw zero_lt_two)

/-- Rescale the shifted power in Tricomi's integral to match the Weber kernels. -/
private theorem two_cpow_neg_mul_kummerU_div_two {w a : ℂ} (hw : w ∈ slitPlane) (b : ℂ)
    (ha : 0 < a.re) :
    2 ^ (-a) * kummerU a b (w / 2) = w ^ (1 - b) / Gamma a *
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-t) * (w + 2 * t) ^ (b - a - 1) := by
  rw [kummerU_eq_cpow_mul_integral ha (by simpa using div_ofReal_mem_slitPlane hw zero_lt_two)]
  simp_rw [cpow_mul_cexp_neg_mul_add_two_mul_cpow, integral_const_mul]
  have he : (w / 2) ^ (1 - b) = w ^ (1 - b) / 2 ^ (1 - b) := by
    simpa using div_ofReal_cpow zero_le_two w (1 - b)
  rw [he, show -a = (b - a - 1) + (1 - b) by ring, cpow_add _ _ two_ne_zero]
  have h₂ : (2 : ℂ) ^ (1 - b) ≠ 0 := cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  generalize (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a - 1) * cexp (-t) *
    ((t : ℂ) + w / 2) ^ (b - a - 1)) = J
  field_simp

/-! ### Weber's function -/

/-- **DLMF 12.5.2**: for `Re a > −½` and `Re z > 0`,
`U(a, z) = z e^{−z²/4} / Γ(a/2 + ¼) · ∫₀^∞ t^{a/2−¾} e^{−t} (z² + 2t)^{−a/2−¾} dt`. -/
theorem parabolicCylinderU_eq_mul_integral_cpow {a z : ℂ} (ha : -1 / 2 < a.re) (hz : 0 < z.re) :
    parabolicCylinderU a z = z * cexp (-z ^ 2 / 4) / Gamma (1 / 4 + a / 2) *
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a / 2 - 3 / 4) * cexp (-t) *
        (z ^ 2 + 2 * t) ^ (-a / 2 - 3 / 4) := by
  have hw : z ^ 2 ∈ slitPlane := by simpa only [sq] using mul_mem_slitPlane_of_re_pos hz hz
  have h := two_cpow_neg_mul_kummerU_div_two hw (a := a / 2 + 1 / 4) (1 / 2) (by simp; linarith)
  rw [show a / 2 + 1 / 4 - 1 = a / 2 - 3 / 4 by ring,
    show (1 / 2 : ℂ) - (a / 2 + 1 / 4) - 1 = -a / 2 - 3 / 4 by ring,
    show (1 : ℂ) - 1 / 2 = 2⁻¹ by ring, sq_cpow_two_inv hz, add_comm (a / 2)] at h
  rw [parabolicCylinderU_eq_kummerU_one_half a (ne_zero_of_re_pos hz)
    (neg_pi_div_two_lt_arg_iff.2 (.inl hz)) (arg_le_pi_div_two_iff.2 (.inl hz.le)),
    add_comm (a / 2)]
  linear_combination cexp (-z ^ 2 / 4) * h

/-- **DLMF 12.5.3**: for `Re a > −3/2` and `Re z > 0`,
`U(a, z) = e^{−z²/4} / Γ(a/2 + ¾) · ∫₀^∞ t^{a/2−¼} e^{−t} (z² + 2t)^{−a/2−¼} dt`. -/
theorem parabolicCylinderU_eq_integral_cpow {a z : ℂ} (ha : -3 / 2 < a.re) (hz : 0 < z.re) :
    parabolicCylinderU a z = cexp (-z ^ 2 / 4) / Gamma (3 / 4 + a / 2) *
      ∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a / 2 - 1 / 4) * cexp (-t) *
        (z ^ 2 + 2 * t) ^ (-a / 2 - 1 / 4) := by
  have hw : z ^ 2 ∈ slitPlane := by simpa only [sq] using mul_mem_slitPlane_of_re_pos hz hz
  have h := two_cpow_neg_mul_kummerU_div_two hw (a := a / 2 + 3 / 4) (3 / 2) (by simp; linarith)
  rw [show a / 2 + 3 / 4 - 1 = a / 2 - 1 / 4 by ring,
    show (3 / 2 : ℂ) - (a / 2 + 3 / 4) - 1 = -a / 2 - 1 / 4 by ring,
    show (1 : ℂ) - 3 / 2 = -2⁻¹ by ring, cpow_neg (z ^ 2), sq_cpow_two_inv hz,
    add_comm (a / 2)] at h
  rw [parabolicCylinderU_eq_kummerU_three_halves a (ne_zero_of_re_pos hz)
    (neg_pi_div_two_lt_arg_iff.2 (.inl hz)) (arg_le_pi_div_two_iff.2 (.inl hz.le)),
    add_comm (a / 2)]
  linear_combination z * cexp (-z ^ 2 / 4) * h + cexp (-z ^ 2 / 4) / Gamma (3 / 4 + a / 2) *
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (a / 2 - 1 / 4) * cexp (-t) *
      (z ^ 2 + 2 * t) ^ (-a / 2 - 1 / 4)) * mul_inv_cancel₀ (ne_zero_of_re_pos hz)

end TauCeti
