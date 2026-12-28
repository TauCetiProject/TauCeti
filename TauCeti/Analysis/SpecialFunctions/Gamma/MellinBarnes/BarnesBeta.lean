/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.SpecialFunctions.Trigonometric.ExpForm

/-!
# Barnes's Beta integral and the modulus integral

For `-Re a < c < Re b` and `z` in the cut plane `Complex.slitPlane`, **Barnes's Beta integral**
(DLMF 5.13.1) is

`(2π)⁻¹ ∫_ℝ Γ(c + i y + a) Γ(b - c - i y) z^{-(c + i y)} dy = Γ(a + b) z^a (1 + z)^{-a-b}`,

the Mellin–Barnes form of `(1 + z)^{-a-b}` shifted by `a`. Taking `a = b` real, `c = 0` and
`z = e^{i(2b' - π)}` for `0 < b' < π` turns the integrand into `|Γ(a + i t)|² e^{(2b' - π) t}` and
gives the **modulus integral** (DLMF 5.13.2)

`(2π)⁻¹ ∫_ℝ |Γ(a + i t)|² e^{(2b' - π) t} dt = Γ(2a) / (2 sin b')^{2a}`   for `a > 0`.

Both rest on the slit-plane Mellin–Barnes representation
`Complex.integral_Gamma_mul_Gamma_sub_mul_cpow_neg`.

## Main results

* `Complex.integral_Gamma_mul_Gamma_mul_cpow`: Barnes's Beta integral (DLMF 5.13.1) on
  `Complex.slitPlane`.
* `Complex.integral_norm_Gamma_sq_mul_exp`: the modulus integral (DLMF 5.13.2).

## References

* NIST Digital Library of Mathematical Functions, equations 5.13.1 and 5.13.2.
* G. E. Andrews, R. Askey, and R. Roy, *Special Functions*, Cambridge University Press, 1999,
  (2.4.4), p. 86.
* B. Braams, `lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>, file
  `DLMF/Gamma/Integrals/BarnesIntegrals.lean` (`mellin_barnes_beta` for `z > 0`,
  `mellin_barnes_norm_sq` for `0 < b' < π / 2`), whose shift argument for 5.13.1 is followed here.
-/

public section

open Real MeasureTheory
open Complex hiding exp log
open scoped ComplexConjugate

namespace Complex

/-- **Barnes's Beta integral** (DLMF 5.13.1): for `-Re a < c < Re b` and `z ∈ Complex.slitPlane`,
`(2π)⁻¹ ∫_ℝ Γ(c + i y + a) Γ(b - c - i y) z^{-(c + i y)} dy = Γ(a + b) z^a (1 + z)^{-a-b}`. -/
theorem integral_Gamma_mul_Gamma_mul_cpow {a b z : ℂ} {c : ℝ} (hca : -a.re < c) (hcb : c < b.re)
    (hz : z ∈ slitPlane) :
    1 / (2 * π) * ∫ y : ℝ, Gamma (c + I * y + a) * Gamma (b - c - I * y) * z ^ (-(c + I * y)) =
      Gamma (a + b) * z ^ a * (1 + z) ^ (-a - b) := by
  have hz0 : z ≠ 0 := slitPlane_ne_zero hz
  have h := integral_Gamma_mul_Gamma_sub_mul_cpow_neg (a := a + b) (σ := c + a.re)
    (by linarith) (by simp only [add_re]; linarith) hz
  rw [← integral_add_right_eq_self _ a.im] at h
  -- after the shift `y ↦ y + Im a` the integrand is `z^{-a}` times the integrand of 5.13.1
  have hpt (y : ℝ) :
      Gamma (((c + a.re : ℝ) : ℂ) + ((y + a.im : ℝ) : ℂ) * I) *
          Gamma (a + b - (((c + a.re : ℝ) : ℂ) + ((y + a.im : ℝ) : ℂ) * I)) *
          z ^ (-(((c + a.re : ℝ) : ℂ) + ((y + a.im : ℝ) : ℂ) * I)) =
        z ^ (-a) * (Gamma (c + I * y + a) * Gamma (b - c - I * y) * z ^ (-(c + I * y))) := by
    have e : ((c + a.re : ℝ) : ℂ) + ((y + a.im : ℝ) : ℂ) * I = c + I * y + a := by
      apply Complex.ext <;> simp
    rw [e, show a + b - (c + I * y + a) = b - c - I * y by ring,
      show -((c : ℂ) + I * y + a) = -a + -(c + I * y) by ring, cpow_add _ _ hz0]
    ring
  simp only [hpt, integral_const_mul] at h
  have hza : z ^ a * z ^ (-a) = 1 := by rw [← cpow_add _ _ hz0, add_neg_cancel, cpow_zero]
  rw [one_div, show -a - b = -(a + b) by ring]
  linear_combination z ^ a * h - ((2 * π : ℂ)⁻¹ *
    ∫ y : ℝ, Gamma (c + I * y + a) * Gamma (b - c - I * y) * z ^ (-(c + I * y))) * hza

/-- **The modulus integral** (DLMF 5.13.2): for `a > 0` and `0 < b < π`,
`(2π)⁻¹ ∫_ℝ |Γ(a + i t)|² e^{(2b - π) t} dt = Γ(2a) / (2 sin b)^{2a}`. -/
theorem integral_norm_Gamma_sq_mul_exp {a b : ℝ} (ha : 0 < a) (hb₀ : 0 < b) (hb₁ : b < π) :
    1 / (2 * π) * ∫ t : ℝ, ‖Gamma (a + I * t)‖ ^ 2 * Real.exp ((2 * b - π) * t) =
      Real.Gamma (2 * a) / (2 * Real.sin b) ^ (2 * a) := by
  -- `z = e^{2iφ}` with `φ = b - π/2`, so that `1 + z = 2 sin b e^{iφ}`
  set φ : ℝ := b - π / 2 with hφ
  have him : (2 * I * (φ : ℂ)).im = 2 * φ := by simp
  have hz : exp (2 * I * φ) ∈ slitPlane :=
    exp_mem_slitPlane_of_abs_im_lt (by rw [him, abs_lt]; constructor <;> linarith)
  have hsin : 0 < 2 * Real.sin b := by linarith [Real.sin_pos_of_pos_of_lt_pi hb₀ hb₁]
  have h := integral_Gamma_mul_Gamma_mul_cpow (a := a) (b := a) (c := 0)
    (by simpa using ha) (by simpa using ha) hz
  have hpow (s : ℂ) : exp (2 * I * φ) ^ s = exp (s * (2 * I * φ)) :=
    TauCeti.exp_cpow (by rw [him]; linarith) (by rw [him]; linarith) s
  have hone : 1 + exp (2 * I * φ) = ((2 * Real.sin b : ℝ) : ℂ) * exp (I * φ) := by
    rw [one_add_exp_two_mul_I_mul, ← Real.cos_sub_pi_div_two, ← hφ]
    push_cast
    ring
  have himI : (I * (φ : ℂ)).im = φ := by simp
  have hpowI (s : ℂ) : exp (I * φ) ^ s = exp (s * (I * φ)) :=
    TauCeti.exp_cpow (by rw [himI]; linarith [pi_pos]) (by rw [himI]; linarith) s
  rw [hone, ofReal_mul_cpow hsin.le, hpowI, hpow] at h
  apply ofReal_injective
  rw [ofReal_mul, ← integral_complex_ofReal, ofReal_div (Real.Gamma _), ofReal_cpow hsin.le,
    ← Gamma_ofReal]
  convert h using 2
  · norm_num
  · refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only
    have hconj : conj ((a : ℂ) + I * t) = a - I * t := by simp [sub_eq_add_neg]
    rw [ofReal_mul, ofReal_pow, ← mul_conj', ← Gamma_conj, hconj, hpow, ofReal_exp]
    simp only [ofReal_zero, zero_add, sub_zero, add_comm (I * (t : ℂ))]
    congr 2
    push_cast [hφ]
    linear_combination (2 * t * (b - π / 2) : ℂ) * I_sq
  · have hexp : exp (a * (2 * I * φ)) * exp ((-a - a) * (I * φ)) = 1 := by
      rw [← exp_add, ← exp_zero]
      congr 1
      ring
    rw [div_eq_mul_inv, ← cpow_neg, show ((2 * a : ℝ) : ℂ) = a + a by push_cast; ring,
      show -((a : ℂ) + a) = -a - a by ring]
    linear_combination (-Gamma (a + a) * ((2 * Real.sin b : ℝ) : ℂ) ^ (-a - a : ℂ)) * hexp

end Complex
