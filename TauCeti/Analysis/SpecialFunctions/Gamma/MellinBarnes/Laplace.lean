/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.MellinBarnes.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin

/-!
# Laplace transforms as Mellin–Barnes integrals

The Cahen–Mellin integral writes `e^{-zt}` as an integral of `Γ(s) (zt)^{-s}` over a vertical line
`Re s = c`. Multiplying by `φ(t)`, integrating over `t > 0` and exchanging the integrals gives

`∫₀^∞ e^{-zt} φ(t) dt = (2π)⁻¹ ∫ Γ(c + iy) z^{-(c + iy)} 𝓜φ(1 - c - iy) dy`

for `c > 0` and `Re z > 0`, whenever the Mellin transform of `φ` converges absolutely on the line
`Re s = 1 - c`. This is the Parseval formula for Mellin transforms (DLMF 2.5.5) with the kernel
`e^{-t}`. The rate `z` may be complex because `Γ` decays exponentially on vertical lines.

For `φ(t) = t^{a - 1} / (1 + t²)` the Mellin transform is a product of two Gamma functions, and the
duplication formula for `Γ(2s)` turns the integrand into a product of four Gamma functions times
`((z / 2)²)^{-s}`.

## Main results

* `MellinConvergent.integral_cexp_neg_mul_smul_eq_mellinBarnes`: the formula, with the absolute
  convergence of the vertical integral.
* `Complex.integral_cexp_neg_mul_mul_cpow_div_one_add_sq_eq_mellinBarnes`: the Laplace transform of
  `t^{a - 1} / (1 + t²)` as an integral of four Gamma functions.

## References

* NIST *Digital Library of Mathematical Functions*, [§2.5(i)](https://dlmf.nist.gov/2.5.i).
* R. B. Paris and D. Kaminski, *Asymptotics and Mellin–Barnes Integrals*, Cambridge University
  Press, 2001, §3.1.
-/

public section

open Complex MeasureTheory Set
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The Laplace transform as a Mellin–Barnes integral.** Let `c > 0` and `Re z > 0`, and let the
Mellin transform of `φ` converge absolutely on the line `Re s = 1 - c`. Then
`y ↦ Γ(c + iy) z^{-(c + iy)} 𝓜φ(1 - c - iy)` is integrable, and
`∫₀^∞ e^{-zt} φ(t) dt = (2π)⁻¹ ∫ Γ(c + iy) z^{-(c + iy)} 𝓜φ(1 - c - iy) dy`. -/
theorem MellinConvergent.integral_cexp_neg_mul_smul_eq_mellinBarnes {φ : ℝ → E} {c : ℝ}
    (hφ : MellinConvergent φ (1 - c)) (hc : 0 < c) {z : ℂ} (hz : 0 < z.re) :
    Integrable (fun y : ℝ ↦ (Gamma (c + y * I) * z ^ (-((c : ℂ) + y * I))) •
        mellin φ (1 - (c + y * I))) ∧
      ∫ t in Ioi (0 : ℝ), cexp (-(z * t)) • φ t =
        (2 * π : ℂ)⁻¹ • ∫ y : ℝ, (Gamma (c + y * I) * z ^ (-((c : ℂ) + y * I))) •
          mellin φ (1 - (c + y * I)) := by
  by_cases hE : CompleteSpace E; swap
  · simp [mellin, integral_of_not_completeSpace hE]
  have hF := hφ.integrable_smul_cpow_smul (Asymptotics.integral_Gamma_mul_cpow_neg hc hz).1
    (w := fun y : ℝ ↦ 1 - ((c : ℂ) + y * I)) (by fun_prop) (by simp)
  refine ⟨hF.integral_prod_left.congr (.of_forall fun y ↦ by simp [mellin, integral_smul]), ?_⟩
  have hswap := integral_integral_swap (f := fun y t : ℝ ↦
    (Gamma (c + y * I) * z ^ (-((c : ℂ) + y * I))) •
      (t : ℂ) ^ (1 - ((c : ℂ) + y * I) - 1) • φ t) hF
  simp only [integral_smul] at hswap
  simp only [mellin]
  rw [hswap, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  -- the inner integral in `y` is the Cahen–Mellin integral at `z t`
  have hzt : 0 < (z * t).re := by simpa using mul_pos hz ht
  have hinner := (Asymptotics.integral_Gamma_mul_cpow_neg hc hzt).2
  simp only [smul_smul]
  rw [integral_smul_const, smul_smul]
  congr 1
  rw [eq_inv_mul_iff_mul_eq₀ (by simp [Real.pi_ne_zero]), ← hinner]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  beta_reduce
  rw [mul_ofReal_cpow _ ht.le, mul_assoc, sub_sub_cancel_left]

namespace Complex

/-- For `Re w > 0`, `((w / 2)²)^{-s} = 2^{2s} w^{-2s}`, all powers being principal. -/
private theorem sq_half_cpow_neg {w : ℂ} (hw : 0 < w.re) (s : ℂ) :
    ((w / 2) ^ 2) ^ (-s) = 2 ^ (2 * s) * w ^ (-(2 * s)) := by
  have hw₂ : 0 < (w / 2).re := by rw [div_ofNat_re]; positivity
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hw₂))
  have h := cpow_nat_mul' (x := w / 2) (n := 2) (by push_cast; linarith)
    (by push_cast; linarith) (-s)
  have h' := mul_ofReal_cpow (w / 2) zero_le_two (-(2 * s))
  rw [ofReal_ofNat, div_mul_cancel₀ _ two_ne_zero] at h'
  rw [Nat.cast_ofNat, mul_neg] at h
  rw [← h, h', mul_left_comm, ← cpow_add _ _ two_ne_zero, add_neg_cancel, cpow_zero, mul_one]

/-- **A Laplace transform as an integral of four Gamma functions.** Let `Re w > 0`, `c > 0` and
`2c < Re a < 2c + 2`. Then, with `s = c + iy`,
`∫₀^∞ e^{-wt} t^{a - 1} / (1 + t²) dt =
(4π√π)⁻¹ ∫ ((w / 2)²)^{-s} Γ(s) Γ(s + 1/2) Γ(s + 1 - a/2) Γ(a/2 - s) dy`,
and the integral on the right converges absolutely. -/
theorem integral_cexp_neg_mul_mul_cpow_div_one_add_sq_eq_mellinBarnes {a w : ℂ} {c : ℝ}
    (hc : 0 < c) (hca : 2 * c < a.re) (hac : a.re < 2 * c + 2) (hw : 0 < w.re) :
    Integrable (fun y : ℝ ↦ ((w / 2) ^ 2) ^ (-((c : ℂ) + y * I)) *
        (Gamma (c + y * I) * Gamma (c + y * I + 1 / 2) * Gamma (c + y * I + (1 - a / 2)) *
          Gamma (a / 2 - (c + y * I)))) ∧
      ∫ t in Ioi (0 : ℝ), cexp (-(w * t)) * ((t : ℂ) ^ (a - 1) / (1 + (t : ℂ) ^ 2)) =
        (4 * π * √π : ℂ)⁻¹ * ∫ y : ℝ, ((w / 2) ^ 2) ^ (-((c : ℂ) + y * I)) *
          (Gamma (c + y * I) * Gamma (c + y * I + 1 / 2) * Gamma (c + y * I + (1 - a / 2)) *
            Gamma (a / 2 - (c + y * I))) := by
  let φ : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (a - 1) • (1 + (t : ℂ) ^ 2)⁻¹
  -- the Mellin transform of `φ` at `1 - 2 s`
  have hφ (s : ℂ) (hs : s.re = c) :
      HasMellin φ (1 - 2 * s) (Gamma (a / 2 - s) * Gamma (s + (1 - a / 2)) / 2) := by
    have h := hasMellin_inv_one_add_sq (s := a - 2 * s) (by simpa [hs] using hca)
      (by simp only [sub_re, mul_re, re_ofNat, im_ofNat, hs]; linarith)
    have he : 1 - 2 * s + (a - 1) = a - 2 * s := by ring
    refine ⟨MellinConvergent.cpow_smul.2 (he ▸ h.1), ?_⟩
    rw [mellin_cpow_smul, he, h.2]
    ring_nf
  have hconv : MellinConvergent φ (1 - (2 * c : ℝ)) := by simpa using (hφ c (ofReal_re c)).1
  obtain ⟨hint, heq⟩ := hconv.integral_cexp_neg_mul_smul_eq_mellinBarnes (by positivity) hw
  set F : ℝ → ℂ := fun y ↦ (Gamma ((2 * c : ℝ) + y * I) * w ^ (-(((2 * c : ℝ) : ℂ) + y * I))) •
    mellin φ (1 - ((2 * c : ℝ) + y * I))
  have hπ : (√π : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 Real.pi_pos)
  -- the integrand at height `2 y`, by the duplication formula
  have hF (y : ℝ) : ((w / 2) ^ 2) ^ (-((c : ℂ) + y * I)) *
      (Gamma (c + y * I) * Gamma (c + y * I + 1 / 2) * Gamma (c + y * I + (1 - a / 2)) *
        Gamma (a / 2 - (c + y * I))) = (4 * √π : ℂ) * F (2 * y) := by
    have hs : ((2 * c : ℝ) : ℂ) + (2 * y : ℝ) * I = 2 * (c + y * I) := by
      push_cast
      ring
    simp only [F]
    rw [hs, (hφ _ (by simp)).2, sq_half_cpow_neg hw, Gamma_mul_Gamma_add_half,
      cpow_sub _ _ two_ne_zero, cpow_one, smul_eq_mul]
    have h2 : (2 : ℂ) ^ (2 * (c + y * I)) ≠ 0 := by simp [cpow_eq_zero_iff]
    field_simp
    ring
  simp only [hF]
  refine ⟨(hint.comp_mul_left' (two_ne_zero' ℝ)).const_mul _, ?_⟩
  simp only [φ, smul_eq_mul, ← div_eq_mul_inv] at heq
  rw [heq, integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (by positivity),
    real_smul]
  push_cast
  field_simp

end Complex
