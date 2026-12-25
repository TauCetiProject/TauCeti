/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral

/-!
# Mellin integrals of weighted Gaussians

The Mellin transform of a monomial times `exp(-π t²)` is half the archimedean gamma factor at
the shifted argument. This gives the normalization of Mellin integrals of Gaussian theta sums.
More generally, for `0 < Re b` and `0 < Re s` the half-line integral
`∫₀^∞ u^{s−1} e^{−b u²} du` is `b^{−s/2} Γ(s/2) / 2`. For `0 < Re s < 1`, the Mellin transform of
the half-line Gaussian–Laplace integral along a line in the Laplace parameter is again a
Gaussian–Laplace integral, with the weight `v^{−s}`.

## Main results

* `TauCeti.hasMellin_pow_mul_exp_neg_pi_mul_sq`: `𝓜[t^j e^{−π t²}](s) = Γℝ(s + j) / 2`.
* `TauCeti.integral_cpow_mul_cexp_neg_mul_sq_Ioi`:
  `∫₀^∞ u^{s−1} e^{−b u²} du = b^{−s/2} Γ(s/2) / 2` for `0 < Re b` and `0 < Re s`.
* `TauCeti.integral_cpow_mul_integral_cexp_neg_mul_sq_sub_mul_Ioi`:
  `∫₀^∞ r^{s−1} ∫₀^∞ e^{−b v² − (z + w r) v} dv dr = Γ(s) w^{−s} ∫₀^∞ v^{−s} e^{−b v² − z v} dv`
  for `0 < Re b`, `0 < Re w` and `0 < Re s < 1`.
-/

public section

open Complex MeasureTheory Set

namespace TauCeti

/-- The Mellin transform of a Gaussian times `t^j` is `Γℝ(s+j)/2` when `Re(s+j) > 0`. -/
theorem hasMellin_pow_mul_exp_neg_pi_mul_sq (j : ℕ) {s : ℂ} (hs : 0 < s.re + j) :
    HasMellin (fun t : ℝ ↦ ((t ^ j * Real.exp (-Real.pi * t ^ 2) : ℝ) : ℂ)) s
      (Gammaℝ (s + j) / 2) := by
  have hz : 0 < (s + (j : ℂ)).re := by simpa using hs
  let f (t : ℝ) : ℂ := Real.exp (-(Real.pi * t))
  have he (t : ℝ) : ((t ^ j * Real.exp (-Real.pi * t ^ 2) : ℝ) : ℂ) =
      (t : ℂ) ^ (j : ℂ) • f (t ^ (2 : ℝ)) := by
    simp [f, cpow_natCast, smul_eq_mul, neg_mul]
  have hi : MellinConvergent f ((s + j) / 2) :=
    mellinConvergent_exp_neg_mul Real.pi_pos (by rw [div_ofNat_re]; exact half_pos hz)
  have hf : mellin f ((s + j) / 2) = Gammaℝ (s + j) := by
    rw [← integral_multHaar_cpow_smul]
    simpa [f, smul_eq_mul] using integral_multHaar_cpow_div_two_mul_exp_neg_pi_mul_sq 1 hz
  simp_rw [he]
  refine ⟨MellinConvergent.cpow_smul.mpr ((MellinConvergent.comp_rpow (by norm_num)).mpr hi), ?_⟩
  rw [mellin_cpow_smul, mellin_comp_rpow f _ 2, ofReal_ofNat, hf]
  norm_num [Complex.real_smul, smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The half-line Gaussian Mellin integral: for `0 < Re b` and `0 < Re s`,
`∫₀^∞ u^{s−1} e^{−b u²} du = b^{−s/2} Γ(s/2) / 2`. -/
theorem integral_cpow_mul_cexp_neg_mul_sq_Ioi {b : ℂ} (hb : 0 < b.re) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2) =
      b ^ (-(s / 2)) * Gamma (s / 2) / 2 := by
  have hs2 : 0 < (s / 2).re := by rw [div_ofNat_re]; exact half_pos hs
  -- Substitute `t = u²` and evaluate the Gamma integral with complex rate `b`.
  have hg : mellin (fun t : ℝ => cexp (-(b * t))) (s / 2) = Gamma (s / 2) * b ^ (-(s / 2)) := by
    simp only [mellin, smul_eq_mul]
    exact integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs2 hb
  have h := mellin_comp_rpow (fun t : ℝ => cexp (-(b * t))) s 2
  rw [ofReal_ofNat, hg, abs_two, real_smul] at h
  calc _ = mellin (fun t : ℝ => cexp (-(b * ((t ^ (2 : ℝ) : ℝ) : ℂ)))) s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        simp only [Real.rpow_two, smul_eq_mul]
        push_cast
        ring_nf
    _ = _ := by
        rw [h]
        push_cast
        ring

/-- **The Mellin transform of the half-line Gaussian–Laplace integral** in the Laplace parameter:
for `0 < Re b`, `0 < Re w` and `0 < Re s < 1`,
`∫₀^∞ r^{s−1} ∫₀^∞ e^{−b v² − (z + w r) v} dv dr = Γ(s) w^{−s} ∫₀^∞ v^{−s} e^{−b v² − z v} dv`. -/
theorem integral_cpow_mul_integral_cexp_neg_mul_sq_sub_mul_Ioi {b s w : ℂ} (hb : 0 < b.re)
    (hs₀ : 0 < s.re) (hs₁ : s.re < 1) (hw : 0 < w.re) (z : ℂ) :
    ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ (s - 1) *
        ∫ v in Ioi (0 : ℝ), cexp (-b * (v : ℂ) ^ 2 - (z + w * r) * v) =
      Gamma s * w ^ (-s) *
        ∫ v in Ioi (0 : ℝ), (v : ℂ) ^ (-s) * cexp (-b * (v : ℂ) ^ 2 - z * v) := by
  set f : ℝ → ℝ → ℂ := fun r v =>
    (r : ℂ) ^ (s - 1) * cexp (-b * (v : ℂ) ^ 2 - (z + w * r) * v) with hf
  -- For fixed `v`, the integrand in `r` is that of the Gamma integral with rate `w v`.
  have hfe (r v : ℝ) : f r v = cexp (-b * (v : ℂ) ^ 2 - z * v) *
      ((r : ℂ) ^ (s - 1) * cexp (-(w * v * r))) := by
    rw [mul_left_comm, ← Complex.exp_add]
    simp only [hf]
    ring_nf
  have hre {v : ℝ} (hv : 0 < v) : 0 < (w * v).re := by
    rw [re_mul_ofReal]
    exact mul_pos hw hv
  have hnorm {r v : ℝ} (hr : 0 < r) : ‖f r v‖ = Real.exp (-b.re * v ^ 2 - z.re * v) *
      (r ^ (s.re - 1) * Real.exp (-(w.re * v * r))) := by
    have h₁ := norm_cpow_mul_cexp_neg_mul_sq_sub_mul 0 (s - 1) (w * v) hr
    have h₂ : (-b * (v : ℂ) ^ 2 - z * v).re = -b.re * v ^ 2 - z.re * v := by simp [sq]
    simp only [neg_zero, zero_mul, zero_sub, zero_re, sub_re, one_re, re_mul_ofReal] at h₁
    rw [hfe, norm_mul, h₁, norm_exp, h₂]
  have hint : Integrable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' (Measurable.aestronglyMeasurable
      (by simp only [hf, Function.uncurry_def]; fun_prop))).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      simp only [Function.uncurry_apply_pair, hfe]
      exact (integrableOn_cpow_mul_exp_neg_mul_Ioi hs₀ (hre hv)).const_mul _
    · refine ((integrableOn_rpow_mul_exp_neg_mul_sq_sub_mul_Ioi (s := -s.re) hb (by linarith)
        z.re).const_mul (w.re ^ (-s.re) * Real.Gamma s.re)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
      have hwv := mul_pos hw hv
      simp only [Function.uncurry_apply_pair]
      rw [setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => hnorm hr,
        integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi hs₀ hwv, one_div,
        Real.inv_rpow hwv.le, ← Real.rpow_neg hwv.le, Real.mul_rpow hw.le hv.le]
      ring
  calc _ = ∫ r in Ioi (0 : ℝ), ∫ v in Ioi (0 : ℝ), f r v := by
        simp only [hf, integral_const_mul]
    _ = ∫ v in Ioi (0 : ℝ), ∫ r in Ioi (0 : ℝ), f r v := integral_integral_swap hint
    _ = _ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
        simp only [hfe]
        rw [integral_const_mul, integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs₀ (hre hv),
          mul_comm w, ofReal_mul_cpow hv.le]
        ring

end TauCeti
