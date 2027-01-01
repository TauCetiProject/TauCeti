/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
public import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Convolution.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.IntegralComplexRate
import TauCeti.Analysis.SpecialFunctions.Gaussian.LaplaceIntegral
import TauCeti.Analysis.SpecialFunctions.Gaussian.Moments
import TauCeti.MeasureTheory.Integral.Bochner.Basic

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
* `TauCeti.hasMellin_cexp_neg_mul_log_sq`: `𝓜[e^{−a (log y)²}](s) = (π/a)^{1/2} e^{s²/(4a)}` for
  `0 < Re a` and every `s ∈ ℂ`.
* `TauCeti.verticalIntegrable_cexp_sq`: `s ↦ e^{s²}` is integrable on every vertical line.
-/

public section

open Complex MeasureTheory Set
open scoped Real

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

/-- The half-line Gaussian Mellin integral converges absolutely exactly when both the
Mellin parameter and the Gaussian rate have positive real parts. -/
theorem integrableOn_cpow_mul_cexp_neg_mul_sq_Ioi_iff {b s : ℂ} :
    IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (s - 1) * cexp (-b * (u : ℂ) ^ 2)) (Ioi 0) ↔
      0 < s.re ∧ 0 < b.re := by
  constructor
  · intro h
    have hnorm : IntegrableOn (fun u : ℝ ↦ u ^ (s - 1).re * Real.exp (-b.re * u ^ 2))
        (Ioi 0) := by
      refine IntegrableOn.congr_fun h.norm (fun u hu ↦ ?_) measurableSet_Ioi
      simpa using norm_cpow_mul_cexp_neg_mul_sq_sub_mul b (s - 1) 0 (mem_Ioi.mp hu)
    have hreal := MeasureTheory.integrable_comp_abs hnorm
    simp only [sq_abs, integrable_abs_rpow_mul_exp_neg_mul_sq_iff, sub_re, one_re] at hreal
    exact ⟨by linarith [hreal.1], hreal.2⟩
  · rintro ⟨hs, hb⟩
    simpa using integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb hs 0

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
  -- The inner integral is `∫₀^∞ f(v) h(r v) dv` with `f v = e^{-b v² - z v}` and `h u = e^{-w u}`.
  have hf : MellinConvergent (fun v : ℝ => cexp (-b * (v : ℂ) ^ 2 - z * v)) (1 - s) :=
    integrableOn_cpow_mul_cexp_neg_mul_sq_sub_mul_Ioi hb (by simpa using hs₁) z
  have hh : MellinConvergent (fun u : ℝ => cexp (-(w * u))) s :=
    integrableOn_cpow_mul_exp_neg_mul_Ioi hs₀ hw
  have h := (hasMellin_integral_mul_comp_mul hf hh).2
  simp only [mellin, smul_eq_mul, integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos hs₀ hw,
    ← Complex.exp_add, sub_sub_cancel_left] at h
  rw [mul_comm, ← h]
  congr! 6 with r v
  push_cast
  ring

/-- **The Mellin transform of a log-normal profile.** For `0 < Re a` and every `s ∈ ℂ`, the function
`y ↦ e^{−a (log y)²}` is Mellin convergent at `s`, with Mellin transform
`(π/a)^{1/2} e^{s²/(4a)}`. -/
theorem hasMellin_cexp_neg_mul_log_sq {a : ℂ} (ha : 0 < a.re) (s : ℂ) :
    HasMellin (fun y : ℝ ↦ cexp (-a * Real.log y ^ 2)) s
      ((π / a) ^ (1 / 2 : ℂ) * cexp (s ^ 2 / (4 * a))) := by
  -- After `y = e^u` the Mellin integrand is the Gaussian `e^{−a u² + s u}` on `ℝ`.
  have he (u : ℝ) : Real.exp u • (((Real.exp u : ℝ) : ℂ) ^ (s - 1) •
      cexp (-a * (Real.log (Real.exp u) : ℂ) ^ 2)) = cexp (-a * u ^ 2 + s * u + 0) := by
    rw [cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
      ← ofReal_log (Real.exp_pos u).le, Real.log_exp, real_smul, smul_eq_mul, ofReal_exp,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  refine ⟨?_, ?_⟩
  · rw [MellinConvergent, ← integrable_comp_exp]
    simpa only [he] using integrable_cexp_quadratic ha s 0
  · rw [mellin, ← integral_comp_exp]
    simp only [he]
    rw [integral_cexp_quadratic (by simpa using ha), neg_neg, zero_sub, mul_neg, div_neg, neg_neg]

/-- The Gaussian `s ↦ e^{s²}` is integrable on every vertical line `Re s = σ`: there it is
`e^{σ² − t² + 2iσt}`. -/
theorem verticalIntegrable_cexp_sq (σ : ℝ) : VerticalIntegrable (fun s : ℂ ↦ cexp (s ^ 2)) σ := by
  refine (integrable_cexp_quadratic (b := 1) (by simp) (2 * σ * I) ((σ : ℂ) ^ 2)).congr
    (.of_forall fun t ↦ ?_)
  dsimp only
  congr 1
  linear_combination -(t : ℂ) ^ 2 * I_sq

end TauCeti
