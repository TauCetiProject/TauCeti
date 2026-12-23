/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Analysis.MellinTransform
public import TauCeti.Analysis.SpecialFunctions.Airy.Scorer.Basic

import TauCeti.Analysis.Complex.Sector.Bounds
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.MellinTransform
import TauCeti.Analysis.MellinTransform.Convolution
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical

/-!
# The Mellin–Barnes integral of the Scorer function `Hi`

On the negative real axis `π Hi(−x) = ∫₀^∞ e^{−t³/3} e^{−x t} dt` is a multiplicative convolution,
so its Mellin transform in `x` is the product of two Gamma functions and a power of `3`:

`∫₀^∞ x^{s−1} Hi(−x) dx = 3^{−(s+2)/3} Γ(s) Γ((1−s)/3) / π`, for `0 < Re s < 1`.

Mellin inversion gives the Mellin–Barnes integral of `Hi` on the negative real axis, and analytic
continuation extends it to the sector `|ph(−z)| < 2π/3` (DLMF 9.12.24): for `−1 < σ < 0`,

`Hi(z) = (3^{−2/3} / (2π² i)) ∫_{σ−i∞}^{σ+i∞} Γ(1/3 + s/3) Γ(−s) (3^{1/3} (−z))^s ds`.

The sector is the one in which the exponential decay of the two Gamma factors, at the rates `π/6`
and `π/2`, outweighs the growth of `(−z)^s` along the line.

## Main results

* `TauCeti.hasMellin_scorerHi_neg`: the Mellin transform of `x ↦ Hi(−x)` on `(0, ∞)`.
* `TauCeti.integrable_scorerHi_mellin_barnes`: the Mellin–Barnes integrand is integrable on every
  vertical line that avoids the poles of the two Gamma factors.
* `TauCeti.scorerHi_mellin_barnes`: the Mellin–Barnes integral of `Hi` (DLMF 9.12.24).

## Provenance

The statement follows `scorerHi_mellin_barnes` in B. Braams, `lean-DLMF`
(`DLMF/Airy/Scorer/MellinBarnes.lean`), <https://github.com/bjbraams/lean-DLMF>. The proof there
rotates the ray of integration in `Hi` and applies Parseval's formula for complex arguments; here
the formula is proved on the half-line and continued analytically.

## References

* NIST Digital Library of Mathematical Functions, §9.12, <https://dlmf.nist.gov/9.12>.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- **The Mellin transform of `Hi` on the negative real axis.** For `0 < Re s < 1`,
`∫₀^∞ x^{s−1} Hi(−x) dx = 3^{−(s+2)/3} Γ(s) Γ((1−s)/3) / π`, with absolute convergence. -/
theorem hasMellin_scorerHi_neg {s : ℂ} (hs₀ : 0 < s.re) (hs₁ : s.re < 1) :
    HasMellin (fun x : ℝ ↦ scorerHi (-x)) s
      ((3 : ℂ) ^ (-(s + 2) / 3) * Gamma s * Gamma ((1 - s) / 3) / π) := by
  have h3 : (3 : ℂ) ≠ 0 := three_ne_zero
  have hf : HasMellin (fun t : ℝ ↦ (Real.exp (-(t ^ 3 * 3⁻¹)) : ℂ)) (1 - s)
      (((3⁻¹ : ℝ) : ℂ) ^ (-((1 - s) / 3)) * Gamma ((1 - s) / 3) / 3) := by
    have h₀ := hasMellin_exp_neg (z := (1 - s) / ((3 : ℝ) : ℂ)) (by simpa using hs₁)
    have h := (h₀.comp_mul_right (a := 3⁻¹) (by norm_num)).comp_rpow three_ne_zero
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using h
  have hg := hasMellin_exp_neg hs₀
  have h := hasMellin_const_smul (hasMellin_integral_mul_comp_mul hf.1 hg.1).1 (π : ℂ)⁻¹
  rw [(hasMellin_integral_mul_comp_mul hf.1 hg.1).2, hf.2, hg.2] at h
  have hpow : ((3⁻¹ : ℝ) : ℂ) ^ (-((1 - s) / 3)) / 3 = (3 : ℂ) ^ (-(s + 2) / 3) := by
    rw [ofReal_inv, ofReal_ofNat, inv_cpow _ _ (by simp [Real.pi_ne_zero.symm]), ← cpow_neg,
      neg_neg, show -(s + 2) / 3 = (1 - s) / 3 - 1 by ring, cpow_sub _ _ h3, cpow_one]
  convert h using 1
  · funext x
    rw [Complex.scorerHi_def, smul_eq_mul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    beta_reduce
    rw [← ofReal_mul, ← Real.exp_add, ofReal_exp]
    congr 1
    push_cast
    ring
  · rw [← hpow, smul_eq_mul]
    push_cast
    ring

/-! ### The Mellin–Barnes integrand -/

/-- The part of the Mellin–Barnes integrand of `Hi` that does not depend on `z`. -/
private def scorerHiKernel (σ y : ℝ) : ℂ :=
  Gamma (1 / 3 + (σ + y * I) / 3) * Gamma (-(σ + y * I)) *
    cexp ((σ + y * I) * (Complex.log 3 / 3))

/-- The Mellin–Barnes integrand of `Hi` is a power of `-z` times the kernel. -/
private theorem cpow_smul_scorerHiKernel {w : ℂ} (hw : w ≠ 0) (σ y : ℝ) :
    w ^ ((σ : ℂ) + y * I) • scorerHiKernel σ y =
      Gamma (1 / 3 + (σ + y * I) / 3) * Gamma (-(σ + y * I)) *
        cexp ((σ + y * I) * (Complex.log 3 / 3 + Complex.log w)) := by
  rw [scorerHiKernel, smul_eq_mul, cpow_def_of_ne_zero hw, mul_left_comm, ← Complex.exp_add]
  ring_nf

/-- The kernel is continuous along a vertical line that avoids the poles of the Gamma factors. -/
private theorem continuous_scorerHiKernel {σ : ℝ} (hσ : ∀ n : ℕ, σ ≠ n)
    (hσ' : ∀ n : ℕ, σ ≠ -(3 * n + 1)) : Continuous (scorerHiKernel σ) := by
  have h₁ : Continuous fun y : ℝ ↦ Gamma (((1 + σ) / 3 : ℝ) + y * I) :=
    continuous_Gamma_add_mul_I fun n h ↦ hσ' n (by rw [ofReal_re] at h; linarith)
  have h₂ : Continuous fun y : ℝ ↦ Gamma (-(σ : ℂ) - y * I) :=
    continuous_Gamma_sub_mul_I fun n h ↦ hσ n (by rw [neg_re, ofReal_re] at h; linarith)
  unfold scorerHiKernel
  refine ((h₁.comp (continuous_id.div_const 3)).congr fun y ↦ ?_).mul
    (h₂.congr fun y ↦ by rw [neg_add']) |>.mul (by fun_prop)
  simp only [Function.comp_apply, id_eq]
  push_cast
  ring_nf

/-- The kernel decays along a vertical line at the exponential rate `2π/3`, up to a power. -/
private theorem exists_norm_scorerHiKernel_le {σ : ℝ} (hσ : ∀ n : ℕ, σ ≠ n)
    (hσ' : ∀ n : ℕ, σ ≠ -(3 * n + 1)) :
    ∃ C R : ℝ, ∀ᵐ y : ℝ, ‖scorerHiKernel σ y‖ ≤
      C * (1 + |y|) ^ R * Real.exp (-(2 * π / 3) * |y|) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_Gamma_vertical_line_le (σ := (1 + σ) / 3)
    fun n h ↦ hσ' n (by linarith)
  obtain ⟨C₂, _, h₂⟩ := exists_norm_Gamma_sub_I_le (w := -(σ : ℂ))
    fun n h ↦ hσ n (by rw [neg_re, ofReal_re] at h; linarith)
  set a := (1 + σ) / 3 - 1 / 2
  set b := -σ - 1 / 2
  set E := Real.exp (σ * (Real.log 3 / 3))
  refine ⟨C₁ * C₂ * E, |a| + b, Eventually.of_forall fun y ↦ ?_⟩
  have hE : ‖cexp ((σ + y * I) * (Complex.log 3 / 3))‖ = E := by
    rw [Complex.norm_exp, ← ofReal_ofNat 3, ← ofReal_log (by norm_num), ← ofReal_div,
      re_mul_ofReal]
    simp [E]
  have e₁ : ‖Gamma (1 / 3 + (σ + y * I) / 3)‖ ≤
      C₁ * (1 + |y|) ^ |a| * Real.exp (-(π / 6) * |y|) := by
    have hy : |y / 3| = |y| / 3 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h := h₁ (y / 3)
    rw [show (((1 + σ) / 3 : ℝ) : ℂ) + ((y / 3 : ℝ) : ℂ) * I = 1 / 3 + (σ + y * I) / 3 by
      push_cast; ring, hy, show -(π / 2) * (|y| / 3) = -(π / 6) * |y| by ring] at h
    refine h.trans ?_
    have hbase : (1 + |y| / 3) ^ a ≤ (1 + |y|) ^ |a| :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (le_abs_self a)).trans
        (Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg y]) (abs_nonneg a))
    gcongr
  have e₂ : ‖Gamma (-(σ + y * I))‖ ≤ C₂ * (1 + |y|) ^ b * Real.exp (-(π / 2) * |y|) := by
    have h := h₂ y
    rwa [← neg_add', neg_re, ofReal_re] at h
  rw [scorerHiKernel, norm_mul, norm_mul, hE]
  calc _ ≤ C₁ * C₂ * (1 + |y|) ^ (|a| + b) * Real.exp ((-(π / 6) + -(π / 2)) * |y|) * E :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_one_add_abs_rpow_mul_exp (norm_nonneg _) (norm_nonneg _) e₁ e₂)
          (Real.exp_pos _).le
    _ = _ := by
      rw [show -(π / 6) + -(π / 2) = -(2 * π / 3) by ring]
      ring

/-- **The Mellin–Barnes integrand of `Hi` is integrable** on every vertical line `Re s = σ` that
avoids the poles `0, 1, 2, …` of `Γ(−s)` and `−1, −4, −7, …` of `Γ(1/3 + s/3)`, for `z` in the
sector `|ph(−z)| < 2π/3`. -/
theorem integrable_scorerHi_mellin_barnes {z : ℂ} (hz : |arg (-z)| < 2 * π / 3) {σ : ℝ}
    (hσ : ∀ n : ℕ, σ ≠ n) (hσ' : ∀ n : ℕ, σ ≠ -(3 * n + 1)) :
    Integrable (fun y : ℝ ↦ Gamma (1 / 3 + (σ + y * I) / 3) * Gamma (-(σ + y * I)) *
      cexp ((σ + y * I) * (Complex.log 3 / 3 + Complex.log (-z)))) := by
  have h {w : ℂ} (hw0 : w ≠ 0) (hw : |arg w| < 2 * π / 3) :
      Integrable (fun y : ℝ ↦ Gamma (1 / 3 + (σ + y * I) / 3) * Gamma (-(σ + y * I)) *
        cexp ((σ + y * I) * (Complex.log 3 / 3 + Complex.log w))) := by
    simpa only [cpow_smul_scorerHiKernel hw0] using
      integrable_cpow_smul_of_norm_le_exp_neg_mul_abs
        (continuous_scorerHiKernel hσ hσ').aestronglyMeasurable
        (exists_norm_scorerHiKernel_le hσ hσ') σ hw
  rcases eq_or_ne (-z) 0 with hz0 | hz0
  · -- Here `log 0 = 0 = log 1`.
    simpa [hz0] using h one_ne_zero (by simp [Real.pi_pos])
  · exact h hz0 hz

/-! ### The Mellin–Barnes integral -/

/-- The lines `−1 < Re s < 0` avoid the poles of both Gamma factors. -/
private theorem forall_ne_of_mem_Ioo {σ : ℝ} (hσ₀ : -1 < σ) (hσ₁ : σ < 0) :
    (∀ n : ℕ, σ ≠ n) ∧ ∀ n : ℕ, σ ≠ -(3 * n + 1) :=
  ⟨fun n ↦ (hσ₁.trans_le n.cast_nonneg).ne, fun n ↦ by
    have := n.cast_nonneg (α := ℝ)
    exact (lt_of_le_of_lt (by linarith) hσ₀).ne'⟩

/-- The Mellin transform of `x ↦ Hi(−x)` on the line `Re s = −σ` is a multiple of the kernel at
the reflected point. -/
private theorem mellin_scorerHi_neg_eq_kernel {σ : ℝ} (hσ₀ : -1 < σ) (hσ₁ : σ < 0) (y : ℝ) :
    mellin (fun x : ℝ ↦ scorerHi (-x)) ((-σ : ℝ) + y * I) =
      ((3 : ℂ) ^ (-2 / 3 : ℂ) / π) * scorerHiKernel σ (-y) := by
  rw [(hasMellin_scorerHi_neg (s := (-σ : ℝ) + y * I) (by simpa using hσ₁)
    (by simp; linarith)).2, scorerHiKernel]
  have h3 : (3 : ℂ) ≠ 0 := three_ne_zero
  have hexp : cexp ((σ + (-y : ℝ) * I) * (Complex.log 3 / 3)) =
      (3 : ℂ) ^ ((σ + (-y : ℝ) * I) / 3) := by
    rw [cpow_def_of_ne_zero h3]
    ring_nf
  rw [hexp, show (3 : ℂ) ^ (-(((-σ : ℝ) : ℂ) + y * I + 2) / 3) =
    (3 : ℂ) ^ (-2 / 3 : ℂ) * (3 : ℂ) ^ ((σ + (-y : ℝ) * I) / 3) by
      rw [← cpow_add _ _ h3]; push_cast; ring_nf]
  push_cast
  ring_nf

/-- The Mellin–Barnes integral of `Hi` on the negative real axis, by Mellin inversion. -/
private theorem integral_cpow_smul_scorerHiKernel {σ : ℝ} (hσ₀ : -1 < σ) (hσ₁ : σ < 0)
    {x : ℝ} (hx : 0 < x) :
    ∫ y : ℝ, (x : ℂ) ^ ((σ : ℂ) + y * I) • scorerHiKernel σ y =
      2 * π ^ 2 * (3 : ℂ) ^ (2 / 3 : ℂ) * scorerHi (-x) := by
  obtain ⟨hσ, hσ'⟩ := forall_ne_of_mem_Ioo hσ₀ hσ₁
  have hK : Integrable (scorerHiKernel σ) := by
    have h := integrable_scorerHi_mellin_barnes (z := -1) (by simp [Real.pi_pos]) hσ hσ'
    simp only [neg_neg, Complex.log_one, add_zero] at h
    exact h
  have hvert : VerticalIntegrable (mellin fun x : ℝ ↦ scorerHi (-x)) (-σ) := by
    unfold VerticalIntegrable
    simp_rw [mellin_scorerHi_neg_eq_kernel hσ₀ hσ₁]
    exact hK.comp_neg.const_mul _
  have hinv := mellinInv_mellin_eq (-σ) (fun x : ℝ ↦ scorerHi (-x)) hx
    (hasMellin_scorerHi_neg (by simpa using hσ₁) (by simp; linarith)).1 hvert
    (differentiable_scorerHi.continuous.comp continuous_ofReal.neg).continuousAt
  have h3 : (3 : ℂ) ^ (2 / 3 : ℂ) * (3 : ℂ) ^ (-2 / 3 : ℂ) = 1 := by
    rw [← cpow_add _ _ three_ne_zero]
    norm_num
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hJ : ∫ y : ℝ, (x : ℂ) ^ (-(((-σ : ℝ) : ℂ) + y * I)) •
      mellin (fun x : ℝ ↦ scorerHi (-x)) ((-σ : ℝ) + y * I) =
        ((3 : ℂ) ^ (-2 / 3 : ℂ) / π) *
          ∫ y : ℝ, (x : ℂ) ^ ((σ : ℂ) + y * I) • scorerHiKernel σ y := by
    simp_rw [mellin_scorerHi_neg_eq_kernel hσ₀ hσ₁]
    refine (integral_neg_add_mul_I (fun s y ↦ (x : ℂ) ^ s •
      ((3 : ℂ) ^ (-2 / 3 : ℂ) / π * scorerHiKernel σ (-y))) (-σ)).trans ?_
    simp only [neg_neg, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [← hinv, mellinInv, hJ, real_smul]
  generalize ∫ y : ℝ, (x : ℂ) ^ ((σ : ℂ) + y * I) • scorerHiKernel σ y = J
  generalize (3 : ℂ) ^ (2 / 3 : ℂ) = a, (3 : ℂ) ^ (-2 / 3 : ℂ) = b at h3 ⊢
  push_cast
  field_simp
  linear_combination -J * h3

/-- **The Mellin–Barnes integral of `Hi`** (DLMF 9.12.24). For `z ≠ 0` with `|ph(−z)| < 2π/3` and
`−1 < σ < 0`, the integral of `Γ(1/3 + s/3) Γ(−s) (3^{1/3} (−z))^s` along `Re s = σ`, taken in the
height `y` of `s = σ + i y`, converges absolutely and equals `2π² 3^{2/3} Hi(z)`. -/
theorem scorerHi_mellin_barnes {z : ℂ} (hz0 : z ≠ 0) (hz : |arg (-z)| < 2 * π / 3) {σ : ℝ}
    (hσ₀ : -1 < σ) (hσ₁ : σ < 0) :
    Integrable (fun y : ℝ => Gamma (1 / 3 + (σ + y * I) / 3) * Gamma (-(σ + y * I)) *
        cexp ((σ + y * I) * (Complex.log 3 / 3 + Complex.log (-z)))) ∧
      ∫ y : ℝ, Gamma (1 / 3 + (σ + y * I) / 3) * Gamma (-(σ + y * I)) *
          cexp ((σ + y * I) * (Complex.log 3 / 3 + Complex.log (-z))) =
        2 * π ^ 2 * (3 : ℂ) ^ (2 / 3 : ℂ) * scorerHi z := by
  obtain ⟨hσ, hσ'⟩ := forall_ne_of_mem_Ioo hσ₀ hσ₁
  refine ⟨integrable_scorerHi_mellin_barnes hz hσ hσ', ?_⟩
  set U : Set ℂ := {w | |w.arg| < 2 * π / 3 ∧ 0 < ‖w‖}
  have hslit : ∀ w ∈ U, w ∈ slitPlane := fun w hw ↦
    mem_slitPlane_of_abs_arg_lt (hw.1.trans (by linarith [Real.pi_pos])) (norm_pos_iff.1 hw.2)
  have hL : AnalyticOnNhd ℂ (fun w ↦ ∫ y : ℝ, w ^ ((σ : ℂ) + y * I) • scorerHiKernel σ y) U :=
    (analyticOnNhd_integral_cpow_smul (continuous_scorerHiKernel hσ hσ').aestronglyMeasurable
      (exists_norm_scorerHiKernel_le hσ hσ') σ).mono fun w hw ↦ ⟨hslit w hw, hw.1⟩
  have hR : AnalyticOnNhd ℂ
      (fun w ↦ 2 * π ^ 2 * (3 : ℂ) ^ (2 / 3 : ℂ) * scorerHi (-w)) U := fun w _ ↦
    (by fun_prop : Differentiable ℂ
      fun w ↦ 2 * π ^ 2 * (3 : ℂ) ^ (2 / 3 : ℂ) * scorerHi (-w)).analyticAt w
  have hreal : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 1) (𝓝[≠] 1) := by
    simpa using Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (x := 1)
      fun _ _ ↦ by simp_all
  have h := hL.eqOn_of_preconnected_of_frequently_eq hR
    isPreconnected_setOf_abs_arg_lt_and_lt_norm (z₀ := 1) ⟨by simp [Real.pi_pos], by simp⟩
    (hreal.frequently (eventually_nhdsWithin_of_eventually_nhds
      ((lt_mem_nhds one_pos).mono fun x (hx : 0 < x) ↦
        integral_cpow_smul_scorerHiKernel hσ₀ hσ₁ hx)).frequently)
    (show -z ∈ U from ⟨hz, norm_pos_iff.2 (neg_ne_zero.2 hz0)⟩)
  simpa only [cpow_smul_scorerHiKernel (neg_ne_zero.2 hz0), neg_neg] using h

end TauCeti
