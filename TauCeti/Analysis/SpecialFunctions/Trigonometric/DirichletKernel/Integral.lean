/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.DirichletKernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.RiemannLebesgue
import TauCeti.Analysis.SpecialFunctions.SineIntegral
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# Integrals against the Dirichlet kernel

Let `D_n` be the Dirichlet kernel and `φ` a function on `(0, π]` with values in a complex Banach
space. Over an interval with endpoints in `(0, 2π)` the integral of `D_n φ` tends to `0`, by the
Riemann–Lebesgue lemma. On the whole of `[0, π]` it tends to `π c` as soon as `φ` satisfies
Dini's condition at `0` with one-sided value `c`, that is, `(φ(v) - c) / v` is integrable on
`(0, π)`. Under the same condition the integrals over `[y, π]` are bounded uniformly in
`y ∈ [0, π]` and in `n`, although the `L¹` norm of `D_n` grows like `log n`.

These statements are what the pointwise and dominated convergence of partial Fourier sums require
of the kernel.

## Main results

* `TauCeti.tendsto_integral_dirichletKernel_smul_of_mem_Ioo`: `∫_a^b D_n φ → 0` for
  `a, b ∈ (0, 2π)`.
* `TauCeti.tendsto_integral_dirichletKernel_smul`: `∫_0^π D_n φ → π c` under Dini's condition.
* `TauCeti.exists_norm_integral_dirichletKernel_smul_le`: under Dini's condition,
  `‖∫_y^π D_n φ‖ ≤ C` for all `n` and all `y ∈ [0, π]`.

## References

* Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd edition, Cambridge University Press,
  2004, Chapter II, §2.
-/

public section

open Filter MeasureTheory Real Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem tendsto_natCast_add_half_atTop :
    Tendsto (fun n : ℕ ↦ (n + 1 / 2 : ℝ)) atTop atTop :=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- Over an interval with endpoints in `(0, 2π)`, the integral of an integrable function against the
Dirichlet kernel tends to `0`. -/
theorem tendsto_integral_dirichletKernel_smul_of_mem_Ioo {φ : ℝ → E} {a b : ℝ}
    (ha : a ∈ Ioo 0 (2 * π)) (hb : b ∈ Ioo 0 (2 * π)) (hφ : IntervalIntegrable φ volume a b) :
    Tendsto (fun n : ℕ ↦ ∫ v in a..b, (dirichletKernel n v : ℂ) • φ v) atTop (𝓝 0) := by
  have hsin {v : ℝ} (hv : v ∈ uIcc a b) : sin (v / 2) ≠ 0 := by
    have hv' := (ordConnected_Ioo.uIcc_subset ha hb) hv
    exact (sin_pos_of_pos_of_lt_pi (by linarith [hv'.1]) (by linarith [hv'.2])).ne'
  have hq : IntervalIntegrable (fun v ↦ ((sin (v / 2))⁻¹ : ℂ) • φ v) volume a b :=
    hφ.continuousOn_smul <| (Continuous.continuousOn (by fun_prop)).inv₀ fun v hv ↦ by
      exact_mod_cast hsin hv
  refine (hq.tendsto_integral_sin_mul_smul_atTop.comp tendsto_natCast_add_half_atTop).congr fun n ↦
    intervalIntegral.integral_congr fun v hv ↦ ?_
  rw [dirichletKernel_eq_sin_div_sin (hsin hv), smul_smul, Complex.ofReal_div,
    div_eq_mul_inv ((_ : ℝ) : ℂ)]

/-- The part of `φ(v) / sin(v/2)` left after removing the singular term `2c / v` is integrable on
`(0, π)` under Dini's condition at `0`. -/
private theorem intervalIntegrable_inv_sin_smul_sub {φ : ℝ → E} {c : E}
    (hφ : IntervalIntegrable (fun v : ℝ ↦ (v : ℂ)⁻¹ • (φ v - c)) volume 0 π) :
    IntervalIntegrable (fun v : ℝ ↦ ((sin (v / 2))⁻¹ : ℂ) • φ v - ((2 / v : ℝ) : ℂ) • c)
      volume 0 π := by
  -- the Dini quotient is multiplied by the continuous function `v / sin(v/2) = 2 / sinc(v/2)`
  have hsinc {v : ℝ} (hv : v ∈ uIcc 0 π) : sinc (v / 2) ≠ 0 := by
    rw [uIcc_of_le pi_nonneg] at hv
    exact (sinc_pos (by rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hv.2, pi_pos])).ne'
  have h₁ : IntervalIntegrable
      (fun v : ℝ ↦ ((2 / sinc (v / 2) : ℝ) : ℂ) • (v : ℂ)⁻¹ • (φ v - c)) volume 0 π :=
    hφ.continuousOn_smul <| Complex.continuous_ofReal.comp_continuousOn <|
      continuousOn_const.div (by fun_prop) fun v hv ↦ hsinc hv
  -- the remaining kernel `1 / sin(v/2) - 2 / v` lies between `0` and `π² / 24`
  have h₂ : IntervalIntegrable (fun v : ℝ ↦ ((sin (v / 2))⁻¹ - (v / 2)⁻¹)) volume 0 π := by
    refine (intervalIntegrable_const (c := π ^ 2 / 24)).mono_fun
      (by fun_prop) ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun v hv ↦ ?_))
    rw [uIoc_of_le pi_nonneg] at hv
    have hv₂ : 0 < v / 2 := half_pos hv.1
    have hs : 0 < sin (v / 2) := sin_pos_of_pos_of_lt_pi hv₂ (by linarith [hv.2, pi_pos])
    have hle := inv_sin_le_inv_add hv₂ (by linarith [hv.2])
    have hge := inv_anti₀ hs (sin_le hv₂.le)
    dsimp only
    rw [norm_of_nonneg (by linarith), norm_of_nonneg (by positivity)]
    linarith
  have h₂' : IntervalIntegrable
      (fun v : ℝ ↦ (((sin (v / 2))⁻¹ - (v / 2)⁻¹ : ℝ) : ℂ) • c) volume 0 π :=
    ⟨h₂.1.ofReal.smul_const c, h₂.2.ofReal.smul_const c⟩
  refine (h₁.add h₂').congr fun v hv ↦ ?_
  rw [uIoc_of_le pi_nonneg] at hv
  have hv₀ : v ≠ 0 := hv.1.ne'
  have hs : (sin (v / 2) : ℂ) ≠ 0 := by
    exact_mod_cast (sin_pos_of_pos_of_lt_pi (half_pos hv.1) (by linarith [hv.2, pi_pos])).ne'
  have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast hv₀
  have hk : ((2 / sinc (v / 2) : ℝ) : ℂ) * (v : ℂ)⁻¹ = (sin (v / 2) : ℂ)⁻¹ := by
    rw [sinc_of_ne_zero (by positivity)]
    push_cast at hs ⊢
    field_simp
  simp only [smul_smul, hk, smul_sub]
  push_cast
  rw [sub_smul, inv_div]
  abel

/-- The integral over `[y, π]` against the Dirichlet kernel is a difference of sine integrals plus
an oscillating integral of the integrable remainder. -/
private theorem integral_dirichletKernel_smul_eq [CompleteSpace E] {φ : ℝ → E} {c : E}
    (hφ : IntervalIntegrable (fun v : ℝ ↦ (v : ℂ)⁻¹ • (φ v - c)) volume 0 π) (n : ℕ) {y : ℝ}
    (hy : y ∈ Icc 0 π) :
    ∫ v in y..π, (dirichletKernel n v : ℂ) • φ v =
      ((2 * (sineIntegral ((n + 1 / 2) * π) - sineIntegral ((n + 1 / 2) * y)) : ℝ) : ℂ) • c +
        ∫ v in y..π, (sin ((n + 1 / 2) * v) : ℂ) •
          (((sin (v / 2))⁻¹ : ℂ) • φ v - ((2 / v : ℝ) : ℂ) • c) := by
  have hsub : uIcc y π ⊆ uIcc 0 π :=
    uIcc_subset_uIcc_right (by rwa [uIcc_of_le pi_nonneg])
  have h₁ : IntervalIntegrable (fun v ↦ ((2 * (sin ((n + 1 / 2) * v) / v) : ℝ) : ℂ) • c)
      volume y π :=
    have h := (intervalIntegrable_sin_mul_div (n + 1 / 2) y π).const_mul 2
    ⟨h.1.ofReal.smul_const c, h.2.ofReal.smul_const c⟩
  have h₂ : IntervalIntegrable (fun v ↦ (sin ((n + 1 / 2) * v) : ℂ) •
      (((sin (v / 2))⁻¹ : ℂ) • φ v - ((2 / v : ℝ) : ℂ) • c)) volume y π :=
    ((intervalIntegrable_inv_sin_smul_sub hφ).mono_set hsub).continuousOn_smul (by fun_prop)
  rw [← integral_sin_mul_div_eq_sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_smul_const,
    ← intervalIntegral.integral_add h₁ h₂]
  refine intervalIntegral.integral_congr_ae (.of_forall fun v hv ↦ ?_)
  rw [uIoc_of_le hy.2] at hv
  have hv₀ : 0 < v := hy.1.trans_lt hv.1
  have hs : sin (v / 2) ≠ 0 :=
    (sin_pos_of_pos_of_lt_pi (half_pos hv₀) (by linarith [hv.2, pi_pos])).ne'
  rw [dirichletKernel_eq_sin_div_sin hs, smul_sub, smul_smul, smul_smul]
  have h : ((2 * (sin ((n + 1 / 2) * v) / v) : ℝ) : ℂ) =
      (sin ((n + 1 / 2) * v) : ℂ) * ((2 / v : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.ofReal_div, div_eq_mul_inv]
  abel

/-- **The Dirichlet integral**: if `(φ(v) - c) / v` is integrable on `(0, π)` (Dini's condition at
`0` with one-sided value `c`), then `∫_0^π D_n(v) φ(v) dv → π c`. The value `φ 0` is immaterial. -/
theorem tendsto_integral_dirichletKernel_smul [CompleteSpace E] {φ : ℝ → E} {c : E}
    (hφ : IntervalIntegrable (fun v : ℝ ↦ (v : ℂ)⁻¹ • (φ v - c)) volume 0 π) :
    Tendsto (fun n : ℕ ↦ ∫ v in 0..π, (dirichletKernel n v : ℂ) • φ v) atTop
      (𝓝 ((π : ℂ) • c)) := by
  have hSi := ((tendsto_sineIntegral_mul_atTop π).comp tendsto_natCast_add_half_atTop).const_mul 2
  rw [sign_of_pos pi_pos, mul_one, mul_div_cancel₀ _ two_ne_zero] at hSi
  have h := ((Complex.continuous_ofReal.tendsto _).comp hSi).smul_const c |>.add
    ((intervalIntegrable_inv_sin_smul_sub hφ).tendsto_integral_sin_mul_smul_atTop.comp
      tendsto_natCast_add_half_atTop)
  rw [add_zero] at h
  refine h.congr fun n ↦ ?_
  rw [integral_dirichletKernel_smul_eq hφ n (left_mem_Icc.2 pi_nonneg)]
  simp

/-- **Uniform bound for truncated Dirichlet integrals**: if `(φ(v) - c) / v` is integrable on
`(0, π)`, then `∫_y^π D_n(v) φ(v) dv` is bounded uniformly in `y ∈ [0, π]` and in `n`. -/
theorem exists_norm_integral_dirichletKernel_smul_le {φ : ℝ → E} {c : E}
    (hφ : IntervalIntegrable (fun v : ℝ ↦ (v : ℂ)⁻¹ • (φ v - c)) volume 0 π) :
    ∃ C, ∀ (n : ℕ), ∀ y ∈ Icc 0 π, ‖∫ v in y..π, (dirichletKernel n v : ℂ) • φ v‖ ≤ C := by
  by_cases hE : CompleteSpace E
  swap
  · exact ⟨0, fun n y _ ↦ by simp [intervalIntegral, integral_of_not_completeSpace hE]⟩
  set r : ℝ → E := fun v ↦ ((sin (v / 2))⁻¹ : ℂ) • φ v - ((2 / v : ℝ) : ℂ) • c
  have hr := intervalIntegrable_inv_sin_smul_sub hφ
  refine ⟨4 * sineIntegral π * ‖c‖ + ∫ v in 0..π, ‖r v‖, fun n y hy ↦ ?_⟩
  rw [integral_dirichletKernel_smul_eq hφ n hy]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, norm_eq_abs, abs_mul, abs_two,
      show 4 * sineIntegral π = 2 * (2 * sineIntegral π) by ring]
    have h := abs_integral_sin_mul_div_le (n + 1 / 2) y π
    rw [integral_sin_mul_div_eq_sub] at h
    gcongr
  · have hsub : uIcc y π ⊆ uIcc 0 π :=
      uIcc_subset_uIcc_right (by rwa [uIcc_of_le pi_nonneg])
    calc ‖∫ v in y..π, (sin ((n + 1 / 2) * v) : ℂ) • r v‖
        ≤ ∫ v in y..π, ‖r v‖ := by
          refine intervalIntegral.norm_integral_le_of_norm_le hy.2 (.of_forall fun v _ ↦ ?_)
            (hr.mono_set hsub).norm
          rw [norm_smul, Complex.norm_real, norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)
      _ ≤ ∫ v in 0..π, ‖r v‖ :=
          intervalIntegral.integral_mono_interval hy.1 hy.2 le_rfl
            (.of_forall fun v ↦ norm_nonneg _) hr.norm

end TauCeti
