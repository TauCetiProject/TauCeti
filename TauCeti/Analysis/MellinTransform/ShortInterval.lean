/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.MellinInversion
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Decay

/-!
# Uniform Mellin decay for short-interval tests

For a fixed `C^N` test supported in `[0, 1]`, place a copy on `[X, X + hX]`. Its
Mellin transform has size `O(h X ^ σ (1 + h |t|)⁻ᴺ)` at `σ + it`, uniformly as
`h` tends to zero and `σ` ranges over a compact set. This is the decay needed
when summing the zero terms of an explicit formula with a short-interval test.

As in `TauCeti.exists_one_add_abs_im_pow_mul_norm_mellin_le`, use Mathlib's
`mellin_eq_fourier`. Here the logarithmic coordinates are additionally rescaled
by `h`, so the test profiles have common support and are smooth even at `h = 0`.
-/

public section

open MeasureTheory Set
open scoped FourierTransform

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

-- The divided difference removes the apparent singularity at width zero.
private noncomputable def shortIntervalLogProfile (f : ℝ → E) (p : (ℝ × ℝ) × ℝ) : E :=
  Real.exp (-p.1.2 * (p.1.1 * p.2)) •
    f (-p.2 * dslope Real.exp 0 (-(p.1.1 * p.2)))

private theorem shortIntervalLogProfile_apply {f : ℝ → E} {h : ℝ} (hh : h ≠ 0) (σ v : ℝ) :
    shortIntervalLogProfile f ((h, σ), v) =
      Real.exp (-σ * (h * v)) • f ((Real.exp (-(h * v)) - 1) / h) := by
  unfold shortIntervalLogProfile
  congr 2
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · rw [dslope_of_ne _ (neg_ne_zero.mpr (mul_ne_zero hh hv)), slope_def_field, sub_zero,
      Real.exp_zero]
    field_simp

private theorem contDiff_shortIntervalLogProfile {N : ℕ} {f : ℝ → E} (hf : ContDiff ℝ N f) :
    ContDiff ℝ N (shortIntervalLogProfile f) := by
  have hd : ContDiff ℝ N (dslope Real.exp 0) :=
    (analyticOnNhd_rexp.dslope 0).contDiff
  unfold shortIntervalLogProfile
  have ha : ContDiff ℝ N (fun p : (ℝ × ℝ) × ℝ ↦ -(p.1.1 * p.2)) := by fun_prop
  exact (by fun_prop : ContDiff ℝ N (fun p : (ℝ × ℝ) × ℝ ↦
    Real.exp (-p.1.2 * (p.1.1 * p.2)))).smul
    (hf.comp ((by fun_prop : ContDiff ℝ N (fun p : (ℝ × ℝ) × ℝ ↦ -p.2)).mul (hd.comp ha)))

private theorem tsupport_shortIntervalLogProfile_subset {f : ℝ → E}
    (hf : Function.support f ⊆ Icc (0 : ℝ) 1) {h : ℝ} (hh : 0 < h) (σ : ℝ) :
    tsupport (fun v ↦ shortIntervalLogProfile f ((h, σ), v)) ⊆ Icc (-1 : ℝ) 0 := by
  apply closure_minimal _ isClosed_Icc
  intro v hv
  rw [Function.mem_support, shortIntervalLogProfile_apply hh.ne'] at hv
  have hv' : (Real.exp (-(h * v)) - 1) / h ∈ Icc (0 : ℝ) 1 :=
    hf (fun hz ↦ hv (by simp [hz]))
  have he : 1 ≤ Real.exp (-(h * v)) := by linarith [(le_div_iff₀ hh).mp hv'.1]
  have hv₀ := Real.exp_le_exp.mp (by simpa only [Real.exp_zero] using he :
    Real.exp 0 ≤ Real.exp (-(h * v)))
  have hv₁ := (div_le_iff₀ hh).mp hv'.2
  constructor
  · have hm : h * (-1) ≤ h * v := by linarith [Real.add_one_le_exp (-(h * v))]
    exact le_of_mul_le_mul_left hm hh
  · exact nonpos_of_mul_nonpos_left (by linarith) hh

private theorem mellin_eq_smul_fourier_shortIntervalLogProfile (f : ℝ → E) {h : ℝ}
    (hh : 0 < h) (s : ℂ) :
    mellin (fun y ↦ f ((y - 1) / h)) s =
      h • 𝓕 (fun v ↦ shortIntervalLogProfile f ((h, s.re), v)) (h * s.im / (2 * Real.pi)) := by
  rw [mellin_eq_fourier]
  have he : (fun u ↦ Real.exp (-s.re * u) • f ((Real.exp (-u) - 1) / h)) =
      (fun u : ℝ ↦ shortIntervalLogProfile f ((h, s.re), h⁻¹ • u)) := by
    funext u
    rw [shortIntervalLogProfile_apply hh.ne', smul_eq_mul,
      ← mul_assoc h h⁻¹, mul_inv_cancel₀ hh.ne', one_mul]
  rw [he, fourier_comp_smul (fun v ↦ shortIntervalLogProfile f ((h, s.re), v))]
  simp [abs_of_pos hh, smul_eq_mul, mul_div_assoc]

private theorem exists_norm_fourier_shortIntervalLogProfile_le {N : ℕ} {f : ℝ → E}
    (hf : ContDiff ℝ N f) (hsupp : Function.support f ⊆ Icc (0 : ℝ) 1)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C > 0, ∀ {h : ℝ}, h ∈ Ioc (0 : ℝ) 1 → ∀ s : ℂ, s.re ∈ K →
      ‖𝓕 (fun v ↦ shortIntervalLogProfile f ((h, s.re), v)) (h * s.im / (2 * Real.pi))‖ ≤
        C / (1 + h * |s.im|) ^ N := by
  let S := Icc (-1 : ℝ) 0
  let P := Icc (0 : ℝ) 1 ×ˢ K
  have hS : IsCompact S := isCompact_Icc
  have hP : IsCompact P := isCompact_Icc.prod hK
  have hF := contDiff_shortIntervalLogProfile hf
  let g (p : ℝ × ℝ) (v : ℝ) := shortIntervalLogProfile f (p, v)
  have hg : ContDiffOn ℝ N (Function.uncurry g) univ := hF.contDiffOn
  obtain ⟨B, hB, hbound⟩ := hg.exists_nonneg_bound_iteratedFDeriv_uncurry_of_isOpen
    isOpen_univ hP hS (subset_univ _)
  let C := (2 * Real.pi) ^ N * (2 ^ N * (B * volume.real S))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C + 1, add_pos_of_nonneg_of_pos hC zero_lt_one, fun {h} hh s hs ↦ ?_⟩
  have hh₀ : 0 < h := hh.1
  have hd := tsupport_shortIntervalLogProfile_subset hsupp hh₀ s.re
  have hdiff : ContDiff ℝ N (g (h, s.re)) := hF.comp (contDiff_const.prodMk contDiff_id)
  have hderiv (n : ℕ) (hn : n ≤ N) (v : ℝ) : ‖iteratedFDeriv ℝ n (g (h, s.re)) v‖ ≤ B := by
    by_cases hv : v ∈ S
    · exact (hbound (h, s.re) ⟨⟨hh.1.le, hh.2⟩, hs⟩ v hv).2 n hn
    · rw [Function.notMem_support.mp (fun hm ↦ hv (hd (support_iteratedFDeriv_subset n hm))),
        norm_zero]
      exact hB
  let w := h * s.im / (2 * Real.pi)
  have hfour := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hdiff
    hS.measure_lt_top.ne hd hderiv w
  have hscale : 1 + h * |s.im| ≤ (2 * Real.pi) * (1 + ‖w‖) := by
    have hw : (2 * Real.pi) * ‖w‖ = h * |s.im| := by
      dsimp [w]
      rw [abs_div, abs_mul, abs_of_pos hh.1, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
      field_simp
    linarith [Real.two_le_pi]
  have hnorm : (1 + h * |s.im|) ^ N *
      ‖𝓕 (fun v ↦ shortIntervalLogProfile f ((h, s.re), v)) w‖ ≤ C := calc
    _ ≤ ((2 * Real.pi) * (1 + ‖w‖)) ^ N *
        ‖𝓕 (fun v ↦ shortIntervalLogProfile f ((h, s.re), v)) w‖ := by gcongr
    _ ≤ C := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hfour (by positivity)
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact hnorm.trans (le_add_of_nonneg_right zero_le_one)

/-- The Mellin transform of a `C^N` test rescaled to `[X, X + hX]` decays on vertical strips
with order `N` in the scaled frequency `h |Im s|`. The constant is independent of both
`X` and the relative width `h ∈ [0, 1]`. At `h * X = 0` the test in the formula is zero. -/
theorem exists_norm_mellin_shortInterval_le {N : ℕ} {f : ℝ → E}
    (hf : ContDiff ℝ N f) (hsupp : Function.support f ⊆ Icc (0 : ℝ) 1)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ C > 0, ∀ {X h : ℝ}, 0 ≤ X → h ∈ Icc (0 : ℝ) 1 → ∀ s : ℂ, s.re ∈ K →
      ‖mellin (fun y ↦ f ((y - X) / (h * X))) s‖ ≤ C * h * X ^ s.re / (1 + h * |s.im|) ^ N := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_fourier_shortIntervalLogProfile_le hf hsupp hK
  refine ⟨C, hC, fun {X h} hX hh s hs ↦ ?_⟩
  rcases eq_or_ne (h * X) 0 with hz | hz
  · have hzero : f 0 = 0 := by
      have hn : EqOn f (fun _ ↦ 0) (Iio (0 : ℝ)) := fun v hv ↦
        Function.notMem_support.mp fun hm ↦ (not_le_of_gt hv) (hsupp hm).1
      exact hn.closure hf.continuous continuous_const (by rw [closure_Iio]; exact le_rfl)
    simp only [hz, div_zero, hzero, mellin, smul_zero, integral_zero, norm_zero]
    positivity [Real.rpow_nonneg hX s.re, hh.1]
  have hX₀ := lt_of_le_of_ne hX (right_ne_zero_of_mul hz).symm
  have hh₀ := lt_of_le_of_ne hh.1 (left_ne_zero_of_mul hz).symm
  have hfour := hbound ⟨hh₀, hh.2⟩ s hs
  have harg (y : ℝ) : (X⁻¹ * y - 1) / h = (y - X) / (h * X) := by field_simp
  rw [← (funext fun y ↦ congrArg f (harg y)),
    mellin_comp_mul_left (fun y ↦ f ((y - 1) / h)) _ (inv_pos.mpr hX₀),
    mellin_eq_smul_fourier_shortIntervalLogProfile f hh₀, norm_smul, norm_smul,
    Complex.norm_cpow_eq_rpow_re_of_pos (inv_pos.mpr hX₀), Complex.neg_re, Real.inv_rpow hX,
    Real.rpow_neg hX, inv_inv, Real.norm_of_nonneg hh.1]
  calc
    _ ≤ X ^ s.re * (h * (C / (1 + h * |s.im|) ^ N)) := by gcongr
    _ = _ := by ring

end TauCeti
