/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.TightBinding.LatticeUnifiedGap
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Asymptotics of the path-graph ratio

Let `q d = coherenceConstantSq d`, a closed trigonometric expression in `d` built from
`theta d = π / (d + 1)` (the angle of the adjacency spectrum of `pathGraph`). This file studies
`q` as `d → ∞`.

## Main definitions

* `pathGraphRatio d`: `√(q d)`.
* `pathGraphRatioLimit`: `√(π² / 3 - 2)`.
* `pathGraphRatioSubOne d`: `pathGraphRatio d - 1`.
* `pathGraphRatioLimitSubOne`: `pathGraphRatioLimit - 1`.

## Main results

* `pathGraphRatioSq_eq_one_iff`: for `2 ≤ d`, `q d = 1 ↔ d = 2 ∨ d = 3`.
* `pathGraphRatioSq_strictMonoOn`: `q` is strictly increasing on `{d | 3 ≤ d}`.
* `one_lt_pathGraphRatioSq_lt`: `1 < q d < π² / 3 - 2` for `4 ≤ d`.
* `tendsto_pathGraphRatio`: `pathGraphRatio d → pathGraphRatioLimit` as `d → ∞`.
* `pathGraphRatioLimitSubOne_pos`: `0 < pathGraphRatioLimitSubOne`.
-/

public section

namespace TauCeti

open TightBinding Real Filter
open scoped Topology

/-- The square root of `coherenceConstantSq d`. -/
noncomputable def pathGraphRatio (d : ℕ) : ℝ := Real.sqrt (coherenceConstantSq d)

/-- The value `√(π² / 3 - 2)`. -/
noncomputable def pathGraphRatioLimit : ℝ := Real.sqrt (Real.pi ^ 2 / 3 - 2)

/-- The excess of `pathGraphRatio d` over `1`. -/
noncomputable def pathGraphRatioSubOne (d : ℕ) : ℝ := pathGraphRatio d - 1

/-- The excess of `pathGraphRatioLimit` over `1`. -/
noncomputable def pathGraphRatioLimitSubOne : ℝ := pathGraphRatioLimit - 1

/-- For `2 ≤ d`, `coherenceConstantSq d = 1` iff `d = 2` or `d = 3`. -/
theorem pathGraphRatioSq_eq_one_iff {d : ℕ} (_hd : 2 ≤ d) :
    coherenceConstantSq d = 1 ↔ d = 2 ∨ d = 3 := by
  have h := massConstantSq_eq_zero_iff (d := d)
  rw [massConstantSq_def] at h
  constructor
  · intro hc
    apply h.1
    linarith
  · intro hd23
    have h0 := h.2 hd23
    linarith

/-- `pathGraphRatioLimit` exceeds `1`. -/
theorem pathGraphRatioLimitSubOne_pos : 0 < pathGraphRatioLimitSubOne := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [sq_nonneg (Real.pi - 3), hpi]
  have hX : (1 : ℝ) < Real.pi ^ 2 / 3 - 2 := by linarith [hpi2]
  have hXnn : (0 : ℝ) ≤ Real.pi ^ 2 / 3 - 2 := by linarith [hX]
  rw [pathGraphRatioLimitSubOne, pathGraphRatioLimit]
  nlinarith [Real.sq_sqrt hXnn, Real.sqrt_nonneg (Real.pi ^ 2 / 3 - 2), hX]

private theorem tendsto_theta : Tendsto theta atTop (𝓝 0) := by
  have h1 : Tendsto (fun d : ℕ => (d : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  rw [show theta = fun d : ℕ => Real.pi / ((d : ℝ) + 1) from funext theta_def]
  exact tendsto_const_nhds.div_atTop h1

private theorem tendsto_inv_natCast_add_one :
    Tendsto (fun d : ℕ => ((d : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private theorem tendsto_sub_one_div_add_one :
    Tendsto (fun d : ℕ => ((d : ℝ) - 1) / ((d : ℝ) + 1)) atTop (𝓝 1) := by
  have h_eq : ∀ d : ℕ, ((d : ℝ) - 1) / ((d : ℝ) + 1) = 1 - 2 * ((d : ℝ) + 1)⁻¹ := by
    intro d
    have hd : (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  simp_rw [h_eq]
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_natCast_add_one)

private theorem tendsto_sin_theta_div_theta :
    Tendsto (fun d : ℕ => Real.sin (theta d) / theta d) atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
    have hderiv := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [slope, Real.sin_zero, div_eq_inv_mul] using hderiv
  refine h0.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_theta, ?_⟩)
  exact Eventually.of_forall fun d => (theta_pos d).ne'

private theorem tendsto_prefactor :
    Tendsto (fun d : ℕ => 2 * (((d : ℝ) - 1) / ((d : ℝ) + 1)) / Real.cos (theta d) ^ 2)
      atTop (𝓝 2) := by
  have h_cos : Tendsto (fun d : ℕ => Real.cos (theta d)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp tendsto_theta
  have hden : Tendsto (fun d : ℕ => Real.cos (theta d) ^ 2) atTop (𝓝 1) := by
    simpa using h_cos.pow 2
  convert (tendsto_const_nhds.mul tendsto_sub_one_div_add_one).div hden (by norm_num) using 1
  norm_num

private theorem tendsto_inner :
    Tendsto (fun d : ℕ =>
      (1 / 6 + (((d : ℝ) + 1)⁻¹) ^ 2 / 3) *
        (Real.pi * (Real.sin (theta d) / theta d)) ^ 2 - 1)
      atTop (𝓝 (Real.pi ^ 2 / 6 - 1)) := by
  have hA : Tendsto (fun d : ℕ => 1 / 6 + (((d : ℝ) + 1)⁻¹) ^ 2 / 3) atTop (𝓝 (1 / 6)) := by
    simpa using tendsto_const_nhds.add ((tendsto_inv_natCast_add_one.pow 2).div_const 3)
  have hB : Tendsto (fun d : ℕ => (Real.pi * (Real.sin (theta d) / theta d)) ^ 2)
      atTop (𝓝 (Real.pi ^ 2)) := by
    simpa using (tendsto_const_nhds.mul tendsto_sin_theta_div_theta).pow 2
  have hAB := (hA.mul hB).sub (tendsto_const_nhds (x := (1 : ℝ)))
  convert hAB using 2
  ring

private theorem tendsto_pathGraphRatioSq :
    Tendsto coherenceConstantSq atTop (𝓝 (Real.pi ^ 2 / 3 - 2)) := by
  have h := tendsto_prefactor.mul tendsto_inner
  have h_prod : Tendsto (fun d : ℕ =>
      (2 * (((d : ℝ) - 1) / ((d : ℝ) + 1)) / Real.cos (theta d) ^ 2) *
        ((1 / 6 + (((d : ℝ) + 1)⁻¹) ^ 2 / 3) *
          (Real.pi * (Real.sin (theta d) / theta d)) ^ 2 - 1))
      atTop (𝓝 (Real.pi ^ 2 / 3 - 2)) := by
    convert h using 2
    ring
  refine h_prod.congr fun d => ?_
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [coherenceConstantSq_def, theta_def]
  field_simp
  ring

/-- `pathGraphRatio d` tends to `√(π² / 3 - 2)`. -/
theorem tendsto_pathGraphRatio :
    Tendsto pathGraphRatio atTop (𝓝 pathGraphRatioLimit) :=
  (Real.continuous_sqrt.tendsto _).comp tendsto_pathGraphRatioSq

private lemma sin_sub_mul_cos_ge_quarter_cube {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ Real.pi / 6) :
    t ^ 3 / 4 ≤ Real.sin t - t * Real.cos t := by
  let h : ℝ → ℝ := fun x => Real.sin x - x * Real.cos x - x ^ 3 / 4
  have hderiv : ∀ x ∈ Set.Icc 0 (Real.pi / 6),
      HasDerivAt h (x * (Real.sin x - 3 * x / 4)) x := by
    intro x _
    have h1 := Real.hasDerivAt_sin x
    have h2 := (hasDerivAt_id' x).mul (Real.hasDerivAt_cos x)
    have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (x + x) x := by
      have hsq : (fun u : ℝ => u ^ 2) = fun u => u * u := by ext u; ring
      rw [hsq]
      convert (hasDerivAt_id' x).mul (hasDerivAt_id' x) using 1
      ring
    have hp3 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * x ^ 2) x := by
      have hcu : (fun u : ℝ => u ^ 3) = fun u => u ^ 2 * u := by ext u; ring
      rw [hcu]
      convert hp2.mul (hasDerivAt_id' x) using 1
      ring
    have h3 := hp3.div_const 4
    convert (h1.sub h2).sub h3 using 1
    ring
  have hmono : MonotoneOn h (Set.Icc 0 (Real.pi / 6)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 6))
    · exact (Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)).sub
        ((continuous_pow 3).div_const 4) |>.continuousOn
    · intro x hx
      exact (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x (Set.Ioo_subset_Icc_self hx)).deriv]
      have hx0 : 0 < x := hx.1
      have hsin := Real.sin_gt_sub_cube hx0
      have hx2 : x ^ 2 < 1 / 2 := by nlinarith [hx.2, Real.pi_lt_four]
      have hsin_ge : 3 * x / 4 ≤ Real.sin x := by nlinarith
      exact mul_nonneg hx0.le (sub_nonneg.mpr hsin_ge)
  have hle := hmono ⟨le_rfl, by positivity⟩ ⟨ht0, ht1⟩ ht0
  dsimp only [h] at hle
  norm_num [Real.sin_zero] at hle
  linarith

private noncomputable def fAmp (t : ℝ) : ℝ :=
  Real.pi ^ 2 / 3 * (Real.sin t / t) ^ 2 + 2 / 3 * Real.sin t ^ 2 - 2

private noncomputable def gRatio (t : ℝ) : ℝ :=
  (1 - 2 * t / Real.pi) * (fAmp t / Real.cos t ^ 2)

private lemma pathGraphRatioSq_eq_gRatio {d : ℕ} :
    coherenceConstantSq d = gRatio (theta d) := by
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  rw [coherenceConstantSq_def, gRatio, fAmp, theta_def]
  field_simp
  ring

private lemma fAmp_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.pi / 6) : 0 < fAmp t := by
  have hsin_gt := Real.sin_gt_sub_cube ht0
  have hdiv_gt : 1 - t ^ 2 / 6 < Real.sin t / t := by
    rw [lt_div_iff₀ ht0]
    nlinarith
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have ht2 : t ^ 2 ≤ (Real.pi / 6) ^ 2 := by nlinarith
  have hdiv_lo : (0.95 : ℝ) < Real.sin t / t := by nlinarith
  have hdiv_sq : (0.9025 : ℝ) < (Real.sin t / t) ^ 2 := by nlinarith
  have hpi2 : (9.85 : ℝ) < Real.pi ^ 2 := by nlinarith
  have _hsin_sq_nn : 0 ≤ Real.sin t ^ 2 := sq_nonneg _
  rw [fAmp]
  nlinarith

private lemma hasDerivAt_fAmp {t : ℝ} (ht0 : 0 < t) :
    HasDerivAt fAmp
      (2 * Real.pi ^ 2 / 3 * (Real.sin t / t) * ((t * Real.cos t - Real.sin t) / t ^ 2) +
        4 / 3 * Real.sin t * Real.cos t) t := by
  have hquot : HasDerivAt (fun x => Real.sin x / x)
      ((Real.cos t * t - Real.sin t * 1) / t ^ 2) t :=
    (Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht0.ne'
  have h1 : HasDerivAt (fun x => Real.pi ^ 2 / 3 * (Real.sin x / x) ^ 2)
      (2 * Real.pi ^ 2 / 3 * (Real.sin t / t) * ((t * Real.cos t - Real.sin t) / t ^ 2)) t := by
    have hsq : (fun x => (Real.sin x / x) ^ 2) = fun x => (Real.sin x / x) * (Real.sin x / x) := by
      ext x; ring
    have hs : HasDerivAt (fun x => (Real.sin x / x) ^ 2)
        (2 * (Real.sin t / t) * ((Real.cos t * t - Real.sin t * 1) / t ^ 2)) t := by
      rw [hsq]
      convert hquot.mul hquot using 1
      ring
    convert hs.const_mul (Real.pi ^ 2 / 3) using 1
    ring
  have h2 : HasDerivAt (fun x => 2 / 3 * Real.sin x ^ 2)
      (4 / 3 * Real.sin t * Real.cos t) t := by
    have hsq2 : (fun x => Real.sin x ^ 2) = fun x => Real.sin x * Real.sin x := by
      ext x; ring
    have hs : HasDerivAt (fun x => Real.sin x ^ 2) (2 * Real.sin t * Real.cos t) t := by
      rw [hsq2]
      convert (Real.hasDerivAt_sin t).mul (Real.hasDerivAt_sin t) using 1
      ring
    convert hs.const_mul (2 / 3) using 1
    ring
  have hf_eq : fAmp = fun x => Real.pi ^ 2 / 3 * (Real.sin x / x) ^ 2 +
      2 / 3 * Real.sin x ^ 2 - 2 := by
    ext x; rfl
  rw [hf_eq]
  convert (h1.add h2).sub (hasDerivAt_const t 2) using 1
  ring

private lemma deriv_fAmp_le {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.pi / 6) :
    2 * Real.pi ^ 2 / 3 * (Real.sin t / t) * ((t * Real.cos t - Real.sin t) / t ^ 2) +
        4 / 3 * Real.sin t * Real.cos t ≤ -t / 5 := by
  have hsin_gt := Real.sin_gt_sub_cube ht0
  have hsin_le := Real.sin_le ht0.le
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have _ht2 : t ^ 2 ≤ (Real.pi / 6) ^ 2 := by nlinarith
  have hdiv_lo : (0.95 : ℝ) < Real.sin t / t := by
    rw [lt_div_iff₀ ht0]
    nlinarith
  have hcube := sin_sub_mul_cos_ge_quarter_cube ht0.le ht1
  have hterm1 : (t * Real.cos t - Real.sin t) / t ^ 2 ≤ -t / 4 := by
    rw [div_le_iff₀ (sq_pos_of_pos ht0)]
    linarith
  have _hcos_le : Real.cos t ≤ 1 := Real.cos_le_one t
  have hsin_nn : 0 ≤ Real.sin t := Real.sin_nonneg_of_nonneg_of_le_pi ht0.le (by linarith)
  have hprod1 : 2 * Real.pi ^ 2 / 3 * (Real.sin t / t) * ((t * Real.cos t - Real.sin t) / t ^ 2)
      ≤ 2 * Real.pi ^ 2 / 3 * 0.95 * (-t / 4) := by
    have hA : 2 * Real.pi ^ 2 / 3 * 0.95 ≤ 2 * Real.pi ^ 2 / 3 * (Real.sin t / t) :=
      mul_le_mul_of_nonneg_left hdiv_lo.le (by positivity)
    have hB : 2 * Real.pi ^ 2 / 3 * (Real.sin t / t) * ((t * Real.cos t - Real.sin t) / t ^ 2) ≤
        2 * Real.pi ^ 2 / 3 * (Real.sin t / t) * (-t / 4) :=
      mul_le_mul_of_nonneg_left hterm1 (by positivity)
    have hC : 2 * Real.pi ^ 2 / 3 * (Real.sin t / t) * (-t / 4) ≤
        2 * Real.pi ^ 2 / 3 * 0.95 * (-t / 4) :=
      mul_le_mul_of_nonpos_right hA (by linarith)
    linarith
  have hprod2 : 4 / 3 * Real.sin t * Real.cos t ≤ 4 / 3 * t := by
    nlinarith
  have hpi2 : (9.85 : ℝ) < Real.pi ^ 2 := by nlinarith
  nlinarith

private lemma one_sub_two_mul_div_pi_pos {t : ℝ} (ht8 : t < Real.pi / 8) :
    0 < 1 - 2 * t / Real.pi := by
  rw [sub_pos, div_lt_one Real.pi_pos]
  linarith [Real.pi_pos]

private lemma bracket_le {t : ℝ} (ht0 : 0 < t) (ht8 : t < Real.pi / 8) :
    2 * (1 - 2 * t / Real.pi) * Real.sin t - 2 / Real.pi * Real.cos t ≤
      2 * t - 3 * t ^ 2 / Real.pi - 2 / Real.pi := by
  have h1_pos := one_sub_two_mul_div_pi_pos ht8
  have hsin_le := Real.sin_le ht0.le
  have hcos_ge : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have h1 : 2 * (1 - 2 * t / Real.pi) * Real.sin t ≤ 2 * (1 - 2 * t / Real.pi) * t :=
    mul_le_mul_of_nonneg_left hsin_le (by linarith)
  have h2 : 2 / Real.pi * (1 - t ^ 2 / 2) ≤ 2 / Real.pi * Real.cos t :=
    mul_le_mul_of_nonneg_left hcos_ge (by positivity)
  have h3 : 2 * (1 - 2 * t / Real.pi) * t - 2 / Real.pi * (1 - t ^ 2 / 2) =
      2 * t - 3 * t ^ 2 / Real.pi - 2 / Real.pi := by ring
  linarith

private lemma fAmp_le_two {t : ℝ} (ht0 : 0 < t) (ht6 : t ≤ Real.pi / 6) : fAmp t ≤ 2 := by
  have hsin_le := Real.sin_le ht0.le
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  rw [fAmp]
  have hdiv_le : Real.sin t / t ≤ 1 := (div_le_one ht0).mpr hsin_le
  have hdiv_sq : (Real.sin t / t) ^ 2 ≤ 1 := by
    nlinarith [div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi ht0.le (by linarith)) ht0.le]
  have hsin_sq : Real.sin t ^ 2 ≤ 1 := by
    nlinarith [Real.sin_le_one t,
      Real.sin_nonneg_of_nonneg_of_le_pi ht0.le (by linarith)]
  have hpi2 : Real.pi ^ 2 < 9.93 := by nlinarith
  nlinarith

private lemma bracket_quad_lt {t : ℝ} (ht8 : t < Real.pi / 8) :
    2 * t - 3 * t ^ 2 / Real.pi - 2 / Real.pi < 0.005 := by
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hpi_pos := Real.pi_pos
  have hdiff : (2 * (Real.pi / 8) - 3 * (Real.pi / 8) ^ 2 / Real.pi) -
      (2 * t - 3 * t ^ 2 / Real.pi) =
      (Real.pi / 8 - t) * (2 - 3 * (Real.pi / 8 + t) / Real.pi) := by
    field_simp [Real.pi_pos.ne']
    ring
  have hfac : 0 ≤ (Real.pi / 8 - t) * (2 - 3 * (Real.pi / 8 + t) / Real.pi) := by
    refine mul_nonneg (by linarith) ?_
    rw [sub_nonneg, div_le_iff₀ Real.pi_pos]
    linarith
  have _h_quad : 2 * t - 3 * t ^ 2 / Real.pi - 2 / Real.pi ≤
      2 * (Real.pi / 8) - 3 * (Real.pi / 8) ^ 2 / Real.pi - 2 / Real.pi := by
    linarith
  have h_eval :
      2 * (Real.pi / 8) - 3 * (Real.pi / 8) ^ 2 / Real.pi - 2 / Real.pi < 0.005 := by
    have h1 : 3 * (Real.pi / 8) ^ 2 / Real.pi = 3 * Real.pi / 64 := by
      field_simp [Real.pi_pos.ne']; ring
    rw [h1]
    have h2 : 2 / 3.15 < 2 / Real.pi :=
      div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_lt
    linarith
  linarith

private lemma gRatio_num_neg_of_le {t f' : ℝ} (ht0 : 0 < t) (ht8 : t < Real.pi / 8)
    (ht12 : t ≤ Real.pi / 12) (hcos_pos : 0 < Real.cos t) (hf_le : f' ≤ -t / 5) :
    (1 - 2 * t / Real.pi) * f' * Real.cos t +
      fAmp t * (2 * (1 - 2 * t / Real.pi) * Real.sin t - 2 / Real.pi * Real.cos t) < 0 := by
  have h1_pos := one_sub_two_mul_div_pi_pos ht8
  have hf_pos := fAmp_pos ht0 (by linarith [Real.pi_pos])
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hbr_le := bracket_le ht0 ht8
  have hbr_neg : 2 * t - 3 * t ^ 2 / Real.pi - 2 / Real.pi < 0 := by
    have ht_sq : 0 ≤ 3 * t ^ 2 / Real.pi := by positivity
    have h2pi : (0.634 : ℝ) < 2 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      linarith
    linarith
  have htermA : (1 - 2 * t / Real.pi) * f' * Real.cos t < 0 := by
    have hf_neg : f' < 0 := by linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1_pos hf_neg) hcos_pos
  have htermB : fAmp t * (2 * (1 - 2 * t / Real.pi) * Real.sin t - 2 / Real.pi * Real.cos t)
      < 0 :=
    mul_neg_of_pos_of_neg hf_pos (lt_of_le_of_lt hbr_le hbr_neg)
  linarith

private lemma gRatio_num_neg_of_gt {t f' : ℝ} (ht0 : 0 < t) (ht8 : t < Real.pi / 8)
    (ht12 : Real.pi / 12 < t) (hcos_pos : 0 < Real.cos t) (hf_le : f' ≤ -t / 5) :
    (1 - 2 * t / Real.pi) * f' * Real.cos t +
      fAmp t * (2 * (1 - 2 * t / Real.pi) * Real.sin t - 2 / Real.pi * Real.cos t) < 0 := by
  have ht6 : t ≤ Real.pi / 6 := by linarith [Real.pi_pos]
  have h1_pos := one_sub_two_mul_div_pi_pos ht8
  have hf_pos := fAmp_pos ht0 ht6
  have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  have hbr_le := bracket_le ht0 ht8
  have h1_ge : (3 / 4 : ℝ) < 1 - 2 * t / Real.pi := by
    have : 2 * t / Real.pi < 1 / 4 := by
      rw [div_lt_iff₀ Real.pi_pos]
      linarith
    linarith
  have hcos_ge : 1 - t ^ 2 / 2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have hcos_gt : (0.9 : ℝ) < Real.cos t := by
    have : t ^ 2 < 0.2 := by nlinarith
    linarith
  have htermA : (1 - 2 * t / Real.pi) * f' * Real.cos t < -0.03 := by
    have hf'_neg : f' ≤ -Real.pi / 60 := by linarith
    have hA1 : (1 - 2 * t / Real.pi) * f' ≤ (3 / 4) * (-Real.pi / 60) := by
      have hA1a : (1 - 2 * t / Real.pi) * f' ≤ (1 - 2 * t / Real.pi) * (-Real.pi / 60) :=
        mul_le_mul_of_nonneg_left hf'_neg h1_pos.le
      have hA1b : (1 - 2 * t / Real.pi) * (-Real.pi / 60) ≤ (3 / 4) * (-Real.pi / 60) :=
        mul_le_mul_of_nonpos_right h1_ge.le (by linarith [Real.pi_pos])
      linarith
    have hA2 : (1 - 2 * t / Real.pi) * f' * Real.cos t ≤ (3 / 4) * (-Real.pi / 60) * 0.9 := by
      have hA2a : (1 - 2 * t / Real.pi) * f' * Real.cos t ≤
          (3 / 4) * (-Real.pi / 60) * Real.cos t :=
        mul_le_mul_of_nonneg_right hA1 hcos_pos.le
      have hA2b : (3 / 4) * (-Real.pi / 60) * Real.cos t ≤ (3 / 4) * (-Real.pi / 60) * 0.9 :=
        mul_le_mul_of_nonpos_left hcos_gt.le (by linarith [Real.pi_pos])
      linarith
    linarith
  have htermB : fAmp t * (2 * (1 - 2 * t / Real.pi) * Real.sin t - 2 / Real.pi * Real.cos t)
      ≤ 0.01 := by
    have hbr_ub := bracket_quad_lt ht8
    have h1 : fAmp t * (2 * (1 - 2 * t / Real.pi) * Real.sin t - 2 / Real.pi * Real.cos t) ≤
        fAmp t * (2 * t - 3 * t ^ 2 / Real.pi - 2 / Real.pi) :=
      mul_le_mul_of_nonneg_left hbr_le hf_pos.le
    have h2 : fAmp t * (2 * t - 3 * t ^ 2 / Real.pi - 2 / Real.pi) ≤ 2 * 0.005 := by
      rcases le_or_gt (2 * t - 3 * t ^ 2 / Real.pi - 2 / Real.pi) 0 with hle | hgt
      · exact (mul_nonpos_of_nonneg_of_nonpos hf_pos.le hle).trans (by norm_num)
      · exact mul_le_mul (fAmp_le_two ht0 ht6) hbr_ub.le hgt.le (by norm_num)
    linarith
  linarith

private lemma hasDerivAt_gRatio {t f' : ℝ} (hcos_pos : 0 < Real.cos t)
    (hf : HasDerivAt fAmp f' t) :
    HasDerivAt gRatio
      (((1 - 2 * t / Real.pi) * f' * Real.cos t +
        fAmp t * (2 * (1 - 2 * t / Real.pi) * Real.sin t - 2 / Real.pi * Real.cos t)) /
        Real.cos t ^ 3) t := by
  have hcos2 : HasDerivAt (fun x => Real.cos x ^ 2) (-2 * Real.cos t * Real.sin t) t := by
    have hsq : (fun x => Real.cos x ^ 2) = fun x => Real.cos x * Real.cos x := by
      ext x; ring
    rw [hsq]
    convert (Real.hasDerivAt_cos t).mul (Real.hasDerivAt_cos t) using 1
    ring
  have hq : HasDerivAt (fun x => fAmp x / Real.cos x ^ 2)
      ((f' * Real.cos t + 2 * fAmp t * Real.sin t) / Real.cos t ^ 3) t := by
    convert hf.div hcos2 (pow_ne_zero 2 hcos_pos.ne') using 1
    field_simp [hcos_pos.ne']
    ring
  have hl : HasDerivAt (fun x => 1 - 2 * x / Real.pi) (-2 / Real.pi) t := by
    have hlin : HasDerivAt (fun x => 2 * x / Real.pi) (2 / Real.pi) t := by
      convert ((hasDerivAt_id' t).const_mul 2).div_const Real.pi using 1
      ring
    convert (hasDerivAt_const t 1).sub hlin using 1
    ring
  have hg : HasDerivAt gRatio
      ((-2 / Real.pi) * (fAmp t / Real.cos t ^ 2) +
        (1 - 2 * t / Real.pi) *
          ((f' * Real.cos t + 2 * fAmp t * Real.sin t) / Real.cos t ^ 3)) t :=
    hl.mul hq
  convert hg using 1
  field_simp [hcos_pos.ne']
  ring

private lemma gRatio_strictAntiOn_Ioc_pi_div_eight :
    StrictAntiOn gRatio (Set.Ioc 0 (Real.pi / 8)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / 8))
  · refine ContinuousOn.mul
      (continuousOn_const.sub ((continuousOn_const.mul continuousOn_id).div_const Real.pi))
      (ContinuousOn.div ?_ (Real.continuous_cos.continuousOn.pow 2) ?_)
    · unfold fAmp
      exact ContinuousOn.sub
        (ContinuousOn.add
          (ContinuousOn.mul continuousOn_const
            (ContinuousOn.pow (Real.continuous_sin.continuousOn.div continuousOn_id
              (fun x (hx : x ∈ Set.Ioc 0 (Real.pi / 8)) => hx.1.ne')) 2))
          (ContinuousOn.mul continuousOn_const (Real.continuous_sin.continuousOn.pow 2)))
        continuousOn_const
    · intro x hx
      have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
      positivity
  · intro t ht
    rw [interior_Ioc] at ht
    have ht0 : 0 < t := ht.1
    have ht8 : t < Real.pi / 8 := ht.2
    have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hf_le := deriv_fAmp_le ht0 (by linarith [Real.pi_pos])
    rw [(hasDerivAt_gRatio hcos_pos (hasDerivAt_fAmp ht0)).deriv]
    refine div_neg_of_neg_of_pos ?_ (pow_pos hcos_pos 3)
    rcases le_or_gt t (Real.pi / 12) with ht12 | ht12
    · exact gRatio_num_neg_of_le ht0 ht8 ht12 hcos_pos hf_le
    · exact gRatio_num_neg_of_gt ht0 ht8 ht12 hcos_pos hf_le

private lemma cos_le_taylor_four {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 4) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  rcases eq_or_lt_of_le hx with rfl | hx0
  · norm_num
  · have hsin : x / 2 - (x / 2) ^ 3 / 6 < Real.sin (x / 2) :=
      Real.sin_gt_sub_cube (by positivity)
    have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h2
      have hsc := Real.sin_sq_add_cos_sq (x / 2)
      linarith
    rw [hcos]
    have hsq : (x / 2 - (x / 2) ^ 3 / 6) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
      have h1 : (x / 2) ^ 2 ≤ 4 := by nlinarith
      have hnonneg : 0 ≤ x / 2 - (x / 2) ^ 3 / 6 := by
        rw [show x / 2 - (x / 2) ^ 3 / 6 = (x / 2) * (1 - (x / 2) ^ 2 / 6) by ring]
        exact mul_nonneg (by positivity) (by linarith)
      nlinarith
    nlinarith [sq_nonneg ((x / 2) ^ 3 / 6)]

private lemma sin_le_taylor_five {x : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 4) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let h : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 4,
      HasDerivAt h (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
    intro t _
    have hp2 : HasDerivAt (fun u : ℝ => u ^ 2) (t + t) t := by
      have hsq : (fun u : ℝ => u ^ 2) = fun u => u * u := by ext u; ring
      rw [hsq]
      convert (hasDerivAt_id' t).mul (hasDerivAt_id' t) using 1
      ring
    have hp3 : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ 2) t := by
      have hcu : (fun u : ℝ => u ^ 3) = fun u => u ^ 2 * u := by ext u; ring
      rw [hcu]
      convert hp2.mul (hasDerivAt_id' t) using 1
      ring
    have hp4 : HasDerivAt (fun u : ℝ => u ^ 4)
        ((t + t) * t ^ 2 + t ^ 2 * (t + t)) t := by
      have hq : (fun u : ℝ => u ^ 4) = fun u => u ^ 2 * u ^ 2 := by ext u; ring
      rw [hq]
      exact hp2.mul hp2
    have hp5 : HasDerivAt (fun u : ℝ => u ^ 5) (5 * t ^ 4) t := by
      have hqi : (fun u : ℝ => u ^ 5) = fun u => u ^ 4 * u := by ext u; ring
      rw [hqi]
      convert hp4.mul (hasDerivAt_id' t) using 1
      ring
    have h1 := ((hasDerivAt_id' t).sub (hp3.div_const 6)).add (hp5.div_const 120)
    have h_eq : h = fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t := by ext u; rfl
    rw [h_eq]
    convert h1.sub (Real.hasDerivAt_sin t) using 1
    ring
  have hmono : MonotoneOn h (Set.Icc (0 : ℝ) 4) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 4)
    · exact (((continuous_id.sub ((continuous_pow 3).div_const 6)).add
        ((continuous_pow 5).div_const 120)).sub Real.continuous_sin).continuousOn
    · intro t ht
      exact (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      linarith [cos_le_taylor_four ht.1.le ht.2.le]
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hx, hx1⟩ hx
  dsimp only [h] at hle
  norm_num [Real.sin_zero] at hle
  linarith

private lemma pathGraphRatioSq_four_lt_five :
    coherenceConstantSq 4 < coherenceConstantSq 5 := by
  rw [coherenceConstantSq_four_eq, coherenceConstantSq_five]
  have h5 : (2533 : ℝ) < 1134 * Real.sqrt 5 := by
    have hsq : (2533 : ℝ) ^ 2 < (1134 * Real.sqrt 5) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 5]
  linarith

private lemma pathGraphRatioSq_five_lt_six :
    coherenceConstantSq 5 < coherenceConstantSq 6 := by
  rw [coherenceConstantSq_five, coherenceConstantSq_def, theta_def]
  simp only [Nat.cast_ofNat]
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hth_pos : 0 < Real.pi / 7 := by positivity
  have ht2_lo : (3.1415 / 7) ^ 2 < (Real.pi / 7) ^ 2 := by nlinarith
  have ht3_hi : (Real.pi / 7) ^ 3 < (3.1416 / 7) ^ 3 := by nlinarith
  have ht4_hi : (Real.pi / 7) ^ 4 < (3.1416 / 7) ^ 4 := by nlinarith
  have hsin_gt : Real.pi / 7 - (Real.pi / 7) ^ 3 / 6 < Real.sin (Real.pi / 7) :=
    Real.sin_gt_sub_cube hth_pos
  have _hsin_lo : (0.4337 : ℝ) < Real.sin (Real.pi / 7) := by nlinarith
  have hcos_le : Real.cos (Real.pi / 7) ≤ 1 - (Real.pi / 7) ^ 2 / 2 + (Real.pi / 7) ^ 4 / 24 :=
    cos_le_taylor_four hth_pos.le (by linarith)
  have hcos_pos : 0 < Real.cos (Real.pi / 7) := by
    have : 1 - (Real.pi / 7) ^ 2 / 2 ≤ Real.cos (Real.pi / 7) := Real.one_sub_sq_div_two_le_cos
    nlinarith
  have _hcos_ub : Real.cos (Real.pi / 7) < 0.9012 := by nlinarith
  have hcos2_ub : Real.cos (Real.pi / 7) ^ 2 < 0.8122 := by nlinarith
  have hsin2_lo : (0.188 : ℝ) < Real.sin (Real.pi / 7) ^ 2 := by nlinarith
  rw [show (6 : ℝ) + 1 = 7 by norm_num, show (6 : ℝ) - 1 = 5 by norm_num]
  have hden_pos : 0 < 7 * Real.cos (Real.pi / 7) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, lt_div_iff₀ hden_pos]
  nlinarith

private lemma pathGraphRatioSq_six_lt_seven :
    coherenceConstantSq 6 < coherenceConstantSq 7 := by
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have h6_ub : coherenceConstantSq 6 < 1.06 := by
    rw [coherenceConstantSq_def, theta_def]
    simp only [Nat.cast_ofNat]
    have hth6_pos : 0 < Real.pi / 7 := by positivity
    have ht2_lo : (3.1415 / 7) ^ 2 < (Real.pi / 7) ^ 2 := by nlinarith
    have ht3_lo : (3.1415 / 7) ^ 3 < (Real.pi / 7) ^ 3 := by nlinarith
    have ht4_hi : (Real.pi / 7) ^ 4 < (3.1416 / 7) ^ 4 := by nlinarith
    have ht5_hi : (Real.pi / 7) ^ 5 < (3.1416 / 7) ^ 5 := by nlinarith
    have hsin6_le : Real.sin (Real.pi / 7) ≤
        Real.pi / 7 - (Real.pi / 7) ^ 3 / 6 + (Real.pi / 7) ^ 5 / 120 :=
      sin_le_taylor_five hth6_pos.le (by linarith)
    have _hsin6_ub : Real.sin (Real.pi / 7) < 0.434 := by nlinarith
    have hsin6_nn : 0 ≤ Real.sin (Real.pi / 7) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hth6_pos.le (by linarith)
    have hsin6_sq : Real.sin (Real.pi / 7) ^ 2 < 0.1884 := by nlinarith
    have hcos6_sq : (0.8116 : ℝ) < Real.cos (Real.pi / 7) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (Real.pi / 7)
      linarith
    rw [show (6 : ℝ) + 1 = 7 by norm_num, show (6 : ℝ) - 1 = 5 by norm_num]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have h7_lo : (1.07 : ℝ) < coherenceConstantSq 7 := by
    rw [coherenceConstantSq_def, theta_def]
    simp only [Nat.cast_ofNat]
    have hth7_pos : 0 < Real.pi / 8 := by positivity
    have ht2_lo : (3.1415 / 8) ^ 2 < (Real.pi / 8) ^ 2 := by nlinarith
    have ht3_hi : (Real.pi / 8) ^ 3 < (3.1416 / 8) ^ 3 := by nlinarith
    have ht4_hi : (Real.pi / 8) ^ 4 < (3.1416 / 8) ^ 4 := by nlinarith
    have hsin7_gt : Real.pi / 8 - (Real.pi / 8) ^ 3 / 6 < Real.sin (Real.pi / 8) :=
      Real.sin_gt_sub_cube hth7_pos
    have hcos7_le : Real.cos (Real.pi / 8) ≤ 1 - (Real.pi / 8) ^ 2 / 2 + (Real.pi / 8) ^ 4 / 24 :=
      cos_le_taylor_four hth7_pos.le (by linarith)
    have hcos7_pos : 0 < Real.cos (Real.pi / 8) := by
      have : 1 - (Real.pi / 8) ^ 2 / 2 ≤ Real.cos (Real.pi / 8) := Real.one_sub_sq_div_two_le_cos
      nlinarith
    have _hcos7_ub : Real.cos (Real.pi / 8) < 0.924 := by nlinarith
    have hcos7_sq : Real.cos (Real.pi / 8) ^ 2 < 0.8538 := by nlinarith
    have _hsin7_lo : (0.3825 : ℝ) < Real.sin (Real.pi / 8) := by nlinarith
    have hsin7_sq : (0.1463 : ℝ) < Real.sin (Real.pi / 8) ^ 2 := by nlinarith
    rw [show (7 : ℝ) + 1 = 8 by norm_num, show (7 : ℝ) - 1 = 6 by norm_num]
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- `coherenceConstantSq` is strictly increasing on `{d | 3 ≤ d}`. -/
theorem pathGraphRatioSq_strictMonoOn :
    StrictMonoOn coherenceConstantSq {d : ℕ | 3 ≤ d} := by
  have hstep : ∀ d : ℕ, 3 ≤ d → coherenceConstantSq d < coherenceConstantSq (d + 1) := by
    intro d hd
    rcases (by omega : d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ 7 ≤ d) with
      rfl | rfl | rfl | rfl | hd7
    · rw [coherenceConstantSq_three]
      exact one_lt_coherenceConstantSq 4 (by norm_num)
    · exact pathGraphRatioSq_four_lt_five
    · exact pathGraphRatioSq_five_lt_six
    · exact pathGraphRatioSq_six_lt_seven
    · rw [pathGraphRatioSq_eq_gRatio, pathGraphRatioSq_eq_gRatio]
      refine gRatio_strictAntiOn_Ioc_pi_div_eight ?_ ?_ ?_
      · exact ⟨theta_pos (d + 1), by
          rw [theta_def]
          apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
          push_cast
          have : (7 : ℝ) ≤ d := by exact_mod_cast hd7
          linarith⟩
      · exact ⟨theta_pos d, by
          rw [theta_def]
          apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
          have : (7 : ℝ) ≤ d := by exact_mod_cast hd7
          linarith⟩
      · rw [theta_def, theta_def]
        apply div_lt_div_of_pos_left Real.pi_pos (by positivity)
        push_cast
        linarith
  intro a ha _b _hb hab
  have hmono : StrictMono (fun k : ℕ => coherenceConstantSq (k + 3)) :=
    strictMono_nat_of_lt_succ fun k => hstep (k + 3) (by omega)
  have ha' : (a - 3) + 3 = a := by
    simp only [Set.mem_ofPred_eq] at ha
    omega
  have hb' : (_b - 3) + 3 = _b := by
    simp only [Set.mem_ofPred_eq] at _hb
    omega
  rw [← ha', ← hb']
  exact hmono (by
    simp only [Set.mem_ofPred_eq] at ha _hb
    omega)

/-- For every `4 ≤ d`, `1 < coherenceConstantSq d < π² / 3 - 2`. -/
theorem one_lt_pathGraphRatioSq_lt {d : ℕ} (hd : 4 ≤ d) :
    1 < coherenceConstantSq d ∧ coherenceConstantSq d < Real.pi ^ 2 / 3 - 2 := by
  refine ⟨one_lt_coherenceConstantSq d hd, ?_⟩
  have hstep : coherenceConstantSq d < coherenceConstantSq (d + 1) :=
    pathGraphRatioSq_strictMonoOn (by simp; omega) (by simp; omega) (by omega)
  have hle : coherenceConstantSq (d + 1) ≤ Real.pi ^ 2 / 3 - 2 := by
    refine ge_of_tendsto tendsto_pathGraphRatioSq ?_
    refine eventually_atTop.mpr ⟨d + 1, fun k hk => ?_⟩
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact (pathGraphRatioSq_strictMonoOn (by simp; omega) (by simp; omega) hlt).le
  linarith

end TauCeti
