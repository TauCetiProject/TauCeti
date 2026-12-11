/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Hardy

/-!
# Hardy's inequality with power weights in a finite-dimensional space

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure,
`p ≥ 1` and `s` real. For a `C¹` function `u` on `E`, valued in a real normed space, which
either has compact support, when `p < n + s`, or vanishes at the origin, when `p > n + s`,

`∫ ‖u(x)‖^p ‖x‖^(s - p) dx ≤ (p / |n + s - p|)^p ∫ ‖Du(x)‖^p ‖x‖^s dx`,

as extended integrals. For `s = 0` and `1 < p < n` this is the classical Hardy inequality
`∫ ‖u‖^p / ‖x‖^p ≤ (p / (n - p))^p ∫ ‖Du‖^p`.

## Main results

* `TauCeti.hardy_norm_rpow_weight_le`: Hardy's inequality with power weights.

## Method

In polar coordinates `x = r ω` (`TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`) the two
sides become integrals over the unit sphere of the radial integrals
`∫₀^∞ g^p r^(n - 1 + s - p) dr` and `∫₀^∞ f^p r^(n - 1 + s) dr`, with `g(r) = ‖u(r ω)‖` and
`f(r) = ‖Du(r ω)‖`. The fundamental theorem of calculus along the ray bounds `g(r)` by
`∫ᵣ^∞ f` in the first case and by `∫₀ʳ f` in the second, and the one-dimensional weighted Hardy
inequalities with `ε = (n - 1 + s)/p` (`TauCeti.hardy_tail_rpow_weight_le` and
`TauCeti.hardy_rpow_weight_le`) bound each ray. In dimension `0` the left side vanishes.

## References

* A. Bazan and W. Neves, *A scaling approach to Caffarelli–Kohn–Nirenberg inequality*, 2016,
  Theorems 2.1 and 2.2 and Lemma 3.1.
* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press, 1934,
  Theorem 330.
-/

public section

noncomputable section

open MeasureTheory Set Metric Module
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {u : E → F} {ω : E}

/-- Along a unit vector `ω`, the increment of a `C¹` function between `a ω` and `b ω` is at most
the integral of the norm of its derivative over `(a, b]`. -/
private theorem enorm_sub_le_lintegral_fderiv_smul (hu : ContDiff ℝ 1 u) (hω : ‖ω‖ = 1)
    {a b : ℝ} (hab : a ≤ b) :
    ‖u (b • ω) - u (a • ω)‖ₑ ≤ ∫⁻ t in Ioc a b, ‖fderiv ℝ u (t • ω)‖ₑ := by
  have hγ : ContDiff ℝ 1 fun t : ℝ ↦ u (t • ω) := hu.comp (contDiff_id.smul contDiff_const)
  refine ((eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hγ.contDiffOn hab).trans_eq
    (by rw [restrict_Ioc_eq_restrict_Icc])).trans (lintegral_mono fun t ↦ ?_)
  have hd : deriv (fun t : ℝ ↦ u (t • ω)) t = fderiv ℝ u (t • ω) ω := by
    simpa only [zero_add] using (hu.differentiable one_ne_zero (0 + t • ω)).deriv_comp_add_smul
  simpa only [hd, ← ofReal_norm, hω, ENNReal.ofReal_one, mul_one] using
    (fderiv ℝ u (t • ω)).le_opENorm ω

/-- Along a unit vector, a compactly supported `C¹` function is bounded by the tail integral of
the norm of its derivative. -/
private theorem enorm_apply_smul_le_lintegral_Ici (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hω : ‖ω‖ = 1) (r : ℝ) : ‖u (r • ω)‖ₑ ≤ ∫⁻ t in Ici r, ‖fderiv ℝ u (t • ω)‖ₑ := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
  have hb : u (max r (R + 1) • ω) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ by
    have h := mem_closedBall_zero_iff.1 (hR hm)
    rw [norm_smul, hω, mul_one, Real.norm_eq_abs] at h
    linarith [le_abs_self (max r (R + 1)), le_max_right r (R + 1)]
  calc ‖u (r • ω)‖ₑ = ‖u (max r (R + 1) • ω) - u (r • ω)‖ₑ := by rw [hb, zero_sub, eNorm_neg]
    _ ≤ ∫⁻ t in Ioc r (max r (R + 1)), ‖fderiv ℝ u (t • ω)‖ₑ :=
        enorm_sub_le_lintegral_fderiv_smul hu hω (le_max_left _ _)
    _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)

/-- Along a unit vector, a `C¹` function vanishing at the origin is bounded by the integral of
the norm of its derivative from the origin. -/
private theorem enorm_apply_smul_le_lintegral_Ioc (hu : ContDiff ℝ 1 u) (h0 : u 0 = 0)
    (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖u (r • ω)‖ₑ ≤ ∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (t • ω)‖ₑ := by
  calc ‖u (r • ω)‖ₑ = ‖u (r • ω) - u ((0 : ℝ) • ω)‖ₑ := by rw [zero_smul, h0, sub_zero]
    _ ≤ _ := enorm_sub_le_lintegral_fderiv_smul hu hω hr

private theorem rpow_neg_div_self {a p : ℝ} (ha : 0 < a) (hp : 0 < p) :
    (a / p) ^ (-p) = (p / a) ^ p := by
  rw [Real.rpow_neg (div_pos ha hp).le, ← Real.inv_rpow (div_pos ha hp).le, inv_div]

private theorem ofReal_pow_mul_ofReal_rpow {r a b : ℝ} (hr : 0 < r) (k : ℕ)
    (h : (k : ℝ) + a = b) :
    ENNReal.ofReal (r ^ k) * ENNReal.ofReal (r ^ a) = ENNReal.ofReal (r ^ b) := by
  rw [← ENNReal.ofReal_mul (pow_nonneg hr.le k), ← Real.rpow_natCast, ← Real.rpow_add hr, h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- The reduction to rays: a bound on every ray, with the radial weights of polar coordinates,
gives Hardy's inequality. -/
private theorem hardy_of_forall_ray [Nontrivial E] {p s C : ℝ} (hp : 0 < p)
    (hu : ContDiff ℝ 1 u)
    (hray : ∀ ω : E, ‖ω‖ = 1 →
      ∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ ^ p *
          ENNReal.ofReal (r ^ (p * (((finrank ℝ E : ℝ) - 1 + s) / p - 1))) ≤
        ENNReal.ofReal C * ∫⁻ r in Ioi 0, ‖fderiv ℝ u (r • ω)‖ₑ ^ p *
          ENNReal.ofReal (r ^ (((finrank ℝ E : ℝ) - 1 + s) / p * p))) :
    ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ ≤
      ENNReal.ofReal C * ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  have hcast : ((finrank ℝ E - 1 : ℕ) : ℝ) = finrank ℝ E - 1 := by
    rw [Nat.cast_sub finrank_pos, Nat.cast_one]
  have hL : Measurable fun x : E ↦ ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) :=
    (hu.continuous.eNorm.measurable.pow_const p).mul
      (measurable_norm.pow_const _).ennreal_ofReal
  have hR : Measurable fun x : E ↦ ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) :=
    ((hu.continuous_fderiv one_ne_zero).eNorm.measurable.pow_const p).mul
      (measurable_norm.pow_const _).ennreal_ofReal
  rw [lintegral_eq_lintegral_toSphere_lintegral_Ioi hL,
    lintegral_eq_lintegral_toSphere_lintegral_Ioi hR,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ω ↦ ?_
  have hω := norm_eq_of_mem_sphere ω
  refine le_of_eq_of_le (setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_)
    ((hray ω hω).trans_eq (congrArg _ (setLIntegral_congr_fun measurableSet_Ioi
      fun r (hr : 0 < r) ↦ ?_)))
  · rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le, mul_left_comm,
      ofReal_pow_mul_ofReal_rpow (b := p * (((finrank ℝ E : ℝ) - 1 + s) / p - 1)) hr _
        (by rw [hcast]; field_simp; ring)]
  · rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le, mul_left_comm,
      ofReal_pow_mul_ofReal_rpow (b := ((finrank ℝ E : ℝ) - 1 + s) / p * p) hr _
        (by rw [hcast]; field_simp)]

/-- **Hardy's inequality with power weights.** Let `E` be a finite-dimensional real normed space
of dimension `n` with an additive Haar measure, `p ≥ 1` and `s` real. For a `C¹` function `u`,
either compactly supported with `p < n + s`, or vanishing at the origin with `p > n + s`,
`∫ ‖u‖^p ‖x‖^(s - p) ≤ (p / |n + s - p|)^p ∫ ‖Du‖^p ‖x‖^s`, as extended integrals. -/
theorem hardy_norm_rpow_weight_le {p s : ℝ} (hp : 1 ≤ p) (hu : ContDiff ℝ 1 u)
    (h : (p < finrank ℝ E + s ∧ HasCompactSupport u) ∨ (finrank ℝ E + s < p ∧ u 0 = 0)) :
    ∫⁻ x, ‖u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ (s - p)) ∂μ ≤
      ENNReal.ofReal ((p / |finrank ℝ E + s - p|) ^ p) *
        ∫⁻ x, ‖fderiv ℝ u x‖ₑ ^ p * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in dimension `0` the left side vanishes
    refine le_of_eq_of_le ((lintegral_congr fun x ↦ ?_).trans lintegral_zero) zero_le
    rw [Subsingleton.elim x 0, norm_zero]
    rcases h with ⟨hps, -⟩ | ⟨-, h0⟩
    · rw [finrank_zero_of_subsingleton, Nat.cast_zero, zero_add] at hps
      rw [Real.zero_rpow (sub_pos.2 hps).ne', ENNReal.ofReal_zero, mul_zero]
    · rw [h0, eNorm_zero, ENNReal.zero_rpow_of_pos hp0, zero_mul]
  have hfm (ω : E) : AEMeasurable (fun t : ℝ ↦ ‖fderiv ℝ u (t • ω)‖ₑ) (volume.restrict (Ioi 0)) :=
    ((hu.continuous_fderiv one_ne_zero).comp (continuous_id.smul continuous_const)).eNorm
      |>.measurable.aemeasurable
  refine hardy_of_forall_ray hp0 hu fun ω hω ↦ ?_
  set ε := ((finrank ℝ E : ℝ) - 1 + s) / p with hε_def
  rcases h with ⟨hps, hc⟩ | ⟨hps, h0⟩
  · have hε : ε - 1 + p⁻¹ = |finrank ℝ E + s - p| / p := by
      rw [abs_of_pos (by linarith), hε_def]
      field_simp
      ring
    have hg : ∀ r, ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) ≤
        (∫⁻ t in Ici r, ‖fderiv ℝ u (t • ω)‖ₑ) ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) :=
      fun r ↦ by gcongr; exact enorm_apply_smul_le_lintegral_Ici hu hc hω r
    have hpos : 1 - p⁻¹ < ε := by
      have : 0 < |finrank ℝ E + s - p| / p := div_pos (abs_pos.2 (by linarith)) hp0
      linarith
    refine (lintegral_mono hg).trans ((hardy_tail_rpow_weight_le hp hpos (hfm ω)).trans_eq ?_)
    rw [hε, rpow_neg_div_self (abs_pos.2 (by linarith)) hp0]
  · have hε : 1 - p⁻¹ - ε = |finrank ℝ E + s - p| / p := by
      rw [abs_of_neg (by linarith), hε_def]
      field_simp
      ring
    have hg : ∀ r ∈ Ioi (0 : ℝ), ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) ≤
        (∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (t • ω)‖ₑ) ^ p * ENNReal.ofReal (r ^ (p * (ε - 1))) :=
      fun r hr ↦ by gcongr; exact enorm_apply_smul_le_lintegral_Ioc hu h0 hω (le_of_lt hr)
    have hpos : ε < 1 - p⁻¹ := by
      have : 0 < |finrank ℝ E + s - p| / p := div_pos (abs_pos.2 (by linarith)) hp0
      linarith
    refine (setLIntegral_mono' measurableSet_Ioi hg).trans
      ((hardy_rpow_weight_le hp hpos (hfm ω)).trans_eq ?_)
    rw [hε, rpow_neg_div_self (abs_pos.2 (by linarith)) hp0]

end TauCeti
