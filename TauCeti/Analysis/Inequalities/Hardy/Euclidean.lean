/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Calculus.SegmentIncrement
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

* `TauCeti.hardy_fderiv_rpow_weight_le`: Hardy's inequality with power weights.
* `TauCeti.enorm_apply_smul_le_lintegral_Ici`, `TauCeti.enorm_apply_smul_le_lintegral_Ioc`: the
  bounds of a `C¹` function along a ray by the integral of the norm of its derivative.

## Method

In polar coordinates `x = r ω` (`TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi`) the two
sides become integrals over the unit sphere of the radial integrals
`∫₀^∞ g^p r^(n - 1 + s - p) dr` and `∫₀^∞ f^p r^(n - 1 + s) dr`, with `g(r) = ‖u(r ω)‖` and
`f(r) = ‖Du(r ω)‖`. The fundamental theorem of calculus along the ray bounds `g(r)` by
`∫ᵣ^∞ f` in the first case and by `∫₀ʳ f` in the second, and the one-dimensional weighted Hardy
inequalities with `ε = (n - 1 + s)/p` (`TauCeti.hardy_tail_rpow_weight_le` and
`TauCeti.hardy_rpow_weight_le`) bound each ray. In dimension `0` the left side vanishes.

## References

* A. Bazan and W. Neves, *The Hardy and Caffarelli–Kohn–Nirenberg inequalities revisited*,
  arXiv:1007.2005v1, 2010, Theorems 2.1 and 2.2 and Lemma 3.1.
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

/-- Along a unit vector, a compactly supported `C¹` function is bounded by the tail integral of
the norm of its derivative. -/
theorem enorm_apply_smul_le_lintegral_Ici (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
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
theorem enorm_apply_smul_le_lintegral_Ioc (hu : ContDiff ℝ 1 u) (h0 : u 0 = 0)
    (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖u (r • ω)‖ₑ ≤ ∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (t • ω)‖ₑ := by
  calc ‖u (r • ω)‖ₑ = ‖u (r • ω) - u ((0 : ℝ) • ω)‖ₑ := by rw [zero_smul, h0, sub_zero]
    _ ≤ _ := enorm_sub_le_lintegral_fderiv_smul hu hω hr

private theorem ofReal_pow_mul_ofReal_rpow {r a b : ℝ} (hr : 0 < r) (k : ℕ)
    (h : (k : ℝ) + a = b) :
    ENNReal.ofReal (r ^ k) * ENNReal.ofReal (r ^ a) = ENNReal.ofReal (r ^ b) := by
  rw [← ENNReal.ofReal_mul (pow_nonneg hr.le k), ← Real.rpow_natCast, ← Real.rpow_add hr, h]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- The reduction to rays: a bound on every ray, with the radial weights of polar coordinates,
gives Hardy's inequality. -/
private theorem hardy_of_forall_ray [Nontrivial E] {p s C : ℝ} (hu : ContDiff ℝ 1 u)
    (hray : ∀ ω : E, ‖ω‖ = 1 →
      ∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ ^ p * ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + s - p)) ≤
        ENNReal.ofReal C * ∫⁻ r in Ioi 0, ‖fderiv ℝ u (r • ω)‖ₑ ^ p *
          ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + s))) :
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
      ofReal_pow_mul_ofReal_rpow (b := (finrank ℝ E : ℝ) - 1 + s - p) hr _
        (by rw [hcast]; ring)]
  · rw [norm_smul, hω, mul_one, Real.norm_of_nonneg hr.le, mul_left_comm,
      ofReal_pow_mul_ofReal_rpow (b := (finrank ℝ E : ℝ) - 1 + s) hr _ (by rw [hcast])]

/-- **Hardy's inequality with power weights.** Let `E` be a finite-dimensional real normed space
of dimension `n` with an additive Haar measure, `p ≥ 1` and `s` real. For a `C¹` function `u`,
either compactly supported with `p < n + s`, or vanishing at the origin with `p > n + s`,
`∫ ‖u‖^p ‖x‖^(s - p) ≤ (p / |n + s - p|)^p ∫ ‖Du‖^p ‖x‖^s`, as extended integrals. -/
theorem hardy_fderiv_rpow_weight_le {p s : ℝ} (hp : 1 ≤ p) (hu : ContDiff ℝ 1 u)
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
  refine hardy_of_forall_ray hu fun ω hω ↦ ?_
  set ε := ((finrank ℝ E : ℝ) - 1 + s) / p with hε_def
  have he1 : p * (ε - 1) = (finrank ℝ E : ℝ) - 1 + s - p := by
    rw [hε_def]; field_simp
  have he2 : ε * p = (finrank ℝ E : ℝ) - 1 + s := by
    rw [hε_def]; field_simp
  rw [← he1, ← he2]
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
    rw [hε, Real.rpow_neg_eq_inv_rpow, inv_div]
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
    rw [hε, Real.rpow_neg_eq_inv_rpow, inv_div]

end TauCeti
