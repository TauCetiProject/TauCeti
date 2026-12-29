/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Analysis.Calculus.FDeriv.Norm
import TauCeti.Analysis.Inequalities.Hardy.Reverse
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Equality in Hardy's inequality at the exponent one

Let `E` be a finite-dimensional real normed space of dimension `n` with an additive Haar measure.
At `p = 1` Hardy's inequality with power weights (`TauCeti.hardy_fderiv_rpow_weight_le`) reads

`∫ ‖u‖ ‖x‖^(s - 1) ≤ |n + s - 1|⁻¹ ∫ ‖Du‖ ‖x‖^s`.

This file shows that it is an equality for functions that are monotone in the norm: for compactly
supported `u` nonincreasing in `‖x‖` when `n + s > 1`, and for `u` nondecreasing in `‖x‖` with
`u 0 = 0` when `n + s < 1`. So the constant is attained at `p = 1`, and the strict inequality
`TauCeti.hardy_fderiv_rpow_weight_lt` fails without its hypothesis `p > 1`.

## Main results

* `TauCeti.hardy_fderiv_rpow_weight_one_eq_of_antitone_norm`: equality for compactly supported
  functions that are nonincreasing in the norm.
* `TauCeti.hardy_fderiv_rpow_weight_one_eq_of_monotone_norm`: equality for functions that vanish at
  the origin and are nondecreasing in the norm.

## Method

Since `u` is monotone in the norm, `‖Du‖` is up to sign the radial derivative of `u`
(`TauCeti.norm_fderiv_eq_neg_fderiv_of_antitone_norm`). So on the ray through a unit vector `ω`
the bound of `‖u(r ω)‖` by an integral of `‖Du(t ω)‖` over `[r, ∞)`, respectively `(0, r]`, is an
equality. The one-dimensional weighted Hardy inequalities are equalities at `p = 1`
(`TauCeti.hardy_tail_rpow_weight_one_eq`, `TauCeti.hardy_rpow_weight_one_eq`), and integration in
polar coordinates gives the result.
-/

public section

noncomputable section

open MeasureTheory Set Metric Module Filter
open scoped ENNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}

/-- The radial derivative of a `C¹` function along the ray through `ω`. -/
private theorem hasDerivAt_comp_smul (hu : ContDiff ℝ 1 u) (ω : E) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ u (t • ω)) (fderiv ℝ u (t • ω) ω) t := by
  simpa [Function.comp_def] using
    (hu.differentiable one_ne_zero (t • ω)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const ω)

private theorem inv_norm_smul_smul {ω : E} (hω : ‖ω‖ = 1) {t : ℝ} (ht : 0 < t) :
    ‖t • ω‖⁻¹ • t • ω = ω := by
  rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ht.le, inv_smul_smul₀ ht.ne']

/-- On a ray, a compactly supported `C¹` function that is nonincreasing in the norm is the tail
integral of the norm of its derivative. -/
private theorem enorm_apply_smul_eq_lintegral_Ici (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    (hanti : ∀ x y, ‖x‖ ≤ ‖y‖ → u y ≤ u x) {ω : E} (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 < r) :
    ‖u (r • ω)‖ₑ = ∫⁻ t in Ici r, ‖fderiv ℝ u (t • ω)‖ₑ := by
  have hnorm {t : ℝ} (ht : t ∈ Ioi r) : ‖fderiv ℝ u (t • ω)‖ = -fderiv ℝ u (t • ω) ω := by
    rw [norm_fderiv_eq_neg_fderiv_of_antitone_norm hanti,
      inv_norm_smul_smul hω (hr.trans ht)]
  have hneg (t : ℝ) (ht : t ∈ Ioi r) : fderiv ℝ u (t • ω) ω ≤ 0 :=
    neg_nonneg.1 ((norm_nonneg _).trans_eq (hnorm ht))
  have hlim : Tendsto (fun t : ℝ ↦ u (t • ω)) atTop (𝓝 0) := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (max R 0)] with t ht
    refine (image_eq_zero_of_notMem_tsupport fun hm ↦ ?_).symm
    have h := mem_closedBall_zero_iff.1 (hR hm)
    rw [norm_smul, hω, mul_one, Real.norm_of_nonneg ((le_max_right _ _).trans ht.le)] at h
    exact h.not_gt ((le_max_left _ _).trans_lt ht)
  have hderiv (t : ℝ) (_ : t ∈ Ici r) := hasDerivAt_comp_smul hu ω t
  have hint := integrableOn_Ioi_deriv_of_nonpos' hderiv hneg hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonpos' hderiv hneg hlim
  have hu0 : 0 ≤ u (r • ω) := by
    linarith [setIntegral_nonpos (μ := volume) measurableSet_Ioi hneg]
  rw [← restrict_Ioi_eq_restrict_Ici, setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [← ofReal_norm, hnorm ht],
    ← ofReal_integral_eq_lintegral_ofReal (f := fun t ↦ -fderiv ℝ u (t • ω) ω) hint.neg
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ neg_nonneg.2 (hneg t ht)),
    integral_neg, hval, zero_sub, neg_neg, Real.eNorm_of_nonneg hu0]

/-- On a ray, a `C¹` function that vanishes at the origin and is nondecreasing in the norm is the
integral from the origin of the norm of its derivative. -/
private theorem enorm_apply_smul_eq_lintegral_Ioc (hu : ContDiff ℝ 1 u) (h0 : u 0 = 0)
    (hmono : ∀ x y, ‖x‖ ≤ ‖y‖ → u x ≤ u y) {ω : E} (hω : ‖ω‖ = 1) {r : ℝ} (hr : 0 < r) :
    ‖u (r • ω)‖ₑ = ∫⁻ t in Ioc 0 r, ‖fderiv ℝ u (t • ω)‖ₑ := by
  have hnorm {t : ℝ} (ht : t ∈ Ioc 0 r) : ‖fderiv ℝ u (t • ω)‖ = fderiv ℝ u (t • ω) ω := by
    rw [norm_fderiv_eq_fderiv_of_monotone_norm hmono, inv_norm_smul_smul hω ht.1]
  have hcont : Continuous fun t : ℝ ↦ fderiv ℝ u (t • ω) ω :=
    ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ hasDerivAt_comp_smul hu ω t) (hcont.intervalIntegrable 0 r)
  rw [intervalIntegral.integral_of_le hr.le, zero_smul, h0, sub_zero] at hval
  rw [setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by rw [← ofReal_norm, hnorm ht],
    ← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Ioc)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ (norm_nonneg _).trans_eq (hnorm ht)),
    hval, Real.eNorm_of_nonneg (h0.symm.trans_le (hmono _ _ (by simp)))]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [μ.IsAddHaarMeasure]

/-- An equality between the weighted integrals of `‖u‖` and `‖Du‖` on every ray from the origin
integrates to an equality on the space. -/
private theorem lintegral_enorm_mul_eq_of_ray [Nontrivial E] (hu : ContDiff ℝ 1 u) {s : ℝ}
    {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ ω : E, ‖ω‖ = 1 →
      ∫⁻ r in Ioi 0, ‖u (r • ω)‖ₑ * ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + (s - 1))) =
        C * ∫⁻ r in Ioi 0, ‖fderiv ℝ u (r • ω)‖ₑ *
          ENNReal.ofReal (r ^ ((finrank ℝ E : ℝ) - 1 + s))) :
    ∫⁻ x, ‖u x‖ₑ * ENNReal.ofReal (‖x‖ ^ (s - 1)) ∂μ =
      C * ∫⁻ x, ‖fderiv ℝ u x‖ₑ * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  rw [lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi
      hu.continuous.eNorm.measurable,
    lintegral_mul_ofReal_norm_rpow_eq_lintegral_toSphere_lintegral_Ioi
      (hu.continuous_fderiv one_ne_zero).eNorm.measurable, ← lintegral_const_mul' _ _ hC]
  exact lintegral_congr fun ω ↦ h ω (norm_eq_of_mem_sphere ω)

/-- **Equality in Hardy's inequality at `p = 1`, for functions nonincreasing in the norm.** Let `E`
be a finite-dimensional real normed space of dimension `n` with an additive Haar measure, and
`n + s > 1`. For a compactly supported real `C¹` function `u` such that `u y ≤ u x` whenever
`‖x‖ ≤ ‖y‖`, `∫ ‖u‖ ‖x‖^(s - 1) = (n + s - 1)⁻¹ ∫ ‖Du‖ ‖x‖^s`, as extended integrals. -/
theorem hardy_fderiv_rpow_weight_one_eq_of_antitone_norm {s : ℝ} (hs : 1 < finrank ℝ E + s)
    (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) (hanti : ∀ x y, ‖x‖ ≤ ‖y‖ → u y ≤ u x) :
    ∫⁻ x, ‖u x‖ₑ * ENNReal.ofReal (‖x‖ ^ (s - 1)) ∂μ =
      ENNReal.ofReal (finrank ℝ E + s - 1)⁻¹ *
        ∫⁻ x, ‖fderiv ℝ u x‖ₑ * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in dimension `0` both sides vanish
    rw [finrank_zero_of_subsingleton, Nat.cast_zero, zero_add] at hs
    have h1 (x : E) : ‖x‖ ^ (s - 1) = 0 := by
      rw [Subsingleton.elim x 0, norm_zero, Real.zero_rpow (sub_pos.2 hs).ne']
    have h2 (x : E) : ‖x‖ ^ s = 0 := by
      rw [Subsingleton.elim x 0, norm_zero, Real.zero_rpow (one_pos.trans hs).ne']
    simp [h1, h2]
  refine lintegral_enorm_mul_eq_of_ray hu ENNReal.ofReal_ne_top fun ω hω ↦ ?_
  have hfm : Measurable fun t : ℝ ↦ ‖fderiv ℝ u (t • ω)‖ₑ :=
    ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).eNorm.measurable
  rw [setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
      rw [enorm_apply_smul_eq_lintegral_Ici hu hc hanti hω hr, ← add_sub_assoc],
    hardy_tail_rpow_weight_one_eq (by linarith) hfm.aemeasurable, sub_add_eq_add_sub]

/-- **Equality in Hardy's inequality at `p = 1`, for functions nondecreasing in the norm.** Let `E`
be a finite-dimensional real normed space of dimension `n` with an additive Haar measure, and
`n + s < 1`. For a real `C¹` function `u` with `u 0 = 0` and `u x ≤ u y` whenever `‖x‖ ≤ ‖y‖`,
`∫ ‖u‖ ‖x‖^(s - 1) = (1 - n - s)⁻¹ ∫ ‖Du‖ ‖x‖^s`, as extended integrals. -/
theorem hardy_fderiv_rpow_weight_one_eq_of_monotone_norm {s : ℝ} (hs : finrank ℝ E + s < 1)
    (hu : ContDiff ℝ 1 u) (h0 : u 0 = 0) (hmono : ∀ x y, ‖x‖ ≤ ‖y‖ → u x ≤ u y) :
    ∫⁻ x, ‖u x‖ₑ * ENNReal.ofReal (‖x‖ ^ (s - 1)) ∂μ =
      ENNReal.ofReal (1 - finrank ℝ E - s)⁻¹ *
        ∫⁻ x, ‖fderiv ℝ u x‖ₑ * ENNReal.ofReal (‖x‖ ^ s) ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- in dimension `0` the function vanishes
    obtain rfl : u = 0 := funext fun x ↦ by rw [Subsingleton.elim x 0, h0, Pi.zero_apply]
    simp
  refine lintegral_enorm_mul_eq_of_ray hu ENNReal.ofReal_ne_top fun ω hω ↦ ?_
  have hfm : Measurable fun t : ℝ ↦ ‖fderiv ℝ u (t • ω)‖ₑ :=
    ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).eNorm.measurable
  rw [setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
      rw [enorm_apply_smul_eq_lintegral_Ioc hu h0 hmono hω hr, ← add_sub_assoc],
    hardy_rpow_weight_one_eq (by linarith) hfm.aemeasurable]
  congr 3
  ring

end TauCeti
