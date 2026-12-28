/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
public import TauCeti.Analysis.SpecialFunctions.ExpIntegral.Ein
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.LaplaceTransform.Elementary
import TauCeti.Analysis.SpecialFunctions.Exp.Decay

/-!
# The Laplace transform of the entire exponential integral

For `Re s > 0` and `Re (s + c) > 0`, the function `t ↦ Ein(ct)` has Laplace transform
`(ln(s + c) − ln s)/s`. Writing `Ein(ct)` as an integral over `u ∈ [0, 1]`, Fubini's theorem reduces
this to the integral of `c/((s + cu) s)`.

## Main results

* `TauCeti.hasLaplace_expIntegralEin_mul`: the Laplace transform of `t ↦ Ein(ct)`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- `δ ≤ Re (s + cu)` for `u ∈ [0, 1]` when `δ` is at most the real parts of `s` and `s + c`. -/
private theorem le_re_add_mul_ofReal {c s : ℂ} {δ u : ℝ} (hδ : δ ≤ s.re) (hδ' : δ ≤ (s + c).re)
    (hu : u ∈ Icc (0 : ℝ) 1) : δ ≤ (s + c * u).re := by
  simpa [mul_comm] using (convex_halfSpace_re_ge δ).add_smul_mem (x := s) (y := c) hδ hδ' hu

/-- `‖e^{−st} (1 − e^{−ctu})/u‖ ≤ ‖c‖ t e^{−δt}` for `t ≥ 0` and `0 < u ≤ 1`, when `δ` is at most
the real parts of `s` and `s + c`. -/
private theorem norm_exp_mul_one_sub_exp_div_le {c s : ℂ} {δ t u : ℝ} (hδ : δ ≤ s.re)
    (hδ' : δ ≤ (s + c).re) (ht : 0 ≤ t) (hu : u ∈ Ioc (0 : ℝ) 1) :
    ‖cexp (-s * t) * ((1 - cexp (-(c * t * u))) / u)‖ ≤ ‖c‖ * (t * Real.exp (-δ * t)) := by
  have hre {w : ℂ} (hw : δ ≤ w.re) : ((δ - w) * t).re ≤ 0 := by
    simpa using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hw) ht
  -- After factoring out `e^{−δt}`, both exponents have nonpositive real part.
  have h := lipschitzOnWith_exp_setOf_re_nonpos.norm_sub_le (hre hδ)
    (hre (le_re_add_mul_ofReal hδ hδ' (Ioc_subset_Icc_self hu)))
  have hsub : (δ - s) * t - (δ - (s + c * u)) * t = c * t * u := by ring
  rw [hsub, NNReal.coe_one, one_mul, norm_mul, norm_mul, norm_real, norm_real,
    Real.norm_of_nonneg ht, Real.norm_of_nonneg hu.1.le] at h
  have heq : cexp (-s * t) * ((1 - cexp (-(c * t * u))) / u) =
      (Real.exp (-δ * t) : ℂ) * (cexp ((δ - s) * t) - cexp ((δ - (s + c * u)) * t)) / u := by
    push_cast
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add,
      show -(δ : ℂ) * t + (δ - s) * t = -s * t by ring,
      show -(δ : ℂ) * t + (δ - (s + c * u)) * t = -s * t + -(c * t * u) by ring, Complex.exp_add]
    ring
  rw [heq, norm_div, norm_mul, norm_real, norm_real, Real.norm_of_nonneg hu.1.le,
    Real.norm_of_nonneg (Real.exp_nonneg _), div_le_iff₀ hu.1]
  calc _ ≤ Real.exp (-δ * t) * (‖c‖ * t * u) := by gcongr
    _ = _ := by ring

/-- The kernel of the double integral for the Laplace transform of `t ↦ Ein(ct)` is integrable on
`(0, ∞) × (0, 1]`. -/
private theorem integrable_exp_mul_one_sub_exp_div {c s : ℂ} (hs : 0 < s.re)
    (hsc : 0 < (s + c).re) :
    Integrable (Function.uncurry fun t u : ℝ ↦ cexp (-s * t) * ((1 - cexp (-(c * t * u))) / u))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have hg : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-min s.re (s + c).re * t)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 1) (by norm_num) one_pos
      (lt_min hs hsc)
  refine ((hg.const_mul ‖c‖).mul_prod (integrable_const (1 : ℝ))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
  rw [mul_one]
  exact norm_exp_mul_one_sub_exp_div_le (min_le_left _ _) (min_le_right _ _) hp.1.le hp.2

/-- If `s` and `s + c` lie in the open right half-plane, so does `s + cu` for `u ∈ [0, 1]`. -/
private theorem re_add_mul_ofReal_pos {c s : ℂ} (hs : 0 < s.re) (hsc : 0 < (s + c).re) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : 0 < (s + c * u).re := by
  simpa [mul_comm] using (convex_halfSpace_re_gt 0).add_smul_mem (x := s) (y := c) hs hsc hu

/-- The inner integral over `t` of the double integral for the Laplace transform of
`t ↦ Ein(ct)`. -/
private theorem integral_exp_mul_one_sub_exp_div {c s : ℂ} (hs : 0 < s.re)
    (hsc : 0 < (s + c).re) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    ∫ t in Ioi (0 : ℝ), cexp (-s * t) * ((1 - cexp (-(c * t * u))) / u) =
      c / (s + c * u) / s := by
  have hu0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.2 hu.1.ne'
  have hsu := re_add_mul_ofReal_pos hs hsc (Ioc_subset_Icc_self hu)
  have h₂ := hasLaplace_cexp_mul (w := -(c * u)) (s := s)
    (by simp only [add_re] at hsu; rw [neg_re]; linarith)
  rw [sub_neg_eq_add] at h₂
  calc _ = (u : ℂ)⁻¹ • (s⁻¹ - (s + c * u)⁻¹) := by
        rw [← (((hasLaplace_one hs).sub h₂).const_smul (u : ℂ)⁻¹).integral_eq]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring_nf
    _ = _ := by
        rw [smul_eq_mul, inv_sub_inv (ne_zero_of_re_pos hs) (ne_zero_of_re_pos hsu)]
        field_simp
        ring

/-- For `Re s > 0` and `Re (s + c) > 0`, the function `t ↦ Ein(ct)` has Laplace transform
`(ln(s + c) − ln s)/s`. -/
theorem hasLaplace_expIntegralEin_mul {c s : ℂ} (hs : 0 < s.re) (hsc : 0 < (s + c).re) :
    HasLaplace (fun t : ℝ ↦ expIntegralEin (c * t)) s ((log (s + c) - log s) / s) := by
  have hF := integrable_exp_mul_one_sub_exp_div hs hsc
  have hinner (t : ℝ) :
      ∫ u in Ioc (0 : ℝ) 1, cexp (-s * t) * ((1 - cexp (-(c * t * u))) / u) =
        cexp (-s * t) • expIntegralEin (c * t) := by
    rw [expIntegralEin_def, smul_eq_mul, ← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le zero_le_one]
  refine .intro (hF.integral_prod_left.congr (.of_forall hinner)) ?_
  simp only [← hinner]
  rw [integral_integral_swap hF,
    setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ integral_exp_mul_one_sub_exp_div hs hsc hu,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hre {u : ℝ} (hu : u ∈ uIcc (0 : ℝ) 1) : 0 < (s + c * u).re :=
    re_add_mul_ofReal_pos hs hsc (by rwa [uIcc_of_le zero_le_one] at hu)
  have hderiv (u : ℝ) (hu : u ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ ↦ log (s + c * u) / s) (c / (s + c * u) / s) u := by
    have h : HasDerivAt (fun u : ℂ ↦ s + c * u) c (u : ℂ) := by
      simpa using ((hasDerivAt_id (u : ℂ)).const_mul c).const_add s
    exact ((h.clog (mem_slitPlane_iff.2 (.inl (hre hu)))).comp_ofReal).div_const s
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (ContinuousOn.intervalIntegrable fun u hu ↦ ?_)]
  · simp [sub_div]
  · have hne := ne_zero_of_re_pos (hre hu)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := exact hne))

end TauCeti
