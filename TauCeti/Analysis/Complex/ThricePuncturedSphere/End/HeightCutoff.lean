/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ThricePuncturedSphere.End.Coordinate
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Cutoffs in the height of an end

Let `q` be an end of the pair of pants `ℂ ∖ {0, 1}`, `ζ_q` its coordinate and `c_q` its center in
the plane. A function `χ (Re ζ_q)` of the height of the end extends over `c_q`, where the height is
infinite, by the value of `χ` at large heights. With a profile `χ` which steps between two
constants, this gives cutoffs on the plane whose transition region is an annulus about `c_q`. Since
the height is `-log |z - c_q| / 2π` up to a constant, the derivative of such a cutoff at `z` is at
most the slope of the profile over `|z - c_q|`, up to a universal constant, so it is small in a
cylindrical metric when the profile has a small slope.

## Main definitions

In the namespace `TauCeti.ThricePuncturedSphere.Puncture`:

* `endHeightCutoff q χ c`: the function `χ (Re ζ_q)`, with the value `c` at `c_q`.

## Main results

* `endHeightCutoff_of_eq`, `endHeightCutoff_of_ne`: the values at the center and off it.
* `endHeightCutoff_eventuallyEq_of_eq`, `endHeightCutoff_eventuallyEq_of_ne`: the local form of the
  cutoff near the center, for a profile which is `c` at large heights, and off it.
* `contDiff_endHeightCutoff`: the cutoff is as regular as its profile.
* `norm_fderiv_endHeightCutoff_mul_norm_sub_le`: the bound on the derivative.
* `ne_and_le_of_mem_tsupport_endHeightCutoff_zero`, `eq_or_le_of_mem_tsupport_endHeightCutoff`: the
  heights at which the support lies.
-/

public section

open Filter Set Function Topology Real

namespace TauCeti.ThricePuncturedSphere.Puncture

variable {q : Puncture}

open Classical in
/-- **A function of the height of an end.** The function `χ (Re ζ_q)` of the longitudinal coordinate
of the end `q`, extended by the value `c` at the center `c_q`. It is as regular as `χ` when `χ = c`
near `∞` (`TauCeti.ThricePuncturedSphere.Puncture.contDiff_endHeightCutoff`). The profile is
arbitrary, so that its slope can be small on a long neck. -/
noncomputable def endHeightCutoff (q : Puncture) (χ : ℝ → ℝ) (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  if Complex.equivRealProdCLM.symm z = q.endCenter then c
  else χ (q.endCoord (Complex.equivRealProdCLM.symm z)).re

variable {χ : ℝ → ℝ} {c : ℝ} {z : ℝ × ℝ}

/-- At the center of the end, the cutoff takes the value `c`. -/
@[simp]
theorem endHeightCutoff_of_eq (hz : Complex.equivRealProdCLM.symm z = q.endCenter) :
    endHeightCutoff q χ c z = c :=
  ite_eq_left hz

/-- Off the center of the end, the cutoff is the profile applied to the height. -/
@[simp]
theorem endHeightCutoff_of_ne (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    endHeightCutoff q χ c z = χ (q.endCoord (Complex.equivRealProdCLM.symm z)).re := by
  rw [endHeightCutoff, ite_eq_right hz]

/-- Off the center of the end, the cutoff is locally the profile applied to the height. -/
theorem endHeightCutoff_eventuallyEq_of_ne
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    endHeightCutoff q χ c =ᶠ[𝓝 z] fun z ↦ χ (q.endCoord (Complex.equivRealProdCLM.symm z)).re := by
  filter_upwards [(isOpen_ne_fun Complex.equivRealProdCLM.symm.continuous
    continuous_const).mem_nhds hz] with w hw
  exact endHeightCutoff_of_ne hw

/-- If the profile is `c` at large heights, the cutoff is `c` near the center of the end. -/
theorem endHeightCutoff_eventuallyEq_of_eq (hχ : ∀ᶠ s in atTop, χ s = c)
    (hz : Complex.equivRealProdCLM.symm z = q.endCenter) :
    endHeightCutoff q χ c =ᶠ[𝓝 z] fun _ ↦ c := by
  have h := eventually_nhdsWithin_iff.1 (q.tendsto_re_endCoord_nhdsNE.eventually hχ)
  rw [← hz] at h
  filter_upwards [Complex.equivRealProdCLM.symm.continuous.continuousAt.eventually h] with w hw
  by_cases hwc : Complex.equivRealProdCLM.symm w = q.endCenter
  · exact endHeightCutoff_of_eq hwc
  · rw [endHeightCutoff_of_ne hwc]
    exact hw (by rw [hz]; exact hwc)

/-- A cutoff in the height takes values in `[-1, 1]` when its profile does. -/
theorem abs_endHeightCutoff_le_one (hχ : ∀ s, |χ s| ≤ 1) (hc : |c| ≤ 1) (z : ℝ × ℝ) :
    |endHeightCutoff q χ c z| ≤ 1 := by
  by_cases hz : Complex.equivRealProdCLM.symm z = q.endCenter
  · rwa [endHeightCutoff_of_eq hz]
  · rw [endHeightCutoff_of_ne hz]
    exact hχ _

/-- A cutoff in the height with a `Cⁿ` profile which is `c` at large heights is `Cⁿ` on the plane.
-/
theorem contDiff_endHeightCutoff {n : WithTop ℕ∞} (hχ : ContDiff ℝ n χ)
    (hc : ∀ᶠ s in atTop, χ s = c) : ContDiff ℝ n (endHeightCutoff q χ c) :=
  contDiff_iff_contDiffAt.2 fun z ↦ by
    by_cases hz : Complex.equivRealProdCLM.symm z = q.endCenter
    · exact contDiffAt_const.congr_of_eventuallyEq (endHeightCutoff_eventuallyEq_of_eq hc hz)
    · exact ((hχ.contDiffAt.comp z ((q.contDiffAt_re_endCoord hz).comp z
        Complex.equivRealProdCLM.symm.contDiff.contDiffAt))).congr_of_eventuallyEq
          (endHeightCutoff_eventuallyEq_of_ne hz)

/-- **The derivative of a cutoff in the height of an end.** For a profile of slope at most `D`, the
derivative at `z` is at most a constant times `D / |z - c_q|`, since the height is
`-log (2 |z - c_q|) / 2π` up to a constant. -/
theorem norm_fderiv_endHeightCutoff_mul_norm_sub_le (hχ : Differentiable ℝ χ)
    {D : ℝ} (hD : ∀ s, |deriv χ s| ≤ D) (z : ℝ × ℝ) :
    ‖fderiv ℝ (endHeightCutoff q χ c) z‖ * ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ≤
      D * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ := by
  have hD₀ : 0 ≤ D := (abs_nonneg _).trans (hD 0)
  by_cases hz : Complex.equivRealProdCLM.symm z = q.endCenter
  · rw [hz, sub_self, norm_zero, mul_zero]
    positivity
  set w := Complex.equivRealProdCLM.symm z
  set L : ℂ →L[ℝ] ℝ := Complex.reCLM ∘L ContinuousLinearMap.mul ℝ ℂ
    (-(2 * π * (w - q.endCenter)))⁻¹
  have hd : HasFDerivAt (endHeightCutoff q χ c)
      ((deriv χ (q.endCoord w).re • L) ∘L (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)) z :=
    HasFDerivAt.congr_of_eventuallyEq
      ((((hχ _).hasDerivAt.comp_hasFDerivAt w (q.hasFDerivAt_re_endCoord hz)).comp z
        Complex.equivRealProdCLM.symm.hasFDerivAt)) (endHeightCutoff_eventuallyEq_of_ne hz)
  have hw : 0 < ‖w - q.endCenter‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
  have hL : ‖L‖ ≤ ‖w - q.endCenter‖⁻¹ := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [Complex.reCLM_norm, one_mul, ContinuousLinearMap.opNorm_mul_apply, norm_inv, norm_neg,
      norm_mul]
    refine inv_anti₀ hw (le_mul_of_one_le_left hw.le ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le]
    linarith [Real.pi_gt_three]
  rw [hd.fderiv]
  calc _ ≤ D * ‖w - q.endCenter‖⁻¹ * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ *
        ‖w - q.endCenter‖ := by
        gcongr
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
        gcongr
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul (hD _) hL (norm_nonneg _) hD₀
    _ = _ := by field_simp

/-- The derivative of a cutoff in the height of an end vanishes at the points near whose height
the profile is constant. -/
theorem fderiv_endHeightCutoff_eq_zero {k : ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter)
    (h : χ =ᶠ[𝓝 (q.endCoord (Complex.equivRealProdCLM.symm z)).re] fun _ ↦ k) :
    fderiv ℝ (endHeightCutoff q χ c) z = 0 := by
  have hc := ((q.contDiffAt_re_endCoord hz (n := 0)).continuousAt.comp
    Complex.equivRealProdCLM.symm.continuous.continuousAt).eventually h
  exact ((endHeightCutoff_eventuallyEq_of_ne hz).trans hc).fderiv_eq.trans (fderiv_const_apply _)

/-- If the profile vanishes above the height `a`, the support of the cutoff with the value `0` at
the center lies at the heights at most `a`. -/
theorem ne_and_le_of_mem_tsupport_endHeightCutoff_zero {a : ℝ} (hχ : ∀ s, a < s → χ s = 0)
    {z : ℝ × ℝ} (hz : z ∈ tsupport (endHeightCutoff q χ 0)) :
    Complex.equivRealProdCLM.symm z ≠ q.endCenter ∧
      (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ a := by
  have hc : Complex.equivRealProdCLM.symm z ≠ q.endCenter := fun h ↦
    notMem_tsupport_iff_eventuallyEq.2 (endHeightCutoff_eventuallyEq_of_eq
      ((eventually_gt_atTop a).mono hχ) h) hz
  refine ⟨hc, not_lt.1 fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [endHeightCutoff_eventuallyEq_of_ne hc, continuousAt_const.eventually_lt
    ((q.contDiffAt_re_endCoord hc (n := 0)).continuousAt.comp
      Complex.equivRealProdCLM.symm.continuous.continuousAt) h] with w hw hw'
  exact hw.trans (hχ _ hw')

/-- If the profile vanishes below the height `a`, the support of the cutoff consists of points at
height at least `a`, and possibly the center of the end. -/
theorem eq_or_le_of_mem_tsupport_endHeightCutoff {a : ℝ} (hχ : ∀ s, s < a → χ s = 0)
    {z : ℝ × ℝ} (hz : z ∈ tsupport (endHeightCutoff q χ c)) :
    Complex.equivRealProdCLM.symm z = q.endCenter ∨
      a ≤ (q.endCoord (Complex.equivRealProdCLM.symm z)).re := by
  by_contra! h
  refine notMem_tsupport_iff_eventuallyEq.2 ?_ hz
  filter_upwards [endHeightCutoff_eventuallyEq_of_ne h.1,
    ((q.contDiffAt_re_endCoord h.1 (n := 0)).continuousAt.comp
      Complex.equivRealProdCLM.symm.continuous.continuousAt).eventually_lt
        continuousAt_const h.2] with w hw hw'
  exact hw.trans (hχ _ hw')

end TauCeti.ThricePuncturedSphere.Puncture
