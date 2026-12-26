/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Homothety
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Plumbing.Pregluing.Metric
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The two charts of the plumbed sphere as cut-off homotheties

The plumbed sphere `ℂ ∖ {c_q, ψ(1), c_r}` of neck length `L` is covered by two pairs of pants: the
receiving one, included by the identity, and the inserted one, included by the plumbing map `ψ`. In
real coordinates the inverse of `ψ` is a homothety `z ↦ b z + d`. This file shows that both charts,
cut off along the neck, are cut-off homotheties for the cylindrical metrics in the sense of
`TauCeti.ConformalSobolev.IsCutHomothety`, with constants which do not depend on the neck length.
Sections and right inverses are transferred along them between the plumbed sphere and the two pairs
of pants.

The cutoffs are functions of the height `Re ζ_q` of the end `q`, extended by a constant over the
center `c_q`, where the height is infinite. Since the metric of the plumbed sphere dominates
`|dz| / |z - c_q|`, the derivative of such a cutoff in this metric is at most the slope of its
profile, up to a universal constant.

## Main definitions

* `TauCeti.Floer.endHeightCutoff q χ c`: the function `χ (Re ζ_q)`, with the value `c` at `c_q`.

## Main results

* `TauCeti.Floer.movingEndsWeight_le_nine_mul_cylindricalWeight`,
  `TauCeti.Floer.movingEndsWeight_le_nine_mul_cylindricalWeight_realChart`: the weight of the
  plumbed sphere is at most nine times the weights pulled back from the receiving pair of pants, at
  the heights at most `L`, and from the inserted one, at the positive heights.
* `TauCeti.Floer.norm_fderiv_endHeightCutoff_le_mul_sqrt_movingEndsWeight`: the derivative of a
  cutoff in the height, in the metric of the plumbed sphere.
* `TauCeti.Floer.isCutHomothety_endHeightCutoff_zero`,
  `TauCeti.Floer.isCutHomothety_endHeightCutoff_one`: the identity and the inverse plumbing map, cut
  off in the height, are cut-off homotheties onto the pair of pants with constants `1` and `3`.
-/

public section

open Filter Set Function Topology Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_apply equivRealProdCLM_symm_realChart)

namespace TauCeti

namespace Floer

variable {q r : Puncture}

/-! ### Cutoffs in the height of an end -/

open Classical in
/-- **A function of the height of an end.** The function `χ (Re ζ_q)` of the longitudinal coordinate
of the end `q`, extended by the value `c` at the center `c_q`. It is as regular as `χ` when `χ = c`
near `∞` (`TauCeti.Floer.contDiff_endHeightCutoff`). In contrast to `TauCeti.Floer.endCutoff`, whose
step has a fixed width, the profile is arbitrary, so that its slope can be small on a long neck. -/
noncomputable def endHeightCutoff (q : Puncture) (χ : ℝ → ℝ) (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  if Complex.equivRealProdCLM.symm z = q.endCenter then c
  else χ (q.endCoord (Complex.equivRealProdCLM.symm z)).re

variable {χ : ℝ → ℝ} {c : ℝ} {z : ℝ × ℝ}

/-- Off the center of the end, the cutoff is the profile applied to the height. -/
theorem endHeightCutoff_of_ne (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    endHeightCutoff q χ c z = χ (q.endCoord (Complex.equivRealProdCLM.symm z)).re := by
  simp [endHeightCutoff, hz]

/-- Off the center of the end, the cutoff is locally the profile applied to the height. -/
private theorem endHeightCutoff_eventuallyEq_of_ne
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
  · simp [endHeightCutoff, hwc]
  · rw [endHeightCutoff_of_ne hwc]
    exact hw (by rw [hz]; exact hwc)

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
theorem tsupport_endHeightCutoff_zero_subset {a : ℝ} (hχ : ∀ s, a < s → χ s = 0) {z : ℝ × ℝ}
    (hz : z ∈ tsupport (endHeightCutoff q χ 0)) :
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

/-! ### The two pieces of the plumbed sphere -/

/-- **The weight of the plumbed sphere on the receiving pair of pants.** At the heights at most `L`
of the end `q`, a point is at least half as far from the new puncture `ψ(1)` as from `c_q`, so the
weight of the plumbed sphere is at most nine times the cylindrical weight of the pair of pants. -/
theorem movingEndsWeight_le_nine_mul_cylindricalWeight (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) {L : ℝ} {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (h : (q.endCoord (Complex.equivRealProdCLM.symm z)).re ≤ L) :
    movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z ≤
      9 * cylindricalWeight z := by
  rw [mem_thricePuncturedSphereReal_iff] at hz
  rw [movingEndsWeight_apply, cylindricalWeight_apply, Fin.sum_univ_three,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set w := Complex.equivRealProdCLM.symm z
  have hd : 0 < ‖w - q.endCenter‖ := norm_pos_iff.2 (sub_ne_zero.2 (ne_endCenter hz q))
  have hψ : ‖w - q.endCenter‖ / 2 ≤ ‖w - q.plumbingMap L 1‖ := by
    have h₁ := (re_endCoord_le_iff hq (ne_endCenter hz q)).1 h
    have h₂ := norm_sub_norm_le (w - q.endCenter) (q.plumbingMap L 1 - q.endCenter)
    rw [sub_sub_sub_cancel_right, plumbingMap_one_sub_endCenter, norm_plumbingFactor_of_ne_inf hq]
      at h₂
    linarith
  have hψ' : (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹ ≤ 4 * (‖w - q.endCenter‖ ^ 2)⁻¹ := by
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hψ 2)).trans_eq ?_
    field_simp
    norm_num
  have h₀ : (1 + ‖w‖ ^ 2)⁻¹ ≤ (‖w‖ ^ 2)⁻¹ :=
    inv_anti₀ (pow_pos (norm_pos_iff.2 hz.1) 2) (by linarith)
  have hp₀ : 0 ≤ (‖w‖ ^ 2)⁻¹ := by positivity
  have hp₁ : 0 ≤ (‖w - 1‖ ^ 2)⁻¹ := by positivity
  rcases eq_zero_and_eq_one_or_eq_one_and_eq_zero hq hrq hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [endCenter_zero, endCenter_one, sub_zero] at hψ' ⊢ <;> linarith

/-- **The weight of the plumbed sphere on the inserted pair of pants.** At the positive heights of
the end `q`, the weight of the plumbed sphere is at most nine times the pull-back of the cylindrical
weight of the pair of pants along the inverse plumbing map. -/
theorem movingEndsWeight_le_nine_mul_cylindricalWeight_realChart (hq : q ≠ inf) (hrq : r ≠ q)
    (hr : r ≠ inf) {L : ℝ} {z : ℝ × ℝ} (h : 0 < (q.endCoord (Complex.equivRealProdCLM.symm z)).re) :
    ‖q.plumbingFactor L‖ ^ 2 *
        movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z ≤
      9 * cylindricalWeight (realChart (fun w ↦ (w - q.endCenter) / q.plumbingFactor L) z) := by
  rw [cylindricalWeight_apply, equivRealProdCLM_symm_realChart, movingEndsWeight_apply,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set w := Complex.equivRealProdCLM.symm z
  set f := q.plumbingFactor L
  have hf : f ≠ 0 := q.plumbingFactor_ne_zero L
  have hd : 0 < ‖w - q.endCenter‖ :=
    norm_pos_iff.2 (sub_ne_zero.2 (q.ne_endCenter_of_re_endCoord_ne_zero h.ne'))
  have h1 : (w - q.endCenter) / f - 1 = (w - q.plumbingMap L 1) / f := by
    rw [plumbingMap_apply, mul_one, sub_add_eq_sub_sub, sub_div _ (q.plumbingFactor L), div_self hf]
  rw [h1]
  simp only [Complex.normSq_eq_norm_sq, norm_div, div_pow, inv_div]
  -- The point is at distance at most `1 / 2` from `c_q`, hence at least `1 / 2` from `c_r`.
  have hd' : ‖w - q.endCenter‖ ≤ 1 / 2 :=
    not_lt.1 fun h' ↦ h.not_ge (re_endCoord_nonpos_of_le_norm_sub_endCenter hq h'.le)
  have hr' := one_sub_norm_sub_endCenter_le hq hr hrq w
  have h₂ : (‖w - r.endCenter‖ ^ 2)⁻¹ ≤ (‖w - q.endCenter‖ ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le (by linarith) 2)
  have h₃ : (1 + ‖w‖ ^ 2)⁻¹ ≤ (‖w - q.endCenter‖ ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ‖w‖])
  have hp : 0 ≤ (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹ := by positivity
  have hp' : 0 ≤ (‖w - q.endCenter‖ ^ 2)⁻¹ := by positivity
  calc _ ≤ ‖f‖ ^ 2 * (9 * ((‖w - q.endCenter‖ ^ 2)⁻¹ + (‖w - q.plumbingMap L 1‖ ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ = _ := by ring

/-- **The derivative of a cutoff in the height, in the metric of the plumbed sphere.** It is at most
the slope `D` of the profile times a constant independent of the neck length. -/
theorem norm_fderiv_endHeightCutoff_le_mul_sqrt_movingEndsWeight (hχ : Differentiable ℝ χ)
    {D : ℝ} (hD : ∀ s, |deriv χ s| ≤ D) (L : ℝ) (r : Puncture)
    (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ‖fderiv ℝ (endHeightCutoff q χ c) z‖ ≤
      D * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ *
        √(movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter] z) := by
  have hρ := Real.sqrt_pos.2 (movingEndsWeight_pos ![q.endCenter, q.plumbingMap L 1, r.endCenter] z)
  have h := inv_sqrt_movingEndsWeight_le_norm_sub (c := ![q.endCenter, q.plumbingMap L 1,
    r.endCenter]) 0 (z := z) (by simpa using hz)
  simp only [Matrix.cons_val_zero] at h
  rw [← div_le_iff₀ hρ, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
    (norm_fderiv_endHeightCutoff_mul_norm_sub_le hχ hD z)

/-- A cutoff in the height takes values in `[-1, 1]` when its profile does. -/
private theorem abs_endHeightCutoff_le_one (hχ : ∀ s, |χ s| ≤ 1) (hc : |c| ≤ 1) (z : ℝ × ℝ) :
    |endHeightCutoff q χ c z| ≤ 1 := by
  rw [endHeightCutoff]
  split_ifs
  exacts [hc, hχ _]

/-- **The receiving chart of the plumbed sphere, cut off.** Let the profile `χ` take values in
`[-1, 1]`, vanish above a height `a ≤ L` and have a small slope. Then the identity, cut off by `χ`
in the height of the end `q`, is a cut-off homothety from the plumbed sphere of neck length `L` onto
the pair of pants, with constants `1` and `3`. -/
theorem isCutHomothety_endHeightCutoff_zero (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf)
    {L a : ℝ} (ha : a ≤ L) (hχ : ContDiff ℝ 2 χ) (hχ₁ : ∀ s, |χ s| ≤ 1)
    (hχ₀ : ∀ s, a < s → χ s = 0) {D : ℝ} (hD : ∀ s, |deriv χ s| ≤ D)
    (hD₁ : D * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ ≤ 1) :
    ConformalSobolev.IsCutHomothety {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap L 1, r.endCenter] i}
      (movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter]) thricePuncturedSphereReal
      cylindricalWeight 1 0 (endHeightCutoff q χ 0) 1 3 := by
  have hU := setOf_forall_ne_endCenter_plumbingMap_endCenter hq hrq hr L
  rw [plumbedCenters_def] at hU
  have hc : ∀ᶠ s in atTop, χ s = 0 := (eventually_gt_atTop a).mono hχ₀
  have hS (z : ℝ × ℝ) (hz : ∀ i, Complex.equivRealProdCLM.symm z ≠
      ![q.endCenter, q.plumbingMap L 1, r.endCenter] i) : z ∈ thricePuncturedSphereReal :=
    mem_thricePuncturedSphereReal_iff.2 (hU.subset hz).1
  refine ⟨isWeight_movingEndsWeight _, isWeight_cylindricalWeight, one_ne_zero,
    contDiff_endHeightCutoff hχ hc, fun z _ ↦ abs_endHeightCutoff_le_one hχ₁ (by simp) z,
    fun z hz ↦ ?_, fun z hz ↦ ?_, by norm_num, fun z hz ↦ ?_, fun z _ ↦ ?_⟩
  · exact (norm_fderiv_endHeightCutoff_le_mul_sqrt_movingEndsWeight
      (hχ.differentiable two_ne_zero) hD L r z (by simpa using hz 0)).trans
        (mul_le_mul_of_nonneg_right hD₁ (Real.sqrt_nonneg _))
  · -- The point `ψ(1)` lies beyond the height `L`.
    obtain ⟨-, h₂⟩ := tsupport_endHeightCutoff_zero_subset hχ₀ hz
    rw [one_smul, add_zero, hU, mem_thricePuncturedSphereReal_iff]
    refine ⟨fun h ↦ ⟨h, fun h' ↦ ?_⟩, fun h ↦ h.1⟩
    rw [h', re_endCoord_plumbingMap q L one_ne_zero] at h₂
    linarith [re_endCoord_inf_one_pos]
  · rw [one_smul, add_zero]
    have := cylindricalWeight_le_movingEndsWeight_plumbingMap hq hrq hr L z
    have := movingEndsWeight_le_nine_mul_cylindricalWeight hq hrq hr (hS z hz.1)
      ((tsupport_endHeightCutoff_zero_subset hχ₀ hz.2).2.trans ha)
    linarith
  · rw [one_smul, add_zero]
    have := cylindricalWeight_le_movingEndsWeight_plumbingMap hq hrq hr L z
    linarith [cylindricalWeight_nonneg z]

/-- **The inserted chart of the plumbed sphere, cut off.** Let the profile `χ` take values in
`[-1, 1]`, vanish below a height `a > 0`, be `1` at large heights and have a small slope. Then the
inverse plumbing map of neck length `L`, cut off by `χ` in the height of the end `q`, is a cut-off
homothety from the plumbed sphere onto the pair of pants, with constants `1` and `3`. -/
theorem isCutHomothety_endHeightCutoff_one (hq : q ≠ inf) (hrq : r ≠ q) (hr : r ≠ inf)
    {L a : ℝ} (ha : 0 < a) (hχ : ContDiff ℝ 2 χ) (hχ₁ : ∀ s, |χ s| ≤ 1)
    (hχ₀ : ∀ s, s < a → χ s = 0) (hc : ∀ᶠ s in atTop, χ s = 1) {D : ℝ}
    (hD : ∀ s, |deriv χ s| ≤ D)
    (hD₁ : D * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ ≤ 1) :
    ConformalSobolev.IsCutHomothety {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠
        ![q.endCenter, q.plumbingMap L 1, r.endCenter] i}
      (movingEndsWeight ![q.endCenter, q.plumbingMap L 1, r.endCenter]) thricePuncturedSphereReal
      cylindricalWeight (q.plumbingFactor L).re⁻¹
      (-((q.plumbingFactor L).re⁻¹ • Complex.equivRealProdCLM q.endCenter))
      (endHeightCutoff q χ 1) 1 3 := by
  have hf : 0 < ‖q.plumbingFactor L‖ ^ 2 := pow_pos (norm_pos_iff.2 (q.plumbingFactor_ne_zero L)) 2
  have hb : (q.plumbingFactor L).re⁻¹ ^ 2 = (‖q.plumbingFactor L‖ ^ 2)⁻¹ := by
    rw [← abs_re_plumbingFactor, sq_abs, inv_pow]
  refine ⟨isWeight_movingEndsWeight _, isWeight_cylindricalWeight,
    inv_ne_zero (q.re_plumbingFactor_ne_zero L), contDiff_endHeightCutoff hχ hc,
    fun z _ ↦ abs_endHeightCutoff_le_one hχ₁ (by simp) z, fun z hz ↦ ?_, fun z hz ↦ ?_,
    by norm_num, fun z hz ↦ ?_, fun z _ ↦ ?_⟩
  · exact (norm_fderiv_endHeightCutoff_le_mul_sqrt_movingEndsWeight
      (hχ.differentiable two_ne_zero) hD L r z (by simpa using hz 0)).trans
        (mul_le_mul_of_nonneg_right hD₁ (Real.sqrt_nonneg _))
  · -- The other input `c_r` lies below the height `0`.
    have h := eq_or_le_of_mem_tsupport_endHeightCutoff hχ₀ hz
    have hrz : Complex.equivRealProdCLM.symm z ≠ r.endCenter := fun h' ↦ by
      rw [h'] at h
      have hn := norm_endCenter_sub_endCenter hr hq hrq.symm
      rcases h with h | h
      · rw [h, sub_self, norm_zero] at hn
        exact zero_ne_one hn
      · linarith [re_endCoord_nonpos_of_le_norm_sub_endCenter hq (w := r.endCenter)
          (by rw [hn]; norm_num)]
    rw [inv_re_plumbingFactor_smul_add, mem_thricePuncturedSphereReal_iff,
      equivRealProdCLM_symm_realChart, Ne, Ne, sub_endCenter_div_plumbingFactor_eq_one_iff,
      div_eq_zero_iff, sub_eq_zero]
    simp [Fin.forall_fin_succ, q.plumbingFactor_ne_zero L, hrz]
  · rw [inv_re_plumbingFactor_smul_add, hb, mul_left_comm, ← div_eq_inv_mul, le_div_iff₀ hf,
      mul_comm]
    have h : 0 < (q.endCoord (Complex.equivRealProdCLM.symm z)).re :=
      ha.trans_le ((eq_or_le_of_mem_tsupport_endHeightCutoff hχ₀ hz.2).resolve_left
        (by simpa using hz.1 0))
    linarith [movingEndsWeight_le_nine_mul_cylindricalWeight_realChart (L := L) hq hrq hr h]
  · rw [inv_re_plumbingFactor_smul_add, hb, ← div_eq_inv_mul, div_le_iff₀ hf]
    have h := cylindricalWeight_realChart_sub_endCenter_div_le_mul_movingEndsWeight q L r z
    have h₀ := mul_nonneg hf.le (movingEndsWeight_nonneg
      ![q.endCenter, q.plumbingMap L 1, r.endCenter] z)
    linarith

end Floer

end TauCeti
