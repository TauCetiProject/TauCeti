/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Boundary.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Complex.UpperHalfPlane.Hardy.Multiplier
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Function

/-!
# The Cauchy formula for `H²(ℂ₊)`

For `f ∈ L²(ℝ)` and `w ∉ ℝ`, the Cauchy integral `∫ f(x) / (x - w) dx` converges absolutely, since
`x ↦ 1 / (x - w)` lies in `L²(ℝ)` with `∫ dx / |x - w|² = π / |Im w|`
(`TauCeti.integral_norm_inv_ofReal_sub_sq`); it is holomorphic in `w` off the real axis and
bounded by `√(π / |Im w|) ‖f‖₂`. The Poisson kernel splits as
`P(z, x) = (1 / (2πi)) (1 / (x - z) - 1 / (x - conj z))`
(`TauCeti.ofReal_upperHalfPlanePoissonKernel`), so the Poisson integral `P[f]` is the difference
of two Cauchy integrals
(`TauCeti.upperHalfPlanePoissonIntegralFun_eq_integral_div_ofReal_sub_sub_integral_conj`).

If `P[f]` is holomorphic on the upper half-plane, the Cauchy integral `K(w)` of `f` is holomorphic
on the lower half-plane and `w ↦ K(conj w)` is holomorphic on the upper half-plane. Its derivative
therefore vanishes (`DifferentiableAt.deriv_eq_zero_of_differentiableAt_comp_conj`), so `K` is
constant on the lower half-plane, and the bound
`|K(w)| ≤ √(π / |Im w|) ‖f‖₂` makes the constant zero. This gives the Cauchy formula
`F(z) = (1 / (2πi)) ∫ F*(x) / (x - z) dx` with `∫ F*(x) / (x - conj z) dx = 0` for `F ∈ H²(ℂ₊)`
with boundary function `F*`, and hence the point bound `|F(z)|² ≤ ‖F‖² / (4π Im z)`.

For `a` in the lower half-plane the Cauchy kernel `z ↦ 1 / (z - a)` is itself in `H²(ℂ₊)`, so a
holomorphic function on `ℂ₊` that is `O(1 / |z - a|)` is in `H²(ℂ₊)`.

## Main results

* `TauCeti.memUpperHalfPlaneHardy_two_inv_sub`: the Cauchy kernel `z ↦ 1 / (z - w)` is in `H²(ℂ₊)`
  for `w` in the lower half-plane.
* `TauCeti.norm_integral_div_ofReal_sub_le`: `|∫ f(x) / (x - w) dx| ≤ √(π / |Im w|) ‖f‖₂`.
* `TauCeti.differentiableOn_integral_div_ofReal_sub`: the Cauchy integral of `f ∈ L²` is
  holomorphic off the real axis.
* `TauCeti.integral_div_ofReal_sub_eq_zero`: if `P[f]` is holomorphic on `ℂ₊`, then
  `∫ f(x) / (x - w) dx = 0` for every `w` in the lower half-plane.
* `TauCeti.MemUpperHalfPlaneHardy.eq_integral_div_ofReal_sub`,
  `TauCeti.MemUpperHalfPlaneHardy.integral_div_ofReal_sub_conj_eq_zero`: the Cauchy formula
  for `H²(ℂ₊)`.
* `TauCeti.MemUpperHalfPlaneHardy.norm_sq_le`: `|F(z)|² ≤ ‖F‖² / (4π Im z)` for `F ∈ H²(ℂ₊)`.
* `TauCeti.MemUpperHalfPlaneHardy.of_norm_mul_sub_le`: a holomorphic function on `ℂ₊` that is
  `O(1 / |z - a|)`, for some `a` in the lower half-plane, is in `H²(ℂ₊)`.

## References

* J. B. Garnett, *Bounded Analytic Functions*, revised 1st ed., Springer (2007), Chapter II.
-/

public section

open Complex ComplexConjugate Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace TauCeti

open _root_.UpperHalfPlane (upperHalfPlaneSet)

variable {f : ℝ → ℂ} {F : ℂ → ℂ} {w z : ℂ}

/-! ### The Cauchy kernel -/

/-- **The Cauchy kernel is in `H²(ℂ₊)`**: for `w` in the lower half-plane, `z ↦ 1 / (z - w)` is
square integrable on horizontal lines, uniformly in the height. -/
theorem memUpperHalfPlaneHardy_two_inv_sub (hw : w.im < 0) :
    MemUpperHalfPlaneHardy 2 fun z ↦ (z - w)⁻¹ := by
  refine .of_eLpNorm_le (C := ENNReal.ofReal √(π / |w.im|)) (fun z (hz : 0 < z.im) ↦ ?_)
    ENNReal.ofReal_lt_top fun y hy ↦ ?_
  · have hzw : z - w ≠ 0 := sub_ne_zero.2 fun h ↦ (hw.trans hz).ne (congrArg im h).symm
    exact ((differentiableAt_id.sub_const w).inv hzw).differentiableWithinAt
  · have him : (w - y * I).im = w.im - y := by simp
    have h := eLpNorm_inv_ofReal_sub (w := w - y * I) (by rw [him]; linarith)
    simp_rw [sub_sub_eq_add_sub] at h
    rw [h, him, abs_of_neg hw, abs_of_neg (by linarith)]
    gcongr
    · exact neg_pos.2 hw
    · exact sub_le_self _ hy.le

/-- The function `z ↦ 1 / (z + i)` is in `H²(ℂ₊)`. -/
theorem memUpperHalfPlaneHardy_two_inv_add_I : MemUpperHalfPlaneHardy 2 fun z ↦ (z + I)⁻¹ := by
  simpa using memUpperHalfPlaneHardy_two_inv_sub (w := -I) (by simp)

/-! ### Cauchy integrals of square-integrable functions -/

/-- **The Cauchy integral bound**: for `f ∈ L²(ℝ)` and `w` off the real axis,
`|∫ f(x) / (x - w) dx| ≤ √(π / |Im w|) ‖f‖₂`. -/
theorem norm_integral_div_ofReal_sub_le (hw : w.im ≠ 0) (hf : MemLp f 2 volume) :
    ‖∫ x : ℝ, f x / ((x : ℂ) - w)‖ ≤ √(π / |w.im|) * (eLpNorm f 2 volume).toReal := by
  -- Hölder's inequality is stated for the product of the kernel with `f`.
  rw [show (fun x : ℝ ↦ f x / ((x : ℂ) - w)) = fun x : ℝ ↦ ((x : ℂ) - w)⁻¹ * f x from
    funext fun _ ↦ div_eq_inv_mul _ _]
  have hk := memLp_inv_ofReal_sub hw
  have hH : eLpNorm (fun x : ℝ ↦ ((x : ℂ) - w)⁻¹ * f x) 1 volume ≤
      ENNReal.ofReal √(π / |w.im|) * eLpNorm f 2 volume := by
    rw [← eLpNorm_inv_ofReal_sub hw]
    exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) hk.aestronglyMeasurable
      hf.aestronglyMeasurable
  calc ‖∫ x : ℝ, ((x : ℂ) - w)⁻¹ * f x‖
      ≤ (eLpNorm (fun x : ℝ ↦ ((x : ℂ) - w)⁻¹ * f x) 1 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x : ℝ ↦ ((x : ℂ) - w)⁻¹ * f x)
          (hk.aestronglyMeasurable.mul hf.aestronglyMeasurable)]
        exact (norm_integral_le_lintegral_norm _).trans_eq (by simp_rw [ofReal_norm])
    _ ≤ (ENNReal.ofReal √(π / |w.im|) * eLpNorm f 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top) hH
    _ = √(π / |w.im|) * (eLpNorm f 2 volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- Near a point `w₀` off the real axis, `|x - w₀| ≤ 2 |x - w|` for `|w - w₀| < |Im w₀| / 2`. -/
private theorem norm_ofReal_sub_le_two_mul {w₀ : ℂ} (hw : w ∈ ball w₀ (|w₀.im| / 2)) (x : ℝ) :
    ‖(x : ℂ) - w₀‖ ≤ 2 * ‖(x : ℂ) - w‖ := by
  rw [mem_ball, dist_eq_norm] at hw
  have him : |w₀.im| / 2 ≤ ‖(x : ℂ) - w‖ := by
    have h1 : |w₀.im - w.im| ≤ ‖w - w₀‖ := by
      simpa [abs_sub_comm] using abs_im_le_norm (w - w₀)
    have h2 : |w.im| ≤ ‖(x : ℂ) - w‖ := by simpa using abs_im_le_norm ((x : ℂ) - w)
    have h3 : |w₀.im| ≤ |w₀.im - w.im| + |w.im| := by
      simpa using abs_add_le (w₀.im - w.im) w.im
    linarith
  calc ‖(x : ℂ) - w₀‖ = ‖((x : ℂ) - w) + (w - w₀)‖ := by ring_nf
    _ ≤ ‖(x : ℂ) - w‖ + ‖w - w₀‖ := norm_add_le _ _
    _ ≤ 2 * ‖(x : ℂ) - w‖ := by linarith

/-- **The Cauchy integral of `f ∈ L²(ℝ)` is holomorphic off the real axis.** -/
theorem differentiableOn_integral_div_ofReal_sub (hf : MemLp f 2 volume) :
    DifferentiableOn ℂ (fun w ↦ ∫ x : ℝ, f x / ((x : ℂ) - w)) {w : ℂ | w.im ≠ 0} := by
  intro w₀ hw₀
  have hw₀' : w₀.im ≠ 0 := hw₀
  have hδ : 0 < |w₀.im| / 2 := by positivity
  -- Points of the ball have nonzero imaginary part, so `x - w ≠ 0`.
  have hne {w : ℂ} (hw : w ∈ ball w₀ (|w₀.im| / 2)) (x : ℝ) : (x : ℂ) - w ≠ 0 := by
    intro h
    have := norm_ofReal_sub_le_two_mul hw x
    rw [h, norm_zero, mul_zero] at this
    have h0 := congrArg Complex.im (norm_le_zero_iff.1 this)
    simp only [sub_im, ofReal_im, zero_sub, zero_im, neg_eq_zero] at h0
    exact hw₀' h0
  refine (hasDerivAt_integral_of_dominated_of_differentiableOn (U := ball w₀ (|w₀.im| / 2))
    (bound := fun x : ℝ ↦ 2 * ‖f x / ((x : ℂ) - w₀)‖) isOpen_ball (mem_ball_self hδ)
    (fun w _ ↦ hf.aestronglyMeasurable.div₀
      (by fun_prop : Measurable fun x : ℝ ↦ (x : ℂ) - w).aestronglyMeasurable)
    (Eventually.of_forall fun x w hw ↦ ?_)
    ((integrable_div_ofReal_sub_of_memLp hw₀' hf).norm.const_mul 2)
    (Eventually.of_forall fun x ↦ ?_)).differentiableAt.differentiableWithinAt
  · rw [Pi.div_apply, norm_div, norm_div, div_eq_inv_mul, div_eq_inv_mul, ← mul_assoc]
    gcongr
    have h0 : 0 < ‖(x : ℂ) - w‖ := norm_pos_iff.2 (hne hw x)
    rw [inv_le_iff_one_le_mul₀ h0, mul_right_comm, ← div_eq_mul_inv,
      le_div_iff₀ (norm_pos_iff.2 (hne (mem_ball_self hδ) x))]
    linarith [norm_ofReal_sub_le_two_mul hw x]
  · exact fun w hw ↦ ((differentiableAt_const _).div
      ((differentiableAt_const _).sub differentiableAt_id) (hne hw x)).differentiableWithinAt

/-! ### Vanishing of the conjugate Cauchy integral -/

/-- **The conjugate Cauchy integral vanishes.** If `f ∈ L²(ℝ)` has a Poisson integral holomorphic
on the upper half-plane, then `∫ f(x) / (x - w) dx = 0` for every `w` in the lower half-plane. -/
theorem integral_div_ofReal_sub_eq_zero (hf : MemLp f 2 volume)
    (hF : DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet)
    (hw : w.im < 0) : ∫ x : ℝ, f x / ((x : ℂ) - w) = 0 := by
  set K : ℂ → ℂ := fun w ↦ ∫ x : ℝ, f x / ((x : ℂ) - w) with hKdef
  have hK := differentiableOn_integral_div_ofReal_sub hf
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne_fun continuous_im continuous_const
  have hlow : IsOpen {w : ℂ | w.im < 0} := isOpen_lt continuous_im continuous_const
  -- On the upper half-plane, `K ∘ conj = K - 2πi P[f]` is holomorphic.
  have hG : DifferentiableOn ℂ (fun v ↦ K (conj v)) upperHalfPlaneSet := by
    have hsub : upperHalfPlaneSet ⊆ {w : ℂ | w.im ≠ 0} := fun v hv ↦ ne_of_gt hv
    refine ((hK.mono hsub).sub (hF.const_mul (2 * π * I))).congr fun v (hv : 0 < v.im) ↦ ?_
    simp only [Pi.sub_apply]
    rw [upperHalfPlanePoissonIntegralFun_eq_integral_div_ofReal_sub_sub_integral_conj hf
      hv.ne', ← mul_assoc, mul_inv_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]), one_mul,
      hKdef]
    ring
  have hd : EqOn (deriv K) 0 {w : ℂ | w.im < 0} := fun v (hv : v.im < 0) ↦
    DifferentiableAt.deriv_eq_zero_of_differentiableAt_comp_conj
      ((hK v hv.ne).differentiableAt (hopen.mem_nhds hv.ne))
      ((hG _ (by simpa using hv)).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simpa using hv)))
  have hsub : {w : ℂ | w.im < 0} ⊆ {w : ℂ | w.im ≠ 0} := fun v hv ↦ ne_of_lt hv
  have him (t : ℝ) : (w - t * I).im = w.im - t := by simp
  -- Moving down from `w` stays in the lower half-plane, where `K` is constant.
  have hconst (t : ℝ) (ht : 0 ≤ t) : K w = K (w - t * I) := by
    refine hlow.is_const_of_deriv_eq_zero (convex_halfSpace_im_lt (r := 0)).isPreconnected
      (hK.mono hsub) hd hw ?_
    rw [Set.mem_ofPred_eq, him]
    linarith
  -- The bound `|K(w - ti)| ≤ √(π / (|Im w| + t)) ‖f‖₂` tends to zero.
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      ‖K w‖ ≤ √(π / (|w.im| + t)) * (eLpNorm f 2 volume).toReal := by
    have habs : |(w - t * I).im| = |w.im| + t := by
      rw [him, abs_of_neg (by linarith), abs_of_neg hw]
      ring
    rw [hconst t ht, ← habs]
    exact norm_integral_div_ofReal_sub_le (by rw [him]; linarith) hf
  have hlim : Tendsto (fun t : ℝ ↦ √(π / (|w.im| + t)) * (eLpNorm f 2 volume).toReal) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ π / (|w.im| + t)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ tendsto_id)
    simpa using ((Real.continuous_sqrt.tendsto 0).comp h1).mul_const
      (eLpNorm f 2 volume).toReal
  have h0 : ‖K w‖ ≤ 0 :=
    ge_of_tendsto hlim (eventually_ge_atTop 0 |>.mono fun t ht ↦ hbound t ht)
  exact norm_le_zero_iff.1 h0

/-- **The Cauchy formula for Poisson integrals.** If `f ∈ L²(ℝ)` has a Poisson integral
holomorphic on the upper half-plane, then `P[f](z) = (1 / (2πi)) ∫ f(x) / (x - z) dx` there. -/
theorem upperHalfPlanePoissonIntegralFun_eq_integral_div_ofReal_sub_of_differentiableOn
    (hf : MemLp f 2 volume)
    (hF : DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet)
    (hz : 0 < z.im) :
    upperHalfPlanePoissonIntegralFun f z = (2 * π * I)⁻¹ * ∫ x : ℝ, f x / ((x : ℂ) - z) := by
  rw [upperHalfPlanePoissonIntegralFun_eq_integral_div_ofReal_sub_sub_integral_conj hf hz.ne',
    integral_div_ofReal_sub_eq_zero (w := conj z) hf hF (by simpa using hz), sub_zero]

/-- **The Cauchy point bound for Poisson integrals.** If `f ∈ L²(ℝ)` has a Poisson integral
holomorphic on the upper half-plane, then `|P[f](z)|² ≤ ‖f‖₂² / (4π Im z)` there. -/
theorem norm_upperHalfPlanePoissonIntegralFun_sq_le (hf : MemLp f 2 volume)
    (hF : DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet)
    (hz : 0 < z.im) :
    ‖upperHalfPlanePoissonIntegralFun f z‖ ^ 2 ≤
      (eLpNorm f 2 volume).toReal ^ 2 / (4 * π * z.im) := by
  rw [upperHalfPlanePoissonIntegralFun_eq_integral_div_ofReal_sub_of_differentiableOn hf hF hz,
    norm_mul]
  have hc : ‖(2 * π * I)⁻¹‖ = (2 * π)⁻¹ := by simp
  have hb := norm_integral_div_ofReal_sub_le hz.ne' hf
  rw [abs_of_pos hz] at hb
  rw [hc, mul_pow]
  calc ((2 * π)⁻¹) ^ 2 * ‖∫ x : ℝ, f x / ((x : ℂ) - z)‖ ^ 2
      ≤ ((2 * π)⁻¹) ^ 2 * (√(π / z.im) * (eLpNorm f 2 volume).toReal) ^ 2 := by
        gcongr
    _ = (eLpNorm f 2 volume).toReal ^ 2 / (4 * π * z.im) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring

/-! ### The Cauchy formula for `H²(ℂ₊)` -/

namespace MemUpperHalfPlaneHardy

/-- The Poisson integral of a vertical trace of an `H²` function is holomorphic on the upper
half-plane. -/
private theorem differentiableOn_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice
    (hF : MemUpperHalfPlaneHardy 2 F)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet :=
  hF.differentiableOn.congr fun _ hz ↦
    (hF.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice (by norm_num)
      ENNReal.ofNat_ne_top hlim hz).symm

/-- **The Cauchy formula for `H²(ℂ₊)`**: if `F ∈ H²(ℂ₊)` has vertical trace `F*`, then
`F(z) = (1 / (2πi)) ∫ F*(x) / (x - z) dx` on the upper half-plane. -/
theorem eq_integral_div_ofReal_sub (hF : MemUpperHalfPlaneHardy 2 F)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hz : 0 < z.im) :
    F z = (2 * π * I)⁻¹ * ∫ x : ℝ, f x / ((x : ℂ) - z) := by
  rw [hF.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice (by norm_num)
    ENNReal.ofNat_ne_top hlim hz]
  exact upperHalfPlanePoissonIntegralFun_eq_integral_div_ofReal_sub_of_differentiableOn
    (hF.memLp_of_ae_tendsto_slice two_ne_zero hlim)
    (hF.differentiableOn_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice hlim) hz

/-- **The conjugate half of the Cauchy formula for `H²(ℂ₊)`**: if `F ∈ H²(ℂ₊)` has vertical
trace `F*`, then `∫ F*(x) / (x - conj z) dx = 0` for `z` in the upper half-plane. -/
theorem integral_div_ofReal_sub_conj_eq_zero (hF : MemUpperHalfPlaneHardy 2 F)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hz : 0 < z.im) :
    ∫ x : ℝ, f x / ((x : ℂ) - conj z) = 0 := by
  exact integral_div_ofReal_sub_eq_zero (hF.memLp_of_ae_tendsto_slice two_ne_zero hlim)
    (hF.differentiableOn_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice hlim)
    (by simpa using hz)

/-- **The Cauchy point bound for `H²(ℂ₊)`**: `|F(z)|² ≤ ‖F‖² / (4π Im z)` for `F ∈ H²(ℂ₊)` and
`z` in the upper half-plane. -/
theorem norm_sq_le (hF : MemUpperHalfPlaneHardy 2 F) (hz : 0 < z.im) :
    ‖F z‖ ^ 2 ≤ (upperHalfPlaneHardyNorm 2 F).toReal ^ 2 / (4 * π * z.im) := by
  obtain ⟨f, hEq, -, hnorm⟩ :=
    hF.exists_eqOn_upperHalfPlanePoissonIntegralFun_and_tendsto_nontangentialFilter
      (by norm_num) ENNReal.ofNat_ne_top
  have hd : DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet :=
    hF.differentiableOn.congr fun _ hz ↦ (hEq hz).symm
  rw [hEq hz, hnorm]
  exact norm_upperHalfPlanePoissonIntegralFun_sq_le (Lp.memLp f) hd hz

end MemUpperHalfPlaneHardy

/-! ### A decay criterion for `H²(ℂ₊)` -/

/-- **A decay criterion for `H²(ℂ₊)`**: a function `F` holomorphic on `ℂ₊` with `|F(z) (z - a)| ≤ C`
there, for some `a` in the lower half-plane, is in `H²(ℂ₊)`. -/
theorem MemUpperHalfPlaneHardy.of_norm_mul_sub_le {a : ℂ} (ha : a.im < 0) {C : ℝ}
    (hF : DifferentiableOn ℂ F upperHalfPlaneSet)
    (hC : ∀ z ∈ upperHalfPlaneSet, ‖F z * (z - a)‖ ≤ C) : MemUpperHalfPlaneHardy 2 F := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC I (by simp [upperHalfPlaneSet]))
  refine ((memUpperHalfPlaneHardy_two_inv_sub ha).bdd_mul (G := fun z ↦ F z * (z - a))
    (C := C.toNNReal) (hF.mul (differentiableOn_id.sub_const a)) fun z hz ↦ ?_).congr
      fun z hz ↦ ?_
  · rw [Real.coe_toNNReal _ hC0]
    exact hC z hz
  · have : z - a ≠ 0 := sub_ne_zero.2 fun h ↦ (ha.trans hz).ne (congrArg im h.symm)
    simp [mul_assoc, mul_inv_cancel₀ this]

end TauCeti
