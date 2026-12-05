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
import TauCeti.Analysis.Complex.UpperHalfPlane.Poisson.Basic
import TauCeti.Basic.Complex.OfRealSub

/-!
# The Cauchy formula for `H²(ℂ₊)`

For `f ∈ L²(ℝ)` and `w ∉ ℝ`, the Cauchy integral `∫ f(x) / (x - w) dx` converges absolutely, since
`x ↦ 1 / (x - w)` lies in `L²(ℝ)` with `∫ dx / |x - w|² = π / |Im w|`; it is holomorphic in `w`
off the real axis and bounded by `√(π / |Im w|) ‖f‖₂`. The Poisson kernel splits as
`P(z, x) = (1 / (2πi)) (1 / (x - z) - 1 / (x - conj z))`, so the Poisson integral `P[f]` is the
difference of two Cauchy integrals.

If `P[f]` is holomorphic on the upper half-plane, the Cauchy integral `K(w)` of `f` is holomorphic
on the lower half-plane and `w ↦ K(conj w)` is holomorphic on the upper half-plane. Its derivative
therefore vanishes, so `K` is constant on the lower half-plane, and the bound
`|K(w)| ≤ √(π / |Im w|) ‖f‖₂` makes the constant zero. This gives the Cauchy formula
`F(z) = (1 / (2πi)) ∫ F*(x) / (x - z) dx` with `∫ F*(x) / (x - conj z) dx = 0` for `F ∈ H²(ℂ₊)`
with boundary function `F*`, and hence the point bound `|F(z)|² ≤ ‖F‖² / (4π Im z)`.

## Main results

* `TauCeti.integral_norm_inv_ofReal_sub_sq`: `∫ dx / |x - w|² = π / |Im w|` for `w ∉ ℝ`.
* `TauCeti.norm_integral_inv_ofReal_sub_mul_le`: `|∫ f(x) / (x - w) dx| ≤ √(π / |Im w|) ‖f‖₂`.
* `TauCeti.differentiableOn_integral_inv_ofReal_sub_mul`: the Cauchy integral of `f ∈ L²` is
  holomorphic off the real axis.
* `TauCeti.ofReal_upperHalfPlanePoissonKernel`: the Poisson kernel as a difference of Cauchy
  kernels.
* `TauCeti.integral_inv_ofReal_sub_mul_eq_zero`: if `P[f]` is holomorphic on `ℂ₊`, then
  `∫ f(x) / (x - w) dx = 0` for every `w` in the lower half-plane.
* `TauCeti.MemUpperHalfPlaneHardy.eq_integral_inv_ofReal_sub_mul`,
  `TauCeti.MemUpperHalfPlaneHardy.integral_inv_ofReal_sub_conj_mul_eq_zero`: the Cauchy formula
  for `H²(ℂ₊)`.
* `TauCeti.MemUpperHalfPlaneHardy.norm_sq_le`: `|F(z)|² ≤ ‖F‖² / (4π Im z)` for `F ∈ H²(ℂ₊)`.

-/

public section

open Complex ComplexConjugate Filter MeasureTheory Metric Set Topology
open scoped ENNReal Real

namespace TauCeti

open _root_.UpperHalfPlane (upperHalfPlaneSet)

variable {f : ℝ → ℂ} {F : ℂ → ℂ} {w z : ℂ}

/-! ### The Cauchy kernel on the real line -/

/-- Off the real axis, `|1 / (x - w)|² = (π / |Im w|) P(Re w + i |Im w|, x)`. -/
theorem norm_inv_ofReal_sub_sq (hw : w.im ≠ 0) (x : ℝ) :
    ‖((x : ℂ) - w)⁻¹‖ ^ 2 =
      π / |w.im| * upperHalfPlanePoissonKernel (w.re + |w.im| * I) x := by
  have : 0 < |w.im| := abs_pos.2 hw
  have : 0 < (x - w.re) ^ 2 + w.im ^ 2 := by positivity
  rw [norm_inv, inv_pow, Complex.sq_norm, normSq_ofReal_sub, upperHalfPlanePoissonKernel_eq,
    normSq_ofReal_sub]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add, sq_abs]
  field_simp

/-- Off the real axis, `x ↦ |1 / (x - w)|²` is integrable. -/
theorem integrable_norm_inv_ofReal_sub_sq (hw : w.im ≠ 0) :
    Integrable fun x : ℝ ↦ ‖((x : ℂ) - w)⁻¹‖ ^ 2 := by
  simp_rw [norm_inv_ofReal_sub_sq hw]
  exact (isPoissonFinite_volume.integrable_upperHalfPlanePoissonKernel _).const_mul _

/-- **`∫ dx / |x - w|² = π / |Im w|`** for `w` off the real axis. -/
theorem integral_norm_inv_ofReal_sub_sq (hw : w.im ≠ 0) :
    ∫ x : ℝ, ‖((x : ℂ) - w)⁻¹‖ ^ 2 = π / |w.im| := by
  simp_rw [norm_inv_ofReal_sub_sq hw]
  rw [integral_const_mul, integral_upperHalfPlanePoissonKernel (by simpa using hw), mul_one]

/-- **The `L²` norm of the Cauchy kernel**: `‖1 / (· - w)‖_{L²(ℝ)} = √(π / |Im w|)` for `w` off
the real axis. -/
theorem eLpNorm_inv_ofReal_sub (hw : w.im ≠ 0) :
    eLpNorm (fun x : ℝ ↦ ((x : ℂ) - w)⁻¹) 2 volume = ENNReal.ofReal √(π / |w.im|) := by
  have h (x : ℝ) : ‖((x : ℂ) - w)⁻¹‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖((x : ℂ) - w)⁻¹‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.rpow_two]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (by fun_prop)]
  simp_rw [ENNReal.toReal_ofNat, h]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_norm_inv_ofReal_sub_sq hw)
    (Eventually.of_forall fun x ↦ by positivity), integral_norm_inv_ofReal_sub_sq hw,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.sqrt_eq_rpow, one_div]

/-- Off the real axis, the Cauchy kernel `x ↦ 1 / (x - w)` lies in `L²(ℝ)`. -/
theorem memLp_inv_ofReal_sub (hw : w.im ≠ 0) :
    MemLp (fun x : ℝ ↦ ((x : ℂ) - w)⁻¹) 2 volume := by
  rw [memLp_iff, eLpNorm_inv_ofReal_sub hw]
  exact ENNReal.ofReal_lt_top

/-! ### Cauchy integrals of square-integrable functions -/

/-- For `f ∈ L²(ℝ)` and `w` off the real axis, `x ↦ f(x) / (x - w)` is integrable. -/
theorem integrable_inv_ofReal_sub_mul (hw : w.im ≠ 0) (hf : MemLp f 2 volume) :
    Integrable fun x : ℝ ↦ ((x : ℂ) - w)⁻¹ * f x :=
  memLp_one_iff_integrable.1 ((memLp_inv_ofReal_sub hw).mul (r := 1) hf)

/-- **The Cauchy integral bound**: for `f ∈ L²(ℝ)` and `w` off the real axis,
`|∫ f(x) / (x - w) dx| ≤ √(π / |Im w|) ‖f‖₂`. -/
theorem norm_integral_inv_ofReal_sub_mul_le (hw : w.im ≠ 0) (hf : MemLp f 2 volume) :
    ‖∫ x : ℝ, ((x : ℂ) - w)⁻¹ * f x‖ ≤ √(π / |w.im|) * (eLpNorm f 2 volume).toReal := by
  have hk := memLp_inv_ofReal_sub hw
  have hH : eLpNorm (fun x : ℝ ↦ ((x : ℂ) - w)⁻¹ * f x) 1 volume ≤
      ENNReal.ofReal √(π / |w.im|) * eLpNorm f 2 volume := by
    rw [← eLpNorm_inv_ofReal_sub hw]
    exact eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) hk.aestronglyMeasurable
      hf.aestronglyMeasurable
  calc ‖∫ x : ℝ, ((x : ℂ) - w)⁻¹ * f x‖
      ≤ (eLpNorm (fun x : ℝ ↦ ((x : ℂ) - w)⁻¹ * f x) 1 volume).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm
          (integrable_inv_ofReal_sub_mul hw hf).aestronglyMeasurable]
        exact (norm_integral_le_lintegral_norm _).trans_eq (by simp_rw [ofReal_norm])
    _ ≤ (ENNReal.ofReal √(π / |w.im|) * eLpNorm f 2 volume).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.ne) hH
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
theorem differentiableOn_integral_inv_ofReal_sub_mul (hf : MemLp f 2 volume) :
    DifferentiableOn ℂ (fun w ↦ ∫ x : ℝ, ((x : ℂ) - w)⁻¹ * f x) {w : ℂ | w.im ≠ 0} := by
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
    (bound := fun x : ℝ ↦ 2 * ‖((x : ℂ) - w₀)⁻¹ * f x‖) isOpen_ball (mem_ball_self hδ)
    (fun w _ ↦ ((by fun_prop : Measurable fun x : ℝ ↦ ((x : ℂ) - w)⁻¹).aestronglyMeasurable.mul
      hf.aestronglyMeasurable)) (Eventually.of_forall fun x w hw ↦ ?_)
    ((integrable_inv_ofReal_sub_mul hw₀' hf).norm.const_mul 2)
    (Eventually.of_forall fun x ↦ ?_)).differentiableAt.differentiableWithinAt
  · rw [Pi.mul_apply, norm_mul, norm_mul, ← mul_assoc, norm_inv, norm_inv]
    gcongr
    have h0 : 0 < ‖(x : ℂ) - w‖ := norm_pos_iff.2 (hne hw x)
    rw [inv_le_iff_one_le_mul₀ h0, mul_right_comm, ← div_eq_mul_inv,
      le_div_iff₀ (norm_pos_iff.2 (hne (mem_ball_self hδ) x))]
    linarith [norm_ofReal_sub_le_two_mul hw x]
  · exact fun w hw ↦ ((differentiableAt_const _).sub differentiableAt_id |>.inv
      (hne hw x)).mul_const _ |>.differentiableWithinAt

/-! ### The Poisson kernel as a difference of Cauchy kernels -/

/-- **The Poisson kernel splits into Cauchy kernels**:
`P(z, x) = (1 / (2πi)) (1 / (x - z) - 1 / (x - conj z))`. -/
theorem ofReal_upperHalfPlanePoissonKernel (z : ℂ) (x : ℝ) :
    (upperHalfPlanePoissonKernel z x : ℂ) =
      (2 * π * I)⁻¹ * (((x : ℂ) - z)⁻¹ - ((x : ℂ) - conj z)⁻¹) := by
  rcases eq_or_ne ((x : ℂ) - z) 0 with h | h
  · have hz : z = x := (sub_eq_zero.1 h).symm
    subst hz
    simp [upperHalfPlanePoissonKernel_eq]
  have h' : (x : ℂ) - conj z ≠ 0 := by
    rw [← conj_ofReal, ← map_sub]
    exact (map_ne_zero _).2 h
  have hn : (normSq ((x : ℂ) - z) : ℂ) = ((x : ℂ) - z) * ((x : ℂ) - conj z) := by
    rw [← mul_conj, map_sub, conj_ofReal]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [upperHalfPlanePoissonKernel_eq, ofReal_div, ofReal_mul, hn, inv_sub_inv h h',
    show (x : ℂ) - conj z - ((x : ℂ) - z) = z - conj z by ring, sub_conj]
  push_cast
  field_simp

/-- For `f ∈ L²(ℝ)`, the Poisson integral is a difference of Cauchy integrals:
`P[f](z) = (1 / (2πi)) (∫ f(x) / (x - z) dx - ∫ f(x) / (x - conj z) dx)` off the real axis. -/
theorem upperHalfPlanePoissonIntegralFun_eq_integral_inv_ofReal_sub_mul (hf : MemLp f 2 volume)
    (hz : z.im ≠ 0) :
    upperHalfPlanePoissonIntegralFun f z = (2 * π * I)⁻¹ *
      ((∫ x : ℝ, ((x : ℂ) - z)⁻¹ * f x) - ∫ x : ℝ, ((x : ℂ) - conj z)⁻¹ * f x) := by
  have hz' : (conj z).im ≠ 0 := by simpa using hz
  rw [upperHalfPlanePoissonIntegralFun_def, ← integral_sub (integrable_inv_ofReal_sub_mul hz hf)
    (integrable_inv_ofReal_sub_mul hz' hf), ← integral_const_mul]
  congr 1
  ext x
  rw [Complex.real_smul, ofReal_upperHalfPlanePoissonKernel]
  ring

/-! ### Vanishing of the conjugate Cauchy integral -/

/-- If `K` is complex differentiable at `w` and `v ↦ K (conj v)` is complex differentiable at
`conj w`, then the derivative of `K` at `w` vanishes. -/
private theorem deriv_eq_zero_of_differentiableAt_comp_conj {K : ℂ → ℂ}
    (hK : DifferentiableAt ℂ K w) (hG : DifferentiableAt ℂ (fun v ↦ K (conj v)) (conj w)) :
    deriv K w = 0 := by
  have h1 := hK.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have h2 : HasFDerivAt (fun v ↦ K (conj (conj v)))
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv (fun v ↦ K (conj v)) (conj w))
        |>.restrictScalars ℝ).comp conjCLE.toContinuousLinearMap) w :=
    (hG.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp w conjCLE.hasFDerivAt
  simp only [conj_conj] at h2
  have h := h1.unique h2
  have hI := DFunLike.congr_fun h I
  have h1' := DFunLike.congr_fun h 1
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_apply_eq_self,
    ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, Function.comp_apply, conjCLE_apply, conj_I, map_one,
    one_mul] at hI h1'
  rw [← h1'] at hI
  have : 2 * I * deriv K w = 0 := by linear_combination hI
  simpa [I_ne_zero] using this

/-- **The conjugate Cauchy integral vanishes.** If `f ∈ L²(ℝ)` has a Poisson integral holomorphic
on the upper half-plane, then `∫ f(x) / (x - w) dx = 0` for every `w` in the lower half-plane. -/
theorem integral_inv_ofReal_sub_mul_eq_zero (hf : MemLp f 2 volume)
    (hF : DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet)
    (hw : w.im < 0) : ∫ x : ℝ, ((x : ℂ) - w)⁻¹ * f x = 0 := by
  set K : ℂ → ℂ := fun w ↦ ∫ x : ℝ, ((x : ℂ) - w)⁻¹ * f x with hKdef
  have hK := differentiableOn_integral_inv_ofReal_sub_mul hf
  have hopen : IsOpen {w : ℂ | w.im ≠ 0} := isOpen_ne_fun continuous_im continuous_const
  have hlow : IsOpen {w : ℂ | w.im < 0} := isOpen_lt continuous_im continuous_const
  -- On the upper half-plane, `K ∘ conj = K - 2πi P[f]` is holomorphic.
  have hG : DifferentiableOn ℂ (fun v ↦ K (conj v)) upperHalfPlaneSet := by
    have hsub : upperHalfPlaneSet ⊆ {w : ℂ | w.im ≠ 0} := fun v hv ↦ ne_of_gt hv
    refine ((hK.mono hsub).sub (hF.const_mul (2 * π * I))).congr fun v (hv : 0 < v.im) ↦ ?_
    simp only [Pi.sub_apply]
    rw [upperHalfPlanePoissonIntegralFun_eq_integral_inv_ofReal_sub_mul hf hv.ne', ← mul_assoc,
      mul_inv_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]), one_mul, hKdef]
    ring
  have hd : EqOn (deriv K) 0 {w : ℂ | w.im < 0} := fun v (hv : v.im < 0) ↦
    deriv_eq_zero_of_differentiableAt_comp_conj
      ((hK v hv.ne).differentiableAt (hopen.mem_nhds hv.ne))
      ((hG _ (by simpa using hv)).differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (by simpa using hv)))
  have hsub : {w : ℂ | w.im < 0} ⊆ {w : ℂ | w.im ≠ 0} := fun v hv ↦ ne_of_lt hv
  have hconst (t : ℝ) (ht : 0 ≤ t) : K w = K (w - t * I) := by
    refine hlow.is_const_of_deriv_eq_zero (convex_halfSpace_im_lt (r := 0)).isPreconnected
      (hK.mono hsub) hd hw ?_
    rw [Set.mem_ofPred_eq]
    simp only [sub_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
    linarith
  -- The bound `|K(w - ti)| ≤ √(π / (|Im w| + t)) ‖f‖₂` tends to zero.
  have hbound (t : ℝ) (ht : 0 ≤ t) :
      ‖K w‖ ≤ √(π / (|w.im| + t)) * (eLpNorm f 2 volume).toReal := by
    have him : (w - t * I).im = w.im - t := by simp
    have habs : |(w - t * I).im| = |w.im| + t := by
      rw [him, abs_of_neg (by linarith), abs_of_neg hw]
      ring
    rw [hconst t ht, ← habs]
    exact norm_integral_inv_ofReal_sub_mul_le (by rw [him]; linarith) hf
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
theorem upperHalfPlanePoissonIntegralFun_eq_integral_inv_ofReal_sub_mul_of_differentiableOn
    (hf : MemLp f 2 volume)
    (hF : DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet)
    (hz : 0 < z.im) :
    upperHalfPlanePoissonIntegralFun f z = (2 * π * I)⁻¹ * ∫ x : ℝ, ((x : ℂ) - z)⁻¹ * f x := by
  rw [upperHalfPlanePoissonIntegralFun_eq_integral_inv_ofReal_sub_mul hf hz.ne',
    integral_inv_ofReal_sub_mul_eq_zero (w := conj z) hf hF (by simpa using hz), sub_zero]

/-- **The Cauchy point bound for Poisson integrals.** If `f ∈ L²(ℝ)` has a Poisson integral
holomorphic on the upper half-plane, then `|P[f](z)|² ≤ ‖f‖₂² / (4π Im z)` there. -/
theorem norm_upperHalfPlanePoissonIntegralFun_sq_le (hf : MemLp f 2 volume)
    (hF : DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet)
    (hz : 0 < z.im) :
    ‖upperHalfPlanePoissonIntegralFun f z‖ ^ 2 ≤
      (eLpNorm f 2 volume).toReal ^ 2 / (4 * π * z.im) := by
  rw [upperHalfPlanePoissonIntegralFun_eq_integral_inv_ofReal_sub_mul_of_differentiableOn hf hF hz,
    norm_mul]
  have hc : ‖(2 * π * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_I, mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
  have hb := norm_integral_inv_ofReal_sub_mul_le hz.ne' hf
  rw [abs_of_pos hz] at hb
  rw [hc, mul_pow]
  calc ((2 * π)⁻¹) ^ 2 * ‖∫ x : ℝ, ((x : ℂ) - z)⁻¹ * f x‖ ^ 2
      ≤ ((2 * π)⁻¹) ^ 2 * (√(π / z.im) * (eLpNorm f 2 volume).toReal) ^ 2 := by
        gcongr
    _ = (eLpNorm f 2 volume).toReal ^ 2 / (4 * π * z.im) := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring

/-! ### The Cauchy formula for `H²(ℂ₊)` -/

namespace MemUpperHalfPlaneHardy

/-- A vertical trace of an `H²` function is square-integrable, and its Poisson integral is
holomorphic on the upper half-plane. -/
private theorem memLp_and_differentiableOn_of_ae_tendsto_slice
    (hF : MemUpperHalfPlaneHardy 2 F)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x))) :
    MemLp f 2 volume ∧
      DifferentiableOn ℂ (upperHalfPlanePoissonIntegralFun f) upperHalfPlaneSet :=
  ⟨memLp_iff.2 ((hF.eLpNorm_le_of_ae_tendsto_slice hlim).trans_lt
    hF.upperHalfPlaneHardyNorm_lt_top),
    hF.differentiableOn.congr fun _ hz ↦
      (hF.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice (by norm_num)
        ENNReal.ofNat_ne_top hlim hz).symm⟩

/-- **The Cauchy formula for `H²(ℂ₊)`**: if `F ∈ H²(ℂ₊)` has vertical trace `F*`, then
`F(z) = (1 / (2πi)) ∫ F*(x) / (x - z) dx` on the upper half-plane. -/
theorem eq_integral_inv_ofReal_sub_mul (hF : MemUpperHalfPlaneHardy 2 F)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hz : 0 < z.im) :
    F z = (2 * π * I)⁻¹ * ∫ x : ℝ, ((x : ℂ) - z)⁻¹ * f x := by
  obtain ⟨hf, hd⟩ := hF.memLp_and_differentiableOn_of_ae_tendsto_slice hlim
  rw [hF.eq_upperHalfPlanePoissonIntegralFun_of_ae_tendsto_slice (by norm_num)
    ENNReal.ofNat_ne_top hlim hz]
  exact upperHalfPlanePoissonIntegralFun_eq_integral_inv_ofReal_sub_mul_of_differentiableOn hf hd hz

/-- **The conjugate half of the Cauchy formula for `H²(ℂ₊)`**: if `F ∈ H²(ℂ₊)` has vertical
trace `F*`, then `∫ F*(x) / (x - conj z) dx = 0` for `z` in the upper half-plane. -/
theorem integral_inv_ofReal_sub_conj_mul_eq_zero (hF : MemUpperHalfPlaneHardy 2 F)
    (hlim : ∀ᵐ x : ℝ, Tendsto (fun y : ℝ ↦ F (x + y * I)) (𝓝[>] 0) (𝓝 (f x)))
    (hz : 0 < z.im) :
    ∫ x : ℝ, ((x : ℂ) - conj z)⁻¹ * f x = 0 := by
  obtain ⟨hf, hd⟩ := hF.memLp_and_differentiableOn_of_ae_tendsto_slice hlim
  exact integral_inv_ofReal_sub_mul_eq_zero hf hd (by simpa using hz)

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

end TauCeti
