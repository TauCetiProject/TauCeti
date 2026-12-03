/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Basic.ENNReal.Holder
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.BumpFunction.Rescale
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.MeasureTheory.Integral.Dilation

/-!
# A pointwise interpolation inequality for the derivative by maximal functions

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, and let `M`
be the centred Hardy–Littlewood maximal function for `μ` (`TauCeti.maximalFunction`). This file
proves the pointwise interpolation inequality

`‖DU(x)‖² ≤ C · M U(x) · M (D²U)(x)`

for every `C²` map `U` from `E` to a real normed space, at every point `x` where the two maximal
functions are finite (everywhere if `U` and `D²U` are bounded), with a constant `C` depending only
on `μ` (`TauCeti.exists_enorm_fderiv_sq_le_maximalFunction`). Since `M` is bounded on `Lᵖ` for
`1 < p ≤ ∞`, Hölder's inequality turns it into the one-step interpolation inequality

`‖DU‖_q ^ 2 ≤ C ‖U‖_a ‖D²U‖_b`, `2 / q = 1 / a + 1 / b`, `1 < a, b ≤ ∞`,

for compactly supported `C²` maps (`TauCeti.exists_eLpNorm_fderiv_sq_le`). Unlike an integration
by parts against `|DU| ^ (q - 2) DU`, which needs `q ≥ 2`, this allows every `q > 1`. It is the
step of the Gagliardo–Nirenberg inequality with an `L^∞` endpoint
(`TauCeti.exists_eLpNorm_iteratedFDeriv_le`) for every `1 < p < ∞`.

## The argument

Mollify at scale `r` with a smooth bump `w` of integral `1` supported in the ball `B(x, r)`, with
`|w| ≲ r⁻ⁿ` and `|Dw| ≲ r⁻ⁿ⁻¹`. Then

`DU(x) v = ∫ w(y) DU(y) v dy + ∫ w(y) (DU(x) v - DU(y) v) dy`.

Integrating by parts, the first term is `-∫ Dw(y) v U(y) dy`, which is at most a multiple of
`r⁻¹ ‖v‖ M U(x)`. By the fundamental theorem of calculus along the segment from `x` to `y`, the
second term is at most a multiple of `r ‖v‖ ∫₀¹ r⁻ⁿ ∫_{B(x, r)} |D²U(x + t (y - x))| dy dt`, and the
homothety of ratio `t` about `x` turns the inner integral into `t⁻ⁿ ∫_{B(x, t r)} |D²U|`, which is
at most `rⁿ |B(0, 1)| M (D²U)(x)` (`TauCeti.exists_enorm_fderiv_le_maximalFunction`). This is first
proved for real-valued `U`; a norming functional `ℓ` with `ℓ(DU(x) v) = ‖DU(x) v‖` reduces the
general case to `ℓ ∘ U`. Optimizing over `r` gives the product form.

## References

* V. Maz'ya and T. Shaposhnikova, *On pointwise interpolation inequalities for derivatives*,
  Math. Bohem. **124** (1999), 131–148.
* L. Nirenberg, *On elliptic partial differential equations*, Ann. Scuola Norm. Sup. Pisa (3) 13
  (1959), 115–162.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-! ### The mollifier -/

/-- The bump of radii `r / 4` and `r / 2` centred at `0`; at `r = 1` it is the reference bump. -/
private def scaledBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : E) :=
  ⟨r / 4, r / 2, by positivity, by linarith⟩

/-- The normalized bump of scale `r` is `r⁻ⁿ` times the normalized reference bump at `r⁻¹ z`. -/
private theorem scaledBump_normed (r : ℝ) (hr : 0 < r) (z : E) :
    (scaledBump r hr).normed μ z =
      r⁻¹ ^ finrank ℝ E * (scaledBump 1 one_pos).normed μ (r⁻¹ • z) := by
  have hc : (scaledBump (E := E) 1 one_pos).rIn / (scaledBump (E := E) r hr).rIn = r⁻¹ := by
    simp only [scaledBump]; field_simp
  rw [ContDiffBump.normed_eq_mul_normed_smul_of_rOut_div_rIn_eq (scaledBump r hr)
    (scaledBump 1 one_pos) (by simp only [scaledBump]; field_simp), hc]

/-- The derivative of the normalized bump of scale `r` is `r⁻ⁿ⁻¹` times that of the reference
bump at `r⁻¹ z`. -/
private theorem fderiv_scaledBump_normed (r : ℝ) (hr : 0 < r) (z v : E) :
    fderiv ℝ ((scaledBump r hr).normed μ) z v =
      r⁻¹ ^ (finrank ℝ E + 1) * fderiv ℝ ((scaledBump 1 one_pos).normed μ) (r⁻¹ • z) v := by
  have hc : (scaledBump (E := E) 1 one_pos).rIn / (scaledBump (E := E) r hr).rIn = r⁻¹ := by
    simp only [scaledBump]; field_simp
  rw [ContDiffBump.fderiv_normed_apply_eq_of_rOut_div_rIn_eq (scaledBump r hr)
    (scaledBump 1 one_pos) (by simp only [scaledBump]; field_simp), hc]

/-- Uniform bounds for the reference bump and its derivative. -/
private theorem exists_bound_scaledBump_one (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, ‖(scaledBump 1 one_pos).normed μ z‖ ≤ K ∧
      ‖fderiv ℝ ((scaledBump 1 one_pos).normed μ) z‖ ≤ K := by
  obtain ⟨K₀, hK₀⟩ := (ContDiffBump.continuous_normed _).bounded_above_of_compact_support
    (ContDiffBump.hasCompactSupport_normed (μ := μ) (scaledBump (E := E) 1 one_pos))
  obtain ⟨K₁, hK₁⟩ := ((ContDiffBump.contDiff_normed (n := 1) _).continuous_fderiv
    one_ne_zero).bounded_above_of_compact_support
    ((ContDiffBump.hasCompactSupport_normed (μ := μ) (scaledBump (E := E) 1 one_pos)).fderiv ℝ)
  refine ⟨max K₀ K₁, (norm_nonneg _).trans ((hK₀ 0).trans (le_max_left _ _)), fun z ↦
    ⟨(hK₀ z).trans (le_max_left _ _), (hK₁ z).trans (le_max_right _ _)⟩⟩

/-! ### Segments and homotheties -/

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- **The fundamental theorem of calculus along a segment**, for a directional derivative:
`‖DU(y) v - DU(x) v‖ ≤ ‖y - x‖ ‖v‖ ∫₀¹ ‖D²U(x + t (y - x))‖ dt`. -/
private theorem enorm_fderiv_apply_sub_le {U : E → ℝ} (hU : ContDiff ℝ 2 U) (x y v : E) :
    ‖fderiv ℝ U y v - fderiv ℝ U x v‖ₑ ≤ ‖y - x‖ₑ * ‖v‖ₑ *
      ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ U) (AffineMap.homothety x t y)‖ₑ := by
  have hU1 : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hγ (t : ℝ) : HasDerivAt (fun s : ℝ ↦ AffineMap.homothety x s y) (y - x) t := by
    simpa [AffineMap.homothety_apply] using ((hasDerivAt_id t).smul_const (y - x)).add_const x
  set g' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ U) (AffineMap.homothety x t y) (y - x) v
  have hg (t : ℝ) : HasDerivAt (fun s ↦ fderiv ℝ U (AffineMap.homothety x s y) v) (g' t) t :=
    (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt t
      (((hU1.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t (hγ t))
  have hg'c : Continuous g' := by
    have hc : Continuous fun t : ℝ ↦ AffineMap.homothety x t y := by
      simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
      fun_prop
    exact (((hU1.continuous_fderiv one_ne_zero).comp hc).clm_apply continuous_const).clm_apply
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg t)
    (hg'c.intervalIntegrable 0 1)
  simp only [AffineMap.homothety_one, AffineMap.homothety_zero, AffineMap.const_apply,
    AffineMap.id_apply] at hftc
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one, ← lintegral_const_mul' _ _
    (by finiteness)]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t ↦ ?_)
  calc ‖g' t‖ₑ ≤ ‖fderiv ℝ (fderiv ℝ U) (AffineMap.homothety x t y) (y - x)‖ₑ * ‖v‖ₑ :=
        ContinuousLinearMap.le_opENorm _ _
    _ ≤ ‖fderiv ℝ (fderiv ℝ U) (AffineMap.homothety x t y)‖ₑ * ‖y - x‖ₑ * ‖v‖ₑ := by
        gcongr; exact ContinuousLinearMap.le_opENorm _ _
    _ = _ := by ring

/-- The integral over `B(x, r)` of `‖f‖` along the homothety of ratio `t > 0` about `x` is at most
`rⁿ |B(0, 1)| M f(x)`, uniformly in `t`. -/
private theorem setLIntegral_ball_enorm_comp_homothety_le {G : Type*} [ENorm G] (f : E → G)
    (x : E) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∫⁻ y in ball x r, ‖f (AffineMap.homothety x t y)‖ₑ ∂μ ≤
      ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball 0 1) * maximalFunction μ f x := by
  have hmem (y : E) : AffineMap.homothety x t y ∈ ball x (t * r) ↔ y ∈ ball x r := by
    rw [mem_ball, mem_ball, dist_homothety_center, Real.norm_of_nonneg ht.le, dist_comm,
      mul_lt_mul_iff_right₀ ht]
  calc ∫⁻ y in ball x r, ‖f (AffineMap.homothety x t y)‖ₑ ∂μ
      = ∫⁻ y, (ball x (t * r)).indicator (fun z ↦ ‖f z‖ₑ) (AffineMap.homothety x t y) ∂μ := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ ball x r
        · simp [indicator_of_mem hy, indicator_of_mem ((hmem y).2 hy)]
        · simp [indicator_of_notMem hy, indicator_of_notMem (mt (hmem y).1 hy)]
    _ = ENNReal.ofReal |(t ^ finrank ℝ E)⁻¹| * ∫⁻ z in ball x (t * r), ‖f z‖ₑ ∂μ := by
        rw [Measure.lintegral_comp_homothety μ _ x ht.ne', lintegral_indicator measurableSet_ball]
    _ ≤ ENNReal.ofReal |(t ^ finrank ℝ E)⁻¹| * (μ (ball x (t * r)) * maximalFunction μ f x) := by
        gcongr
        exact setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne
    _ = ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball 0 1) * maximalFunction μ f x := by
        rw [Measure.addHaar_ball_of_pos μ x (mul_pos ht hr), ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (abs_nonneg _), abs_of_pos (by positivity), mul_pow,
          inv_mul_cancel_left₀ (by positivity)]

/-! ### The mollifier at a point -/

/-- The mollifier `y ↦ w(y - x)` of scale `r` at `x`, with `w` the normalized bump of radii `r / 4`
and `r / 2`. -/
private def mollifier (μ : Measure E) (r : ℝ) (hr : 0 < r) (x y : E) : ℝ :=
  (scaledBump r hr).normed μ (y - x)

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem contDiff_mollifier (r : ℝ) (hr : 0 < r) (x : E) :
    ContDiff ℝ 1 (mollifier μ r hr x) :=
  ((scaledBump r hr).contDiff_normed).comp (contDiff_id.sub contDiff_const)

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
private theorem fderiv_mollifier (r : ℝ) (hr : 0 < r) (x y : E) :
    fderiv ℝ (mollifier μ r hr x) y = fderiv ℝ ((scaledBump r hr).normed μ) (y - x) :=
  fderiv_comp_sub x

/-- The mollifier vanishes, with its derivative, outside `B(x, r)`. -/
private theorem mollifier_eq_zero (r : ℝ) (hr : 0 < r) {x y : E} (hy : y ∉ ball x r) :
    mollifier μ r hr x y = 0 ∧ fderiv ℝ (mollifier μ r hr x) y = 0 := by
  have hyx : y - x ∉ closedBall (0 : E) (r / 2) := by
    rw [mem_ball, dist_eq_norm, not_lt] at hy
    rw [mem_closedBall_zero_iff, not_le]
    linarith
  rw [fderiv_mollifier, mollifier]
  refine ⟨?_, ?_⟩
  · exact image_eq_zero_of_notMem_tsupport
      ((ContDiffBump.tsupport_normed_eq (scaledBump r hr) (μ := μ)).symm ▸ hyx)
  · exact Function.notMem_support.1 fun h ↦ hyx
      ((ContDiffBump.tsupport_normed_eq (scaledBump r hr) (μ := μ)) ▸ support_fderiv_subset ℝ h)

private theorem hasCompactSupport_mollifier (r : ℝ) (hr : 0 < r) (x : E) :
    HasCompactSupport (mollifier μ r hr x) :=
  HasCompactSupport.intro (isCompact_closedBall x r)
    fun _ hy ↦ (mollifier_eq_zero r hr fun h ↦ hy (ball_subset_closedBall h)).1

private theorem integral_mollifier (r : ℝ) (hr : 0 < r) (x : E) :
    ∫ y, mollifier μ r hr x y ∂μ = 1 := by
  simp only [mollifier, integral_sub_right_eq_self (fun z ↦ (scaledBump r hr).normed μ z),
    (scaledBump r hr).integral_normed]

/-- The mollifier is at most `K r⁻ⁿ`, for a bound `K` of the reference bump. -/
private theorem enorm_mollifier_le {K : ℝ} (hK : ∀ z, ‖(scaledBump 1 one_pos).normed μ z‖ ≤ K)
    (r : ℝ) (hr : 0 < r) (x y : E) :
    ‖mollifier μ r hr x y‖ₑ ≤ ENNReal.ofReal (r⁻¹ ^ finrank ℝ E * K) := by
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mollifier, scaledBump_normed, norm_mul, norm_pow, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  exact mul_le_mul_of_nonneg_left (hK _) (by positivity)

/-- The derivative of the mollifier is at most `K r⁻ⁿ⁻¹`, for a bound `K` of the derivative of
the reference bump. -/
private theorem enorm_fderiv_mollifier_apply_le {K : ℝ}
    (hK : ∀ z, ‖fderiv ℝ ((scaledBump 1 one_pos).normed μ) z‖ ≤ K) (r : ℝ) (hr : 0 < r)
    (x y v : E) :
    ‖fderiv ℝ (mollifier μ r hr x) y v‖ₑ ≤
      ENNReal.ofReal (r⁻¹ ^ (finrank ℝ E + 1) * K) * ‖v‖ₑ := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  rw [fderiv_mollifier, ← ofReal_norm, ← ofReal_norm, fderiv_scaledBump_normed,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (inv_nonneg.2 hr.le), mul_assoc]
  exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hK _) (norm_nonneg _))) (by positivity)

/-! ### The two terms of the mollified derivative -/

/-- **Splitting the derivative** against the mollifier `w` at `x`, after an integration by parts:
`DU(x) v = -∫ Dw(y) v U(y) dy + ∫ w(y) (DU(x) v - DU(y) v) dy`. -/
private theorem fderiv_apply_eq_neg_integral_add_integral {U : E → ℝ} (hU : ContDiff ℝ 2 U)
    (r : ℝ) (hr : 0 < r) (x v : E) :
    fderiv ℝ U x v = -∫ y, fderiv ℝ (mollifier μ r hr x) y v * U y ∂μ +
      ∫ y, mollifier μ r hr x y * (fderiv ℝ U x v - fderiv ℝ U y v) ∂μ := by
  set w := mollifier μ r hr x
  have hw : ContDiff ℝ 1 w := contDiff_mollifier r hr x
  have hwc : HasCompactSupport w := hasCompactSupport_mollifier r hr x
  have hU1 : Continuous fun y ↦ fderiv ℝ U y v :=
    (hU.continuous_fderiv two_ne_zero).clm_apply continuous_const
  have hibp : ∫ y, w y * fderiv ℝ U y v ∂μ = -∫ y, fderiv ℝ w y v * U y ∂μ :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((((hw.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
        hU.continuous).integrable_of_hasCompactSupport (hwc.fderiv_apply ℝ v).mul_right)
      ((hw.continuous.mul hU1).integrable_of_hasCompactSupport hwc.mul_right)
      ((hw.continuous.mul hU.continuous).integrable_of_hasCompactSupport hwc.mul_right)
      (fun y _ ↦ (hw.differentiable one_ne_zero) y) (fun y _ ↦ (hU.differentiable two_ne_zero) y)
  simp_rw [mul_sub]
  rw [integral_sub (f := fun y ↦ w y * fderiv ℝ U x v) (g := fun y ↦ w y * fderiv ℝ U y v)
    ((hw.continuous.integrable_of_hasCompactSupport hwc).mul_const _)
    ((hw.continuous.mul hU1).integrable_of_hasCompactSupport hwc.mul_right), integral_mul_const,
    integral_mollifier, hibp]
  ring

/-- The first term: `|∫ Dw(y) v U(y) dy| ≤ C r⁻¹ ‖v‖ M U(x)`. -/
private theorem enorm_integral_fderiv_mollifier_mul_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z, ‖fderiv ℝ ((scaledBump 1 one_pos).normed μ) z‖ ≤ K) (U : E → ℝ) (r : ℝ)
    (hr : 0 < r) (x v : E) :
    ‖∫ y, fderiv ℝ (mollifier μ r hr x) y v * U y ∂μ‖ₑ ≤
      ENNReal.ofReal K * μ (ball 0 1) * ‖v‖ₑ * (ENNReal.ofReal r)⁻¹ * maximalFunction μ U x := by
  set n := finrank ℝ E
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ y, ‖fderiv ℝ (mollifier μ r hr x) y v * U y‖ₑ ∂μ
      = ∫⁻ y in ball x r, ‖fderiv ℝ (mollifier μ r hr x) y v * U y‖ₑ ∂μ := by
        refine (setLIntegral_eq_of_support_subset fun y hy ↦ ?_).symm
        by_contra hyr
        exact hy (by simp [(mollifier_eq_zero r hr hyr).2])
    _ ≤ ∫⁻ y in ball x r, ENNReal.ofReal (r⁻¹ ^ (n + 1) * K) * ‖v‖ₑ * ‖U y‖ₑ ∂μ := by
        refine lintegral_mono fun y ↦ ?_
        rw [eNorm_mul]
        gcongr
        exact enorm_fderiv_mollifier_apply_le hK r hr x y v
    _ ≤ ENNReal.ofReal (r⁻¹ ^ (n + 1) * K) * ‖v‖ₑ * (μ (ball x r) * maximalFunction μ U x) := by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        gcongr
        exact setLIntegral_ball_le_measure_mul_maximalFunction measure_ball_lt_top.ne
    _ = ENNReal.ofReal (r⁻¹ ^ (n + 1) * K) * ENNReal.ofReal (r ^ n) * μ (ball 0 1) * ‖v‖ₑ *
          maximalFunction μ U x := by
        rw [Measure.addHaar_ball_of_pos μ x hr]
        ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_inv_of_pos hr,
          show r⁻¹ ^ (n + 1) * K * r ^ n = K * r⁻¹ by rw [pow_succ, inv_pow]; field_simp,
          ENNReal.ofReal_mul hK0]
        ring

/-- The second term: `|∫ w(y) (DU(x) v - DU(y) v) dy| ≤ C r ‖v‖ M (D²U)(x)`. -/
private theorem enorm_integral_mollifier_mul_sub_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ z, ‖(scaledBump 1 one_pos).normed μ z‖ ≤ K) {U : E → ℝ} (hU : ContDiff ℝ 2 U) (r : ℝ)
    (hr : 0 < r) (x v : E) :
    ‖∫ y, mollifier μ r hr x y * (fderiv ℝ U x v - fderiv ℝ U y v) ∂μ‖ₑ ≤
      ENNReal.ofReal K * μ (ball 0 1) * ‖v‖ₑ * ENNReal.ofReal r *
        maximalFunction μ (fderiv ℝ (fderiv ℝ U)) x := by
  set n := finrank ℝ E
  set D := fun z ↦ ‖fderiv ℝ (fderiv ℝ U) z‖ₑ
  have hD : Continuous fun p : E × ℝ ↦ D (AffineMap.homothety x p.2 p.1) :=
    ((hU.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero).eNorm.comp
      (by simp only [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]; fun_prop)
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  calc ∫⁻ y, ‖mollifier μ r hr x y * (fderiv ℝ U x v - fderiv ℝ U y v)‖ₑ ∂μ
      = ∫⁻ y in ball x r, ‖mollifier μ r hr x y * (fderiv ℝ U x v - fderiv ℝ U y v)‖ₑ ∂μ := by
        refine (setLIntegral_eq_of_support_subset fun y hy ↦ ?_).symm
        by_contra hyr
        exact hy (by simp [(mollifier_eq_zero r hr hyr).1])
    _ ≤ ∫⁻ y in ball x r, ENNReal.ofReal (r⁻¹ ^ n * K) * (ENNReal.ofReal r * ‖v‖ₑ *
          ∫⁻ t in Ioc (0 : ℝ) 1, D (AffineMap.homothety x t y)) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun y hy ↦ ?_
        rw [eNorm_mul, eNorm_sub_rev]
        gcongr
        · exact enorm_mollifier_le hK r hr x y
        refine (enorm_fderiv_apply_sub_le hU x y v).trans ?_
        gcongr
        rw [← ofReal_norm, ← dist_eq_norm]
        exact ENNReal.ofReal_le_ofReal (mem_ball.1 hy).le
    _ = ENNReal.ofReal (r⁻¹ ^ n * K) * (ENNReal.ofReal r * ‖v‖ₑ) *
          ∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y in ball x r, D (AffineMap.homothety x t y) ∂μ := by
        simp_rw [← mul_assoc]
        rw [lintegral_const_mul' _ _ (by finiteness),
          lintegral_lintegral_swap hD.measurable.aemeasurable]
    _ ≤ ENNReal.ofReal (r⁻¹ ^ n * K) * (ENNReal.ofReal r * ‖v‖ₑ) *
          ∫⁻ _t in Ioc (0 : ℝ) 1, ENNReal.ofReal (r ^ n) * μ (ball 0 1) *
            maximalFunction μ (fderiv ℝ (fderiv ℝ U)) x :=
        mul_le_mul_right (setLIntegral_mono' measurableSet_Ioc fun t ht ↦
          setLIntegral_ball_enorm_comp_homothety_le _ x hr ht.1) _
    _ = ENNReal.ofReal (r⁻¹ ^ n * K) * ENNReal.ofReal (r ^ n) * μ (ball 0 1) * ‖v‖ₑ *
          ENNReal.ofReal r * maximalFunction μ (fderiv ℝ (fderiv ℝ U)) x := by
        rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, mul_one]
        ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity),
          show r⁻¹ ^ n * K * r ^ n = K by rw [inv_pow]; field_simp]

/-- **The pointwise interpolation inequality at scale `r`**, for real-valued functions and a
direction `v`: `|DU(x) v| ≤ C ‖v‖ (r⁻¹ M U(x) + r M (D²U)(x))`. -/
private theorem exists_enorm_fderiv_apply_le_of_real (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ U : E → ℝ, ContDiff ℝ 2 U → ∀ (x v : E) {r : ℝ}, 0 < r →
      ‖fderiv ℝ U x v‖ₑ ≤ C * ‖v‖ₑ * ((ENNReal.ofReal r)⁻¹ * maximalFunction μ U x +
        ENNReal.ofReal r * maximalFunction μ (fderiv ℝ (fderiv ℝ U)) x) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_scaledBump_one (E := E) μ
  refine ⟨(ENNReal.ofReal K * μ (ball 0 1)).toNNReal, fun U hU x v r hr ↦ ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne),
    fderiv_apply_eq_neg_integral_add_integral (μ := μ) hU r hr x v]
  refine (eNorm_add_le _ _).trans ?_
  rw [eNorm_neg]
  calc _ ≤ ENNReal.ofReal K * μ (ball 0 1) * ‖v‖ₑ * (ENNReal.ofReal r)⁻¹ * maximalFunction μ U x +
        ENNReal.ofReal K * μ (ball 0 1) * ‖v‖ₑ * ENNReal.ofReal r *
          maximalFunction μ (fderiv ℝ (fderiv ℝ U)) x :=
      add_le_add (enorm_integral_fderiv_mollifier_mul_le hK0 (fun z ↦ (hK z).2) U r hr x v)
        (enorm_integral_mollifier_mul_sub_le hK0 (fun z ↦ (hK z).1) hU r hr x v)
    _ = _ := by ring

/-! ### The pointwise inequality -/

section Pointwise

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **The pointwise interpolation inequality at scale `r`.** There is a constant `C`, depending only
on `μ`, such that every `C²` map `U` from `E` to a real normed space satisfies, at every point `x`
and for every `r > 0`,

`‖DU(x)‖ ≤ C (r⁻¹ M U(x) + r M (D²U)(x))`,

where `M` is the centred Hardy–Littlewood maximal function for `μ`. -/
theorem exists_enorm_fderiv_le_maximalFunction (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ U : E → G, ContDiff ℝ 2 U → ∀ (x : E) {r : ℝ}, 0 < r →
      ‖fderiv ℝ U x‖ₑ ≤ C * ((ENNReal.ofReal r)⁻¹ * maximalFunction μ U x +
        ENNReal.ofReal r * maximalFunction μ (iteratedFDeriv ℝ 2 U) x) := by
  obtain ⟨C, hC⟩ := exists_enorm_fderiv_apply_le_of_real μ
  refine ⟨C, fun U hU x r hr ↦ ContinuousLinearMap.opENorm_le_bound _ fun v ↦ ?_⟩
  -- A norming functional `ℓ` for `DU(x) v` reduces the estimate to the real function `ℓ ∘ U`.
  obtain ⟨ℓ, hℓ1, hℓ⟩ := exists_dual_vector'' ℝ (fderiv ℝ U x v)
  have hℓ1e : ‖ℓ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hℓ1
  have hℓe (w : G) : ‖ℓ w‖ₑ ≤ ‖w‖ₑ :=
    (ContinuousLinearMap.le_opENorm ℓ w).trans (mul_le_of_le_one_left' hℓ1e)
  set L := ContinuousLinearMap.compL ℝ E G ℝ ℓ
  have hdV (y : E) : fderiv ℝ (fun z ↦ ℓ (U z)) y = L (fderiv ℝ U y) :=
    (ℓ.hasFDerivAt.comp y ((hU.differentiable two_ne_zero) y).hasFDerivAt).fderiv
  have hd2V (z : E) : ‖fderiv ℝ (fderiv ℝ fun z ↦ ℓ (U z)) z‖ₑ ≤
      ‖fderiv ℝ (fderiv ℝ U) z‖ₑ := by
    have hU1 : ContDiff ℝ 1 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
    have h2 : HasFDerivAt (fun y ↦ L (fderiv ℝ U y)) (L.comp (fderiv ℝ (fderiv ℝ U) z)) z :=
      L.hasFDerivAt.comp z ((hU1.differentiable one_ne_zero) z).hasFDerivAt
    rw [funext hdV, h2.fderiv]
    refine ContinuousLinearMap.opENorm_le_bound _ fun e ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]
    exact ((ContinuousLinearMap.opENorm_comp_le ℓ _).trans (mul_le_of_le_one_left' hℓ1e)).trans
      (ContinuousLinearMap.le_opENorm _ _)
  have h := hC (fun z ↦ ℓ (U z)) (ℓ.contDiff.comp hU) x v hr
  rw [hdV, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, hℓ] at h
  simp only [RCLike.ofReal_real_eq_id, id_eq, eNorm_norm] at h
  refine h.trans ?_
  rw [mul_right_comm]
  gcongr
  · exact maximalFunction_mono_ae (ae_of_all _ fun y ↦ hℓe (U y))
  · refine maximalFunction_mono_ae (ae_of_all _ fun z ↦ (hd2V z).trans_eq ?_)
    rw [← ofReal_norm, ← ofReal_norm, norm_fderiv_fderiv]

/-- Minimizing `a / r + r b` over `r > 0`: a bound `d ≤ a / r + r b` for every `r > 0` gives
`d ^ 2 ≤ 4 a b`. -/
private theorem sq_le_four_mul_mul_of_forall_le {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd0 : 0 ≤ d) (h : ∀ r > 0, d ≤ a / r + r * b) : d ^ 2 ≤ 4 * a * b := by
  by_contra! hlt
  have hd : 0 < d := hd0.lt_of_ne fun h0 ↦ by subst h0; nlinarith [mul_nonneg ha hb]
  rcases hb.eq_or_lt with rfl | hb'
  · have h1 := h (2 * (a + 1) / d) (by positivity)
    rw [mul_zero, add_zero, div_div_eq_mul_div] at h1
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  · have h1 := h (d / (2 * b)) (by positivity)
    have h2 : a / (d / (2 * b)) + d / (2 * b) * b = 2 * a * b / d + d / 2 := by
      field_simp
    rw [h2] at h1
    have h3 : d / 2 ≤ 2 * a * b / d := by linarith
    rw [le_div_iff₀ hd] at h3
    nlinarith

/-- **The pointwise interpolation inequality.** There is a constant `C`, depending only on `μ`,
such that every `C²` map `U` from `E` to a real normed space satisfies

`‖DU(x)‖ ^ 2 ≤ C M U(x) M (D²U)(x)`

at every point `x` where the two maximal functions are finite, for instance everywhere when `U` and
`D²U` are bounded (`TauCeti.maximalFunction_le_eLpNormEssSup`). -/
theorem exists_enorm_fderiv_sq_le_maximalFunction (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ C : ℝ≥0, ∀ U : E → G, ContDiff ℝ 2 U → ∀ x : E, maximalFunction μ U x ≠ ∞ →
      maximalFunction μ (iteratedFDeriv ℝ 2 U) x ≠ ∞ →
      ‖fderiv ℝ U x‖ₑ ^ 2 ≤
        C * maximalFunction μ U x * maximalFunction μ (iteratedFDeriv ℝ 2 U) x := by
  obtain ⟨C, hC⟩ := exists_enorm_fderiv_le_maximalFunction (G := G) μ
  refine ⟨4 * C ^ 2, fun U hU x hA hB ↦ ?_⟩
  have hCx := fun r (hr : 0 < r) ↦ hC U hU x hr
  generalize maximalFunction μ U x = A at hA hCx ⊢
  generalize maximalFunction μ (iteratedFDeriv ℝ 2 U) x = B at hB hCx ⊢
  have hreal : ‖fderiv ℝ U x‖ ^ 2 ≤ 4 * ((C : ℝ) * A.toReal) * ((C : ℝ) * B.toReal) := by
    refine sq_le_four_mul_mul_of_forall_le (by positivity) (by positivity) (norm_nonneg _)
      fun r hr ↦ ?_
    have h := hCx r hr
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_toReal hB,
      ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
    calc ‖fderiv ℝ U x‖ ≤ C * (r⁻¹ * A.toReal + r * B.toReal) := h
      _ = C * A.toReal / r + r * (C * B.toReal) := by field_simp
  calc ‖fderiv ℝ U x‖ₑ ^ 2 = ENNReal.ofReal (‖fderiv ℝ U x‖ ^ 2) := by
        rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    _ ≤ ENNReal.ofReal (4 * ((C : ℝ) * A.toReal) * ((C : ℝ) * B.toReal)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = _ := by
        rw [show 4 * ((C : ℝ) * A.toReal) * ((C : ℝ) * B.toReal) =
            ((4 * C ^ 2 : ℝ≥0) : ℝ) * A.toReal * B.toReal by push_cast; ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hA, ENNReal.ofReal_toReal hB]

end Pointwise

/-! ### The one-step interpolation inequality -/

section OneStep

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Hölder's inequality applied to the pointwise bound `‖DU‖ ^ 2 ≤ C₀ M U M (D²U)`:
`‖DU‖_{2 s} ^ 2 ≤ C₀ ‖M U‖_a ‖M (D²U)‖_b` for `1 / s = 1 / a + 1 / b`. -/
private theorem eLpNorm_fderiv_sq_le_of_forall_enorm_fderiv_sq_le {a b s : ℝ≥0∞}
    [ENNReal.HolderTriple a b s] {C₀ : ℝ≥0} {U : E → G} (hU : ContDiff ℝ 2 U)
    (hc : HasCompactSupport U)
    (hC₀ : ∀ x, ‖fderiv ℝ U x‖ₑ ^ 2 ≤
      C₀ * maximalFunction μ U x * maximalFunction μ (iteratedFDeriv ℝ 2 U) x) :
    eLpNorm (fderiv ℝ U) (s * 2) μ ^ 2 ≤
      C₀ * eLpNorm (maximalFunction μ U) a μ *
        eLpNorm (maximalFunction μ (iteratedFDeriv ℝ 2 U)) b μ := by
  have hD : Continuous (fderiv ℝ U) := hU.continuous_fderiv two_ne_zero
  have hD2 : Continuous (iteratedFDeriv ℝ 2 U) := hU.continuous_iteratedFDeriv le_rfl
  have hUfin (x : E) : maximalFunction μ U x ≠ ∞ := (maximalFunction_lt_top_of_eLpNorm_top_ne_top μ
    (hU.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top x).ne
  have hD2fin (x : E) : maximalFunction μ (iteratedFDeriv ℝ 2 U) x ≠ ∞ :=
    (maximalFunction_lt_top_of_eLpNorm_top_ne_top μ
      (hD2.memLp_of_hasCompactSupport (hc.iteratedFDeriv 2)).eLpNorm_ne_top x).ne
  -- The real values of the finite maximal functions have the same `Lᵖ` seminorms.
  have hUr (q : ℝ≥0∞) : eLpNorm (fun x ↦ (maximalFunction μ U x).toReal) q μ =
      eLpNorm (maximalFunction μ U) q μ :=
    eLpNorm_congr_eNorm_ae (measurable_maximalFunction μ U).ennreal_toReal.aestronglyMeasurable
      (measurable_maximalFunction μ U).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hUfin x),
          eNorm_eq_self])
  have hD2r (q : ℝ≥0∞) : eLpNorm (fun x ↦ (maximalFunction μ (iteratedFDeriv ℝ 2 U) x).toReal)
      q μ = eLpNorm (maximalFunction μ (iteratedFDeriv ℝ 2 U)) q μ :=
    eLpNorm_congr_eNorm_ae (measurable_maximalFunction μ _).ennreal_toReal.aestronglyMeasurable
      (measurable_maximalFunction μ _).aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hD2fin x),
          eNorm_eq_self])
  have hpt (x : E) : ‖‖fderiv ℝ U x‖ ^ (2 : ℝ)‖ ≤ ‖(C₀ : ℝ) • ((maximalFunction μ U x).toReal *
      (maximalFunction μ (iteratedFDeriv ℝ 2 U) x).toReal)‖ := by
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (hUfin x)) (hD2fin x)) (hC₀ x)
    rw [ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.coe_toReal] at h'
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), smul_eq_mul,
      Real.rpow_two, ← mul_assoc]
    exact h'
  calc eLpNorm (fderiv ℝ U) (s * 2) μ ^ 2
      = eLpNorm (fun x ↦ ‖fderiv ℝ U x‖ ^ (2 : ℝ)) s μ := by
        rw [eLpNorm_norm_rpow _ hD.aestronglyMeasurable two_pos, ENNReal.ofReal_ofNat,
          ENNReal.rpow_two]
    _ ≤ eLpNorm (fun x ↦ (C₀ : ℝ) • ((maximalFunction μ U x).toReal *
          (maximalFunction μ (iteratedFDeriv ℝ 2 U) x).toReal)) s μ :=
        eLpNorm_mono_ae (hD.norm.measurable.pow_const _).aestronglyMeasurable (ae_of_all _ hpt)
    _ = C₀ * eLpNorm (fun x ↦ (maximalFunction μ U x).toReal *
          (maximalFunction μ (iteratedFDeriv ℝ 2 U) x).toReal) s μ := by
        refine (eLpNorm_const_smul (C₀ : ℝ) _ s μ).trans ?_
        rw [Real.eNorm_of_nonneg C₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    _ ≤ C₀ * (eLpNorm (fun x ↦ (maximalFunction μ U x).toReal) a μ *
          eLpNorm (fun x ↦ (maximalFunction μ (iteratedFDeriv ℝ 2 U) x).toReal) b μ) := by
        gcongr
        exact eLpNorm_smul_le_mul_eLpNorm
          (measurable_maximalFunction μ U).ennreal_toReal.aestronglyMeasurable
          (measurable_maximalFunction μ _).ennreal_toReal.aestronglyMeasurable
    _ = _ := by rw [hUr, hD2r, mul_assoc]

/-- **The one-step interpolation inequality.** Let `1 < a, b ≤ ∞` and `1 / s = 1 / a + 1 / b`.
There is a constant `C`, depending only on `μ`, `a` and `b`, such that every compactly supported
`C²` map `U` from `E` to a real normed space satisfies

`‖DU‖_{2 s} ^ 2 ≤ C ‖U‖_a ‖D²U‖_b`.

The exponent `2 s` may be smaller than `2`. -/
theorem exists_eLpNorm_fderiv_sq_le (μ : Measure E) [μ.IsAddHaarMeasure] {a b s : ℝ≥0∞}
    (ha : 1 < a) (hb : 1 < b) [ENNReal.HolderTriple a b s] :
    ∃ C : ℝ≥0, ∀ U : E → G, ContDiff ℝ 2 U → HasCompactSupport U →
      eLpNorm (fderiv ℝ U) (s * 2) μ ^ 2 ≤
        C * eLpNorm U a μ * eLpNorm (iteratedFDeriv ℝ 2 U) b μ := by
  obtain ⟨C₀, hC₀⟩ := exists_enorm_fderiv_sq_le_maximalFunction (G := G) μ
  obtain ⟨ca, hca⟩ := exists_eLpNorm_maximalFunction_le (F := G) μ ha
  obtain ⟨cb, hcb⟩ :=
    exists_eLpNorm_maximalFunction_le (F := ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ E) G) μ hb
  refine ⟨C₀ * ca * cb, fun U hU hc ↦ ?_⟩
  have hD2 : Continuous (iteratedFDeriv ℝ 2 U) := hU.continuous_iteratedFDeriv le_rfl
  refine (eLpNorm_fderiv_sq_le_of_forall_enorm_fderiv_sq_le (a := a) (b := b) hU hc
    fun x ↦ hC₀ U hU x
    (maximalFunction_lt_top_of_eLpNorm_top_ne_top μ
      (hU.continuous.memLp_of_hasCompactSupport hc).eLpNorm_ne_top x).ne
    (maximalFunction_lt_top_of_eLpNorm_top_ne_top μ
      (hD2.memLp_of_hasCompactSupport (hc.iteratedFDeriv 2)).eLpNorm_ne_top x).ne).trans ?_
  calc (C₀ : ℝ≥0∞) * eLpNorm (maximalFunction μ U) a μ *
        eLpNorm (maximalFunction μ (iteratedFDeriv ℝ 2 U)) b μ
      ≤ C₀ * (ca * eLpNorm U a μ) * (cb * eLpNorm (iteratedFDeriv ℝ 2 U) b μ) := by
        gcongr
        · exact hca U hU.continuous.eNorm.measurable.aemeasurable
        · exact hcb _ hD2.eNorm.measurable.aemeasurable
    _ = _ := by push_cast; ring

end OneStep

end TauCeti
