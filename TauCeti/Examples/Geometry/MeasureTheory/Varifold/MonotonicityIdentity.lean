/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Geometry.MeasureTheory.Varifold.Circle
public import TauCeti.Geometry.MeasureTheory.Varifold.LineVarifold
public import TauCeti.Geometry.MeasureTheory.Varifold.MonotonicityIdentity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Checks for the monotonicity identity

Two examples in which both sides of `Euclidean.monotonicity_identity` are computed.

* *A line at distance `α > 0` from the centre.* For `V` the varifold of the line `q + ℝu`, with `u`
  a unit vector orthogonal to `q` and `‖q‖ = α`, the centre `0` and radii `0 < σ ≤ α < ρ`, the left
  side is `ρ⁻¹ · 2√(ρ² - α²)` (`weight_real_ball_lineVarifold`), and the normal term is
  `∫ α² (α² + t²)^{-3/2} dt` over `|t| < √(ρ² - α²)` (`integral_normal_lineVarifold`). The
  fundamental theorem of calculus evaluates the last integral to the left side
  (`intervalIntegral_sq_mul_sqrt_zpow`), as the identity predicts for a stationary varifold.
* *The unit circle.* For the centre `0` and radii `0 < σ ≤ 1 < ρ`, the left side is `2π / ρ`, the
  normal term is `2π` and the first variation term is `2π (1 - 1/ρ)`
  (`monotonicity_identity_circleVarifold`). This fixes the sign of the first variation term.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §17 and §40.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Metric Euclidean Filter
open scoped Distributions InnerProductSpace Interval

namespace TauCeti.Examples.MonotonicityIdentity

/-! ### A line at positive distance from the centre -/

section Line

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {q u : E} {σ ρ : ℝ}

/-- The norm of the point `q + t u` of a line, with `u` a unit vector orthogonal to `q`. -/
theorem norm_add_smul_eq_sqrt (hu : ‖u‖ = 1) (hqu : ⟪q, u⟫_ℝ = 0) (t : ℝ) :
    ‖q + t • u‖ = √(‖q‖ ^ 2 + t ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (q + t • u)), norm_add_sq_real, inner_smul_right, hqu, norm_smul,
    hu, Real.norm_eq_abs, mul_one, sq_abs]
  ring_nf

/-- The line `q + ℝu` meets the ball of radius `ρ` about `0` in the points with
`|t| < √(ρ² - ‖q‖²)`. -/
theorem norm_add_smul_lt_iff (hu : ‖u‖ = 1) (hqu : ⟪q, u⟫_ℝ = 0) (hρ : 0 < ρ) (t : ℝ) :
    ‖q + t • u‖ < ρ ↔ t ∈ Ioo (-√(ρ ^ 2 - ‖q‖ ^ 2)) √(ρ ^ 2 - ‖q‖ ^ 2) := by
  rw [norm_add_smul_eq_sqrt hu hqu, Real.sqrt_lt' hρ, mem_Ioo, ← abs_lt,
    Real.lt_sqrt (abs_nonneg t), sq_abs]
  constructor <;> intro h <;> linarith

/-- The integral in the line example, by the fundamental theorem of calculus:
`∫ α² (α² + t²)^{-3/2} dt = 2√(ρ² - α²) / ρ` over `|t| < √(ρ² - α²)`. -/
theorem intervalIntegral_sq_mul_sqrt_zpow {α : ℝ} (hα : 0 < α) (hαρ : α ≤ ρ) :
    ∫ t in -√(ρ ^ 2 - α ^ 2)..√(ρ ^ 2 - α ^ 2), √(α ^ 2 + t ^ 2) ^ (-3 : ℤ) * α ^ 2 =
      ρ⁻¹ * (2 * √(ρ ^ 2 - α ^ 2)) := by
  have hpos (t : ℝ) : 0 < α ^ 2 + t ^ 2 := by positivity
  have hsq (t : ℝ) : √(α ^ 2 + t ^ 2) ^ 2 = α ^ 2 + t ^ 2 := Real.sq_sqrt (hpos t).le
  have hd (t : ℝ) : HasDerivAt (fun t ↦ t / √(α ^ 2 + t ^ 2))
      (√(α ^ 2 + t ^ 2) ^ (-3 : ℤ) * α ^ 2) t := by
    have h : HasDerivAt (fun t : ℝ ↦ t / √(α ^ 2 + t ^ 2)) _ t := (hasDerivAt_id t).div
      ((((hasDerivAt_id t).pow 2).const_add (α ^ 2)).sqrt (hpos t).ne')
      (Real.sqrt_ne_zero'.2 (hpos t))
    convert h using 1
    have h0 : √(α ^ 2 + t ^ 2) ≠ 0 := Real.sqrt_ne_zero'.2 (hpos t)
    simp only [id, Pi.pow_apply]
    rw [zpow_neg]
    norm_cast
    field_simp
    linarith [hsq t, show t * t ^ (2 - 1) = t ^ 2 by norm_num [sq] ]
  have hc : Continuous fun t : ℝ ↦ √(α ^ 2 + t ^ 2) ^ (-3 : ℤ) * α ^ 2 :=
    ((by fun_prop : Continuous fun t : ℝ ↦ √(α ^ 2 + t ^ 2)).zpow₀ _
      fun t ↦ Or.inl (Real.sqrt_ne_zero'.2 (hpos t))).mul continuous_const
  have h1 : α ^ 2 + √(ρ ^ 2 - α ^ 2) ^ 2 = ρ ^ 2 := by
    rw [Real.sq_sqrt (by nlinarith)]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hc.intervalIntegrable _ _),
    neg_sq, h1, Real.sqrt_sq (hα.le.trans hαρ)]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The varifold of a line, carrying its own direction at every point, is stationary. -/
theorem isStationary_lineVarifold_spanLine (a : E) (hu : ‖u‖ = 1) (hu0 : u ≠ 0) :
    IsStationary (lineVarifold a u (grassmannian.spanLine ℝ u hu0)) := by
  refine isStationary_iff.2 fun X ↦ ?_
  have hline : Topology.IsClosedEmbedding fun t : ℝ ↦ a + t • u :=
    TauCeti.isClosedEmbedding_add_smul_left a hu0
  have hX : ContDiff ℝ 1 X := X.contDiff
  simp only [firstVariation_lineVarifold_apply hu0, tangentialDivergence_spanLine _ _ hu0 hu]
  have hc : HasCompactSupport fun t : ℝ ↦ X (a + t • u) :=
    X.hasCompactSupport.comp_isClosedEmbedding hline
  have hc' : HasCompactSupport fun t : ℝ ↦ fderiv ℝ X (a + t • u) :=
    (X.hasCompactSupport.fderiv (𝕜 := ℝ)).comp_isClosedEmbedding hline
  refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t : ℝ ↦ ⟪u, X (a + t • u)⟫_ℝ)
    (fun t ↦ ?_) ?_ ?_
  · have h1 : HasDerivAt (fun t : ℝ ↦ a + t • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add a
    simpa using (hasDerivAt_const t u).inner ℝ
      (((hX.differentiable one_ne_zero) _).hasFDerivAt.comp_hasDerivAt t h1)
  · refine Continuous.integrable_of_hasCompactSupport (continuous_const.inner
      (((hX.continuous_fderiv one_ne_zero).comp hline.continuous).clm_apply continuous_const)) ?_
    exact hc'.mono fun t ht h0 ↦ ht (by simp [show fderiv ℝ X (a + t • u) = 0 from h0])
  · refine Continuous.integrable_of_hasCompactSupport
      (continuous_const.inner (hX.continuous.comp hline.continuous)) ?_
    exact hc.mono fun t ht h0 ↦ ht (by simp [show X (a + t • u) = 0 from h0])

/-- The mass of the line `q + ℝu` in the ball of radius `ρ` about `0` is `2√(ρ² - ‖q‖²)`; for
`ρ ≤ ‖q‖` it is `0`. -/
theorem weight_real_ball_lineVarifold (hu : ‖u‖ = 1) (hu0 : u ≠ 0) (hqu : ⟪q, u⟫_ℝ = 0)
    (hρ : 0 < ρ) :
    (weight (lineVarifold q u (grassmannian.spanLine ℝ u hu0))).real (ball 0 ρ) =
      2 * √(ρ ^ 2 - ‖q‖ ^ 2) := by
  have hpre : (fun t : ℝ ↦ q + t • u) ⁻¹' ball 0 ρ =
      Ioo (-√(ρ ^ 2 - ‖q‖ ^ 2)) √(ρ ^ 2 - ‖q‖ ^ 2) := by
    ext t
    rw [mem_preimage, mem_ball_zero_iff, norm_add_smul_lt_iff hu hqu hρ]
  rw [measureReal_def, weight_lineVarifold, Measure.map_apply (by fun_prop) measurableSet_ball,
    hpre, Real.volume_Ioo, sub_neg_eq_add, ← two_mul, ENNReal.toReal_ofReal (by positivity)]

/-- The normal term of the monotonicity identity for the line `q + ℝu`, the centre `0` and radii
`0 < σ ≤ ‖q‖ < ρ`. -/
theorem integral_normal_lineVarifold (hu : ‖u‖ = 1) (hu0 : u ≠ 0) (hqu : ⟪q, u⟫_ℝ = 0)
    (hσq : σ ≤ ‖q‖) (hρ : 0 < ρ) :
    ∫ p in {p | σ ≤ ‖(p.1 : E) - 0‖ ∧ ‖(p.1 : E) - 0‖ < ρ}, ‖(p.1 : E) - 0‖ ^ (-((1 : ℕ) : ℤ) - 2) *
        ‖(p.1 : E) - 0 - (p.2 : E →L[ℝ] E) (p.1 - 0)‖ ^ 2
          ∂lineVarifold q u (grassmannian.spanLine ℝ u hu0) =
      ∫ t in -√(ρ ^ 2 - ‖q‖ ^ 2)..√(ρ ^ 2 - ‖q‖ ^ 2), √(‖q‖ ^ 2 + t ^ 2) ^ (-3 : ℤ) * ‖q‖ ^ 2 := by
  have hy : Continuous fun p : (⊤ : Opens E) × grassmannian ℝ E 1 ↦ (p.1 : E) - 0 :=
    (continuous_subtypeVal.comp continuous_fst).sub continuous_const
  have hS : MeasurableSet {p : (⊤ : Opens E) × grassmannian ℝ E 1 |
      σ ≤ ‖(p.1 : E) - 0‖ ∧ ‖(p.1 : E) - 0‖ < ρ} :=
    (measurableSet_le measurable_const hy.norm.measurable).inter
      (measurableSet_lt hy.norm.measurable measurable_const)
  have hF : Measurable fun p : (⊤ : Opens E) × grassmannian ℝ E 1 ↦
      ‖(p.1 : E) - 0‖ ^ (-((1 : ℕ) : ℤ) - 2) *
        ‖(p.1 : E) - 0 - (p.2 : E →L[ℝ] E) (p.1 - 0)‖ ^ 2 :=
    (hy.norm.measurable.pow_const _).mul ((hy.sub ((continuous_subtypeVal.comp
      continuous_snd).clm_apply hy)).norm.measurable.pow_const 2)
  have hpre : lineVarifoldParam q u (grassmannian.spanLine ℝ u hu0) ⁻¹'
      {p | σ ≤ ‖(p.1 : E) - 0‖ ∧ ‖(p.1 : E) - 0‖ < ρ} =
        Ioo (-√(ρ ^ 2 - ‖q‖ ^ 2)) √(ρ ^ 2 - ‖q‖ ^ 2) := by
    ext t
    rw [← norm_add_smul_lt_iff hu hqu hρ]
    simp only [mem_preimage, lineVarifoldParam_apply, sub_zero]
    refine and_iff_right (hσq.trans ?_)
    change ‖q‖ ≤ ‖q + t • u‖
    rw [norm_add_smul_eq_sqrt hu hqu]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  rw [lineVarifold_def, setIntegral_map hS hF.aestronglyMeasurable
    (continuous_lineVarifoldParam q u _).aemeasurable, hpre,
    intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg (ρ ^ 2 - ‖q‖ ^ 2)]),
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  have hP : (grassmannian.spanLine ℝ u hu0 : E →L[ℝ] E) (q + t • u) = t • u := by
    rw [grassmannian.coe_spanLine_of_norm_eq_one hu0 hu, InnerProductSpace.rankOne_apply,
      inner_add_right, real_inner_comm, hqu, inner_smul_right, real_inner_self_eq_norm_sq, hu]
    simp
  simp only [lineVarifoldParam_apply, sub_zero, hP, add_sub_cancel_right,
    norm_add_smul_eq_sqrt hu hqu]
  norm_num

/-- **The monotonicity identity for a line at distance `‖q‖` from the centre**, with both sides
evaluated: for `0 < σ ≤ ‖q‖ < ρ` the difference of the mass ratios is `ρ⁻¹ · 2√(ρ² - ‖q‖²)`, and so
is the normal term. Neither evaluation uses the identity. -/
theorem monotonicity_identity_lineVarifold (hu : ‖u‖ = 1) (hu0 : u ≠ 0) (hqu : ⟪q, u⟫_ℝ = 0)
    (hσ : 0 < σ) (hσq : σ ≤ ‖q‖) (hqρ : ‖q‖ < ρ) :
    ρ ^ (-((1 : ℕ) : ℤ)) *
          (weight (lineVarifold q u (grassmannian.spanLine ℝ u hu0))).real (ball 0 ρ) -
        σ ^ (-((1 : ℕ) : ℤ)) *
          (weight (lineVarifold q u (grassmannian.spanLine ℝ u hu0))).real (ball 0 σ) =
      ρ⁻¹ * (2 * √(ρ ^ 2 - ‖q‖ ^ 2)) ∧
    ∫ p in {p | σ ≤ ‖(p.1 : E) - 0‖ ∧ ‖(p.1 : E) - 0‖ < ρ}, ‖(p.1 : E) - 0‖ ^ (-((1 : ℕ) : ℤ) - 2) *
        ‖(p.1 : E) - 0 - (p.2 : E →L[ℝ] E) (p.1 - 0)‖ ^ 2
          ∂lineVarifold q u (grassmannian.spanLine ℝ u hu0) =
      ρ⁻¹ * (2 * √(ρ ^ 2 - ‖q‖ ^ 2)) := by
  have hq : 0 < ‖q‖ := hσ.trans_le hσq
  constructor
  · rw [weight_real_ball_lineVarifold hu hu0 hqu (hq.trans hqρ),
      weight_real_ball_lineVarifold hu hu0 hqu hσ,
      Real.sqrt_eq_zero_of_nonpos (x := σ ^ 2 - ‖q‖ ^ 2) (by nlinarith)]
    simp
  · rw [integral_normal_lineVarifold hu hu0 hqu hσq (hq.trans hqρ),
      intervalIntegral_sq_mul_sqrt_zpow hq hqρ.le]

end Line

/-! ### The unit circle -/

section Circle

open CircleVarifold

variable {σ ρ : ℝ}

/-- The mass of the circle varifold is `2π`. -/
private theorem circleVarifold_real_univ : circleVarifold.real univ = 2 * Real.pi := by
  have h : weight circleVarifold univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [weight_circleVarifold, Measure.restrict_apply_univ]
    simpa using Complex.euclideanHausdorffMeasure_sphere (0 : ℂ) (r := 1)
  rw [measureReal_def, ← weight_univ, h, ENNReal.toReal_ofReal (by positivity)]

/-- The unit circle has mass `2π` in the ball of radius `s > 1` about `0`, and mass `0` in the ball
of radius `s ≤ 1`. -/
theorem weight_real_ball_circleVarifold (s : ℝ) :
    (weight circleVarifold).real (ball 0 s) = if 1 < s then 2 * Real.pi else 0 := by
  rw [measureReal_def, weight_apply measurableSet_ball]
  split_ifs with hs
  · rw [← circleVarifold_real_univ, measureReal_def]
    congr 1
    refine measure_congr ?_
    filter_upwards [ae_norm_eq_one_and_apply_eq_zero_circleVarifold] with p hp
    exact iff_true_intro (mem_ball_zero_iff.2 (hp.1.trans_lt hs))
  · rw [measure_eq_zero_iff_ae_notMem.2, ENNReal.toReal_zero]
    filter_upwards [ae_norm_eq_one_and_apply_eq_zero_circleVarifold] with p hp h
    exact hs (hp.1.symm.trans_lt (mem_ball_zero_iff.1 h))

/-- The mean curvature vector of the unit circle is `H(y) = -y`: its first variation is
`δ[C](X) = -∫ ⟪-y, X(y)⟫ d‖[C]‖(y)`, a representation as in `Euclidean.monotonicity_identity`. -/
theorem firstVariation_circleVarifold_eq_neg_integral (X : 𝓓^{1}((⊤ : Opens ℂ), ℂ)) :
    firstVariation circleVarifold X =
      -∫ y : (⊤ : Opens ℂ), ⟪-(y : ℂ), X y⟫_ℝ ∂(weight circleVarifold).comap (↑) := by
  rw [firstVariation_circleVarifold_eq_integral]
  simp only [inner_neg_left, integral_neg, neg_neg]
  refine Eq.symm ((integral_subtype_comap (⊤ : Opens ℂ).isOpen.measurableSet
    fun y : ℂ ↦ ⟪y, X y⟫_ℝ).trans ?_)
  simp

/-- The first variation `-∫_{B_t(0)} ⟪H, y⟫ d‖[C]‖` of the truncated radial field `1_{B_t(0)} y`
along the unit circle is `2π` for `t > 1` and `0` for `t ≤ 1`. -/
theorem neg_setIntegral_inner_circleVarifold (t : ℝ) :
    -∫ y in {y : (⊤ : Opens ℂ) | ‖(y : ℂ) - 0‖ < t}, ⟪-(y : ℂ), (y : ℂ) - 0⟫_ℝ
        ∂(weight circleVarifold).comap (↑) = if 1 < t then 2 * Real.pi else 0 := by
  have hset : {y : (⊤ : Opens ℂ) | ‖(y : ℂ) - 0‖ < t} = (↑) ⁻¹' ball (0 : ℂ) t := by
    ext y
    exact (mem_ball_iff_norm (a := (0 : ℂ)) (b := (y : ℂ))).symm
  have hae : ∀ᵐ y ∂weight circleVarifold, ‖y‖ = 1 := by
    rw [weight_def, ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
    exact ae_norm_eq_one_and_apply_eq_zero_circleVarifold.mono fun p hp ↦ hp.1
  rw [← weight_real_ball_circleVarifold, ← integral_neg, hset]
  simp only [sub_zero, inner_neg_left, neg_neg, real_inner_self_eq_norm_sq]
  rw [← integral_indicator (measurable_subtypeVal measurableSet_ball)]
  refine (integral_subtype_comap (⊤ : Opens ℂ).isOpen.measurableSet
    ((ball (0 : ℂ) t).indicator fun y ↦ ‖y‖ ^ 2)).trans ?_
  rw [Opens.coe_top, setIntegral_univ, integral_indicator measurableSet_ball,
    integral_congr_ae (g := fun _ ↦ (1 : ℝ)) (ae_restrict_of_ae (hae.mono fun y hy ↦ by simp [hy]))]
  simp

/-- `∫_σ^ρ t⁻² 2π 1_{t > 1} dt = 2π (1 - ρ⁻¹)` for `0 < σ ≤ 1 < ρ`. -/
private theorem intervalIntegral_zpow_mul_ite (hσ1 : σ ≤ 1) (hρ : 1 < ρ) :
    ∫ t in σ..ρ, t ^ (-((1 : ℕ) : ℤ) - 1) * (if 1 < t then 2 * Real.pi else 0) =
      2 * Real.pi * (1 - ρ⁻¹) := by
  have h0 : EqOn (fun t : ℝ ↦ t ^ (-((1 : ℕ) : ℤ) - 1) * (if 1 < t then 2 * Real.pi else 0))
      (fun _ ↦ 0) (Ι σ 1) := fun t ht ↦ by
    rw [uIoc_of_le hσ1] at ht
    simp [ht.2.not_gt]
  have h1 : EqOn (fun t : ℝ ↦ t ^ (-((1 : ℕ) : ℤ) - 1) * (if 1 < t then 2 * Real.pi else 0))
      (fun t ↦ t ^ (-2 : ℤ) * (2 * Real.pi)) (Ι 1 ρ) := fun t ht ↦ by
    rw [uIoc_of_le hρ.le] at ht
    simp only [ht.1, ite_true]
    norm_num
  have h0ρ : (0 : ℝ) ∉ uIcc 1 ρ := by
    rw [uIcc_of_le hρ.le]
    exact fun h ↦ zero_lt_one.not_ge h.1
  have i1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-2 : ℤ) * (2 * Real.pi)) volume 1 ρ :=
    (intervalIntegral.intervalIntegrable_zpow (Or.inr h0ρ)).mul_const _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_const.congr h0.symm) (i1.congr h1.symm),
    intervalIntegral.integral_congr_ae (ae_of_all _ h0),
    intervalIntegral.integral_congr_ae (ae_of_all _ h1), intervalIntegral.integral_mul_const,
    integral_zpow (Or.inr ⟨by norm_num, h0ρ⟩)]
  norm_num
  ring

/-- **The monotonicity identity for the unit circle about its centre**, with every term evaluated.
For `0 < σ ≤ 1 < ρ` the difference of the mass ratios is `2π / ρ`, the normal term is `2π`, and the
first variation term `∫_σ^ρ t⁻² δV(1_{B_t(0)} y) dt` is `2π (1 - 1/ρ)`. So the identity holds with
its minus sign, `2π / ρ = 2π - 2π (1 - 1/ρ)`, and would fail with a plus sign. -/
theorem monotonicity_identity_circleVarifold (hσ1 : σ ≤ 1) (hρ : 1 < ρ) :
    ρ ^ (-((1 : ℕ) : ℤ)) * (weight circleVarifold).real (ball 0 ρ) -
        σ ^ (-((1 : ℕ) : ℤ)) * (weight circleVarifold).real (ball 0 σ) = 2 * Real.pi * ρ⁻¹ ∧
    ∫ p in {p | σ ≤ ‖(p.1 : ℂ) - 0‖ ∧ ‖(p.1 : ℂ) - 0‖ < ρ}, ‖(p.1 : ℂ) - 0‖ ^ (-((1 : ℕ) : ℤ) - 2) *
        ‖(p.1 : ℂ) - 0 - (p.2 : ℂ →L[ℝ] ℂ) (p.1 - 0)‖ ^ 2 ∂circleVarifold = 2 * Real.pi ∧
    ∫ t in σ..ρ, t ^ (-((1 : ℕ) : ℤ) - 1) *
        -∫ y in {y : (⊤ : Opens ℂ) | ‖(y : ℂ) - 0‖ < t}, ⟪-(y : ℂ), (y : ℂ) - 0⟫_ℝ
          ∂(weight circleVarifold).comap (↑) = 2 * Real.pi * (1 - ρ⁻¹) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [weight_real_ball_circleVarifold, weight_real_ball_circleVarifold, ite_eq_left hρ,
      ite_eq_right hσ1.not_gt]
    simp [mul_comm]
  · have hae : {p : (⊤ : Opens ℂ) × grassmannian ℝ ℂ 1 |
        σ ≤ ‖(p.1 : ℂ) - 0‖ ∧ ‖(p.1 : ℂ) - 0‖ < ρ} =ᵐ[circleVarifold] univ := by
      filter_upwards [ae_norm_eq_one_and_apply_eq_zero_circleVarifold] with p hp
      refine iff_true_intro ?_
      rw [sub_zero, hp.1]
      exact ⟨hσ1, hρ⟩
    rw [setIntegral_congr_set hae, setIntegral_univ, integral_congr_ae (g := fun _ ↦ (1 : ℝ)) ?_]
    · simpa using circleVarifold_real_univ
    · filter_upwards [ae_norm_eq_one_and_apply_eq_zero_circleVarifold] with p hp
      simp [hp.1, hp.2]
  · simp only [neg_setIntegral_inner_circleVarifold]
    exact intervalIntegral_zpow_mul_ite hσ1 hρ

end Circle

end TauCeti.Examples.MonotonicityIdentity
