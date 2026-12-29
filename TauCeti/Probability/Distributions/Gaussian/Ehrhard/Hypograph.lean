/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.Bivariate
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.Convex.Function.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Cdf.Hypograph
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.MillsRatio
import TauCeti.Probability.Distributions.Gaussian.Planar.HalfPlane
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Ehrhard's inequality for hypographs of concave functions

Write `Φ` for the standard normal distribution function and `γ` for the standard Gaussian measure
of a finite-dimensional real inner product space `F`. If `f` is concave on `s × F`, for a subset `s`
of a real vector space, then

  `x ↦ Φ⁻¹ (∫ Φ (f (x, y)) dγ(y))`

is concave on `s`. The integral is the Gaussian mass in `F × ℝ` of the hypograph of `f (x, ·)`,
so this is Ehrhard's inequality for the family of sections of the convex set
`{(x, y, r) | r ≤ f (x, y)}`. Equivalently, replacing each section by the half-line with the same
Gaussian mass turns that convex set into a convex subset of `E × ℝ`.

## Main results

* `ConcaveOn.quantile_integral_cdf_stdGaussian`: the concavity statement.
* `ConcaveOn.convex_setOf_cdf_le_measureReal_hypograph`: convexity of the Gaussian symmetral.

## Implementation notes

The case `F = ℝ` carries the analysis, and the general case follows from it by induction on the
dimension. On the line, let `a, b > 0` with `a + b = 1`, and let `f₀`, `f₁` be concave with
`a * f₀ x + b * f₁ y ≤ f (a * x + b * y)`. After a regularization, `fᵢ` is continuously
differentiable and its derivative takes every real value once. For each slope `k` there is then a
unique line of slope `k` which crosses the graph of `fᵢ` downwards, at `xᵢ(k)` say, and has the same
mass as `fᵢ` below it over `(xᵢ(k), ∞)`. Combine the two lines and the two crossing points with
weights `a` and `b`. The mass below `f` minus the mass below the combined line, both over the
half-line starting at the combined crossing point, is a nondecreasing function of `k`, by convexity
of the Gaussian hazard rate. It tends to `0` as `k → -∞`, and as `k → ∞` its limit is the difference
of the two sides of the inequality.

## References

* A. Ehrhard, *Symétrisation dans l'espace de Gauss*, Math. Scand. 53 (1983), 281–301,
  Théorèmes 3.1 and 3.2, for the inequality for convex sets. The proof given here does not use
  symmetrization.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace TauCeti.Probability

local notation "γ" => gaussianReal 0 1

/-! ### Tail masses of hypographs -/

/-- The standard Gaussian mass, in the plane, of the part of the hypograph of `f` lying over
`(x, ∞)`. -/
private noncomputable def tailMass (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioi x, cdf γ (f t) ∂γ

/-- The point `s` for which the part of the line `t ↦ c + k * t` over `(x, ∞)` is the half-line
`(s, ∞)` in the arc-length coordinate centred at the point of the line nearest to the origin. -/
private noncomputable def lineShift (x c k : ℝ) : ℝ :=
  √(1 + k ^ 2) * x + k * (c / √(1 + k ^ 2))

/-- The derivative of the tail mass under the line `t ↦ c + k * t` in the intercept `c`, that is,
the Gaussian integral of `φ (c + k * t)` over `(x, ∞)`. -/
private noncomputable def lineDensity (x c k : ℝ) : ℝ :=
  gaussianPDFReal 0 1 (c / √(1 + k ^ 2)) * (1 - cdf γ (lineShift x c k)) / √(1 + k ^ 2)

/-- The mean of `t` over `(x, ∞)` for the weight `φ (c + k * t) φ t`. -/
private noncomputable def lineMean (x c k : ℝ) : ℝ :=
  x + (gaussianHazard (lineShift x c k) - lineShift x c k) / √(1 + k ^ 2)

private theorem lineDensity_pos (x c k : ℝ) : 0 < lineDensity x c k := by
  have h := cdf_gaussianReal_lt_one 0 one_ne_zero (lineShift x c k)
  exact div_pos (mul_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (sub_pos.2 h)) (by positivity)

private theorem lt_lineMean (x c k : ℝ) : x < lineMean x c k := by
  have h : 0 < √(1 + k ^ 2) := by positivity
  exact lt_add_of_pos_right _ (div_pos (sub_pos.2 (lt_gaussianHazard _)) h)

/-- Completing the square along a line. -/
private theorem gaussianPDFReal_mul_line (c k t : ℝ) :
    gaussianPDFReal 0 1 t * gaussianPDFReal 0 1 (c + k * t) =
      gaussianPDFReal 0 1 (c / √(1 + k ^ 2)) * gaussianPDFReal 0 1 (lineShift t c k) := by
  have hN2 : √(1 + k ^ 2) ^ 2 = 1 + k ^ 2 := Real.sq_sqrt (by positivity)
  have hN : 0 < √(1 + k ^ 2) := by positivity
  unfold lineShift
  generalize √(1 + k ^ 2) = N at *
  obtain ⟨d, rfl⟩ : ∃ d, c = d * N := ⟨c / N, by field_simp⟩
  rw [mul_div_cancel_right₀ d hN.ne']
  simp only [gaussianPDFReal, mul_mul_mul_comm _ (Real.exp _), ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_one, sub_zero]
  linear_combination (t ^ 2 / 2 - d ^ 2 / 2) * hN2

private theorem hasDerivAt_lineShift (c k t : ℝ) :
    HasDerivAt (fun t ↦ lineShift t c k) √(1 + k ^ 2) t := by
  simpa [lineShift] using ((hasDerivAt_id' t).const_mul √(1 + k ^ 2)).add_const
    (k * (c / √(1 + k ^ 2)))

private theorem tendsto_lineShift_atTop (c k : ℝ) :
    Tendsto (fun t ↦ lineShift t c k) atTop atTop := by
  have hN : 0 < √(1 + k ^ 2) := by positivity
  exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hN)

private theorem integrable_mul_gaussianPDFReal_line {g : ℝ → ℝ} (hg : Integrable g γ) (c k : ℝ) :
    Integrable (fun t ↦ g t * gaussianPDFReal 0 1 (c + k * t)) γ := by
  refine hg.mul_bdd (c := (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹)
    ((measurable_gaussianPDFReal 0 1).comp (by fun_prop)).aestronglyMeasurable
      (.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
  exact gaussianPDFReal_le _ _ _

private theorem continuous_gaussianPDFReal : Continuous (gaussianPDFReal 0 1) := by
  exact continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_gaussianPDFReal 0 1 t).continuousAt

private theorem continuous_cdf_gaussian : Continuous (cdf γ) := by
  exact continuous_iff_continuousAt.2 fun t ↦
    (hasDerivAt_cdf_gaussianReal 0 one_ne_zero t).continuousAt

private theorem integrable_id_gaussian : Integrable (fun t : ℝ ↦ t) γ :=
  (memLp_id_gaussianReal 1).integrable le_rfl

/-- The integral defining `lineDensity`. -/
private theorem integral_gaussianPDFReal_line (x c k : ℝ) :
    ∫ t in Ioi x, gaussianPDFReal 0 1 (c + k * t) ∂γ = lineDensity x c k := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ gaussianPDFReal 0 1 (c / √(1 + k ^ 2)) *
      cdf γ (lineShift t c k) / √(1 + k ^ 2))
      (gaussianPDFReal 0 1 t • gaussianPDFReal 0 1 (c + k * t)) t := by
    refine ((((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp t
      (hasDerivAt_lineShift c k t)).const_mul _).div_const _).congr_deriv ?_
    rw [smul_eq_mul, gaussianPDFReal_mul_line]
    field_simp
  have hlim := ((((tendsto_cdf_atTop γ).comp (tendsto_lineShift_atTop c k)).const_mul
    (gaussianPDFReal 0 1 (c / √(1 + k ^ 2)))).div_const √(1 + k ^ 2))
  rw [setIntegral_gaussianReal_eq_setIntegral_smul one_ne_zero measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) ?_ hlim, lineDensity]
  · ring
  · have h := integrable_mul_gaussianPDFReal_line (integrable_const (1 : ℝ)) c k
    simp only [one_mul] at h
    exact ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1
      h).integrableOn

/-- The first moment of the weight whose total mass is `lineDensity`. -/
private theorem integral_mul_gaussianPDFReal_line (x c k : ℝ) :
    ∫ t in Ioi x, t * gaussianPDFReal 0 1 (c + k * t) ∂γ =
      lineDensity x c k * lineMean x c k := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ -(gaussianPDFReal 0 1 (c / √(1 + k ^ 2)) *
      (gaussianPDFReal 0 1 (lineShift t c k) +
        k * (c / √(1 + k ^ 2)) * cdf γ (lineShift t c k)) / √(1 + k ^ 2) ^ 2))
      (gaussianPDFReal 0 1 t • (t * gaussianPDFReal 0 1 (c + k * t))) t := by
    have h1 := hasDerivAt_lineShift c k t
    refine (((((hasDerivAt_gaussianPDFReal 0 1 _).comp t h1).add
      (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp t h1).const_mul _)).const_mul
        _).div_const _).neg.congr_deriv ?_
    rw [smul_eq_mul, mul_left_comm (gaussianPDFReal 0 1 t) t, gaussianPDFReal_mul_line]
    simp only [NNReal.coe_one, sub_zero, div_one]
    field_simp
    simp only [lineShift]
    field_simp
    ring
  have hs := tendsto_lineShift_atTop c k
  have hlim := (((((tendsto_gaussianPDFReal_cocompact 0 1).mono_left atTop_le_cocompact).comp
    hs).add (((tendsto_cdf_atTop γ).comp hs).const_mul (k * (c / √(1 + k ^ 2))))).const_mul
      (gaussianPDFReal 0 1 (c / √(1 + k ^ 2)))).div_const (√(1 + k ^ 2) ^ 2) |>.neg
  rw [setIntegral_gaussianReal_eq_setIntegral_smul one_ne_zero measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) ?_ hlim, lineDensity, lineMean,
    ← gaussianHazard_mul_one_sub_cdf (lineShift x c k)]
  · simp only [lineShift]
    field_simp
    ring
  · exact ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1
      (integrable_mul_gaussianPDFReal_line integrable_id_gaussian c k)).integrableOn

private theorem integrable_cdf {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : AEMeasurable f μ) : Integrable (fun x ↦ cdf γ (f x)) μ := by
  refine .of_bound ((monotone_cdf γ).measurable.comp_aemeasurable hf).aestronglyMeasurable 1
    (.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
  exact cdf_le_one _ _

private theorem integral_cdf_pos {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NeZero μ] {f : α → ℝ} (hf : AEMeasurable f μ) :
    0 < ∫ x, cdf γ (f x) ∂μ := by
  rw [integral_pos_iff_support_of_nonneg (fun x ↦ cdf_nonneg _ _) (integrable_cdf hf)]
  have : Function.support (fun x ↦ cdf γ (f x)) = univ :=
    eq_univ_of_forall fun x ↦ (cdf_gaussianReal_pos 0 one_ne_zero (f x)).ne'
  rw [this]
  exact Measure.measure_univ_pos.2 (NeZero.ne μ)

/-- The Gaussian mass of a hypograph over a probability space is neither `0` nor `1`. -/
private theorem integral_cdf_mem_Ioo {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : AEMeasurable f μ) :
    ∫ x, cdf γ (f x) ∂μ ∈ Ioo 0 1 := by
  refine ⟨integral_cdf_pos hf, ?_⟩
  have h := integral_cdf_pos (μ := μ) hf.neg
  simp only [Pi.neg_apply, cdf_gaussianReal_zero_one_neg] at h
  rw [integral_sub (integrable_const _) (integrable_cdf hf)] at h
  simpa using h

private theorem tailMass_mem_Icc {f : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    tailMass f x ∈ Icc 0 (1 - cdf γ x) := by
  refine ⟨integral_nonneg fun t ↦ cdf_nonneg _ _, ?_⟩
  calc tailMass f x ≤ ∫ _ in Ioi x, (1 : ℝ) ∂γ :=
        integral_mono (integrable_cdf hf.aemeasurable) (integrable_const _)
          fun t ↦ cdf_le_one _ _
    _ = 1 - cdf γ x := by
        rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic]
        simp

/-- The mass that the tail over `(x, ∞)` omits is at most `Φ x`. -/
private theorem integral_sub_tailMass_mem_Icc {f : ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    ∫ t, cdf γ (f t) ∂γ - tailMass f x ∈ Icc 0 (cdf γ x) := by
  have h : ∫ t, cdf γ (f t) ∂γ - tailMass f x = ∫ t in Iic x, cdf γ (f t) ∂γ := by
    rw [tailMass, ← integral_add_compl (measurableSet_Iic (a := x))
      (integrable_cdf hf.aemeasurable), compl_Iic, add_sub_cancel_right]
  rw [h]
  refine ⟨integral_nonneg fun t ↦ cdf_nonneg _ _, ?_⟩
  calc ∫ t in Iic x, cdf γ (f t) ∂γ ≤ ∫ _ in Iic x, (1 : ℝ) ∂γ :=
        integral_mono (integrable_cdf hf.aemeasurable) (integrable_const _)
          fun t ↦ cdf_le_one _ _
    _ = cdf γ x := by simp [cdf_eq_real]

private theorem tendsto_tailMass_atBot {f : ℝ → ℝ} (hf : Measurable f) :
    Tendsto (tailMass f) atBot (𝓝 (∫ t, cdf γ (f t) ∂γ)) := by
  have h := squeeze_zero (fun x ↦ (integral_sub_tailMass_mem_Icc hf x).1)
    (fun x ↦ (integral_sub_tailMass_mem_Icc hf x).2) (tendsto_cdf_atBot γ)
  simpa using h.const_sub (∫ t, cdf γ (f t) ∂γ)

/-- The mass of the half-plane below the line `t ↦ c + k * t`. -/
private theorem integral_cdf_line (c k : ℝ) :
    ∫ t, cdf γ (c + k * t) ∂γ = cdf γ (c / √(1 + k ^ 2)) := by
  have h := measureReal_prod_gaussianReal_halfPlane (-k) c
  have h' := Measure.real_prod_hypograph γ γ MeasurableSet.univ (f := fun t ↦ c + k * t)
    ((monotone_cdf γ).measurable.comp (by fun_prop)).aemeasurable
  rw [neg_sq] at h
  rw [← h, ← setIntegral_univ, ← h']
  congr 1
  ext z
  simp only [mem_univ, true_and, mem_ofPred_eq]
  constructor <;> intro hz <;> linarith

private theorem hasDerivAt_tailMass {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (tailMass f) (-(gaussianPDFReal 0 1 x * cdf γ (f x))) x := by
  have h : tailMass f = fun x ↦ ∫ t in Ioi x, gaussianPDFReal 0 1 t • cdf γ (f t) :=
    funext fun x ↦ setIntegral_gaussianReal_eq_setIntegral_smul one_ne_zero measurableSet_Ioi _
  rw [h]
  have hc : Continuous fun t ↦ gaussianPDFReal 0 1 t • cdf γ (f t) :=
    continuous_gaussianPDFReal.smul (continuous_cdf_gaussian.comp hf)
  exact ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1
    (integrable_cdf hf.measurable.aemeasurable)).integrableOn.hasDerivAt_integral_Ioi
      hc.continuousAt (sub_one_lt x)

/-- The tail mass under a line is differentiable in its intercept and slope. -/
private theorem hasFDerivAt_tailMass_line (x : ℝ) (p : ℝ × ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ tailMass (fun t ↦ p.1 + p.2 * t) x)
      (lineDensity x p.1 p.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ +
        lineMean x p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have hid := integrable_id_gaussian
  have hφ := continuous_gaussianPDFReal
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := (γ).restrict (Ioi x)) (𝕜 := ℝ)
    (s := univ) (x₀ := p) (F := fun (p : ℝ × ℝ) t ↦ cdf γ (p.1 + p.2 * t))
    (F' := fun p t ↦ gaussianPDFReal 0 1 (p.1 + p.2 * t) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ + t • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (bound := fun t ↦ (√(2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ * (1 + |t|)) univ_mem
    (.of_forall fun p ↦ (integrable_cdf (by fun_prop)).aestronglyMeasurable)
    (integrable_cdf (by fun_prop))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (.of_forall fun t p _ ↦ ?_)
    ((((integrable_const 1).add hid.abs).const_mul _).restrict)
    (.of_forall fun t p _ ↦ (hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp_hasFDerivAt p
      (hasFDerivAt_fst.add (hasFDerivAt_snd.mul_const t)))
  · refine h.congr_fderiv ?_
    have h1 : Integrable (fun t ↦ gaussianPDFReal 0 1 (p.1 + p.2 * t)) ((γ).restrict (Ioi x)) := by
      simpa using (integrable_mul_gaussianPDFReal_line (integrable_const (1 : ℝ)) p.1 p.2).restrict
    have h2 := (integrable_mul_gaussianPDFReal_line hid p.1 p.2).restrict (s := Ioi x)
    simp only [smul_add, smul_smul, mul_comm (gaussianPDFReal 0 1 _)]
    rw [integral_add (h1.smul_const _) (h2.smul_const _), integral_smul_const,
      integral_smul_const, integral_gaussianPDFReal_line, integral_mul_gaussianPDFReal_line]
  · rw [norm_smul, Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]
    refine mul_le_mul (gaussianPDFReal_le _ _ _) ?_ (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.opNorm_le_bound _
      zero_le_one fun v ↦ by simpa using norm_fst_le v) ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg t) (ContinuousLinearMap.opNorm_le_bound _
      zero_le_one fun v ↦ by simpa using norm_snd_le v)

private theorem continuous_lineShift :
    Continuous fun q : ℝ × ℝ × ℝ ↦ lineShift q.1 q.2.1 q.2.2 := by
  unfold lineShift
  fun_prop (disch := intro; positivity)

private theorem continuous_lineDensity :
    Continuous fun q : ℝ × ℝ × ℝ ↦ lineDensity q.1 q.2.1 q.2.2 := by
  have hφ := continuous_gaussianPDFReal
  have hΦ := continuous_cdf_gaussian
  have hs := continuous_lineShift
  unfold lineDensity
  fun_prop (disch := intro; positivity)

private theorem continuous_lineMean :
    Continuous fun q : ℝ × ℝ × ℝ ↦ lineMean q.1 q.2.1 q.2.2 := by
  have hh : Continuous gaussianHazard :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_gaussianHazard t).continuousAt
  have hs := continuous_lineShift
  unfold lineMean
  fun_prop (disch := intro; positivity)

/-- The derivative of the tail mass under a moving line over a moving half-line. -/
private theorem hasDerivAt_tailMass_line {x c k : ℝ → ℝ} {x' c' k' s : ℝ}
    (hx : HasDerivAt x x' s) (hc : HasDerivAt c c' s) (hk : HasDerivAt k k' s) :
    HasDerivAt (fun s ↦ tailMass (fun t ↦ c s + k s * t) (x s))
      (-(gaussianPDFReal 0 1 (x s) * cdf γ (c s + k s * x s)) * x' +
        lineDensity (x s) (c s) (k s) * (c' + lineMean (x s) (c s) (k s) * k')) s := by
  have hφ := continuous_gaussianPDFReal
  have hΦ := continuous_cdf_gaussian
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (x s, (c s, k s)))
    (f := fun (x : ℝ) (p : ℝ × ℝ) ↦ tailMass (fun t ↦ p.1 + p.2 * t) x)
    (f₁ := fun x p ↦ ContinuousLinearMap.toSpanSingleton ℝ
      (-(gaussianPDFReal 0 1 x * cdf γ (p.1 + p.2 * x))))
    (f₂ := fun x p ↦ lineDensity x p.1 p.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ +
        lineMean x p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ))
    (.of_forall fun v ↦ (hasDerivAt_tailMass (by fun_prop) v.1).hasFDerivAt)
    (.of_forall fun v ↦ hasFDerivAt_tailMass_line v.1 v.2)
    (Continuous.continuousAt ?_) (Continuous.continuousAt ?_)
  · refine (h.hasFDerivAt.comp_hasDerivAt s (hx.prodMk (hc.prodMk hk))).congr_deriv ?_
    simp [Function.HasUncurry.uncurry]
    ring
  · refine ContinuousLinearMap.toSpanSingletonCLE.continuous.comp ?_
    fun_prop
  · exact continuous_lineDensity.smul
      (continuous_const.add (continuous_lineMean.smul continuous_const))

/-! ### Lines with the same tail mass as a concave function -/

/-- `f` has the continuous strictly decreasing derivative `f'`, which runs through every real
slope. -/
private structure IsSteepConcave (f f' : ℝ → ℝ) : Prop where
  hasDerivAt (x : ℝ) : HasDerivAt f (f' x) x
  continuous_deriv : Continuous f'
  strictAnti_deriv : StrictAnti f'
  tendsto_deriv_atBot : Tendsto f' atBot atTop
  tendsto_deriv_atTop : Tendsto f' atTop atBot

variable {f f' : ℝ → ℝ}

private theorem IsSteepConcave.continuous (h : IsSteepConcave f f') : Continuous f := by
  exact continuous_iff_continuousAt.2 fun x ↦ (h.hasDerivAt x).continuousAt

/-- The tail mass of `f` over `(x, ∞)` minus the tail mass under the line of slope `k` that meets
the graph of `f` over `x`. -/
private noncomputable def lineGap (f : ℝ → ℝ) (k x : ℝ) : ℝ :=
  tailMass f x - tailMass (fun t ↦ f x - k * x + k * t) x

private theorem IsSteepConcave.hasDerivAt_lineGap (h : IsSteepConcave f f') (k x : ℝ) :
    HasDerivAt (lineGap f k) ((k - f' x) * lineDensity x (f x - k * x) k) x := by
  refine ((hasDerivAt_tailMass h.continuous x).sub (hasDerivAt_tailMass_line (hasDerivAt_id' x)
    ((h.hasDerivAt x).sub ((hasDerivAt_id' x).const_mul k)) (hasDerivAt_const x k))).congr_deriv ?_
  simp only [Pi.sub_apply, sub_add_cancel]
  ring

private theorem hasDerivAt_lineGap_slope (f : ℝ → ℝ) (k x : ℝ) :
    HasDerivAt (fun k ↦ lineGap f k x)
      (lineDensity x (f x - k * x) k * (x - lineMean x (f x - k * x) k)) k := by
  refine ((hasDerivAt_const k (tailMass f x)).sub (hasDerivAt_tailMass_line (hasDerivAt_const k x)
    (((hasDerivAt_id' k).mul_const x).const_sub (f x)) (hasDerivAt_id' k))).congr_deriv ?_
  ring

private theorem abs_tailMass_sub_le {f g : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (x : ℝ) :
    |tailMass f x - tailMass g x| ≤ 1 - cdf γ x := by
  have h1 := tailMass_mem_Icc hf x
  have h2 := tailMass_mem_Icc hg x
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

private theorem tendsto_one_sub_cdf : Tendsto (fun x ↦ 1 - cdf γ x) atTop (𝓝 0) := by
  simpa using (tendsto_cdf_atTop γ).const_sub 1

private theorem tendsto_lineGap_atTop (hf : Measurable f) (k : ℝ) :
    Tendsto (lineGap f k) atTop (𝓝 0) := by
  exact squeeze_zero_norm (fun x ↦ abs_tailMass_sub_le hf (by fun_prop) x) tendsto_one_sub_cdf

private theorem IsSteepConcave.tendsto_sub_mul_atBot (h : IsSteepConcave f f') (k : ℝ) :
    Tendsto (fun x ↦ f x - k * x) atBot atBot := by
  obtain ⟨R, hR⟩ := eventually_atBot.1 (h.tendsto_deriv_atBot.eventually_ge_atTop (k + 1))
  have hmono : MonotoneOn (fun x ↦ f x - (k + 1) * x) (Iic R) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Iic R)
      (fun x _ ↦ (h.hasDerivAt x).sub ((hasDerivAt_id' x).const_mul (k + 1)))
      fun x hx ↦ by
        have := hR x (interior_subset hx)
        linarith
  refine tendsto_atBot_mono' _ ?_
    (tendsto_atBot_add_const_right _ (f R - (k + 1) * R) tendsto_id)
  filter_upwards [eventually_le_atBot R] with x hx
  have := hmono hx self_mem_Iic hx
  simp only [id_eq] at this ⊢
  linarith

private theorem IsSteepConcave.tendsto_lineGap_atBot (h : IsSteepConcave f f') (k : ℝ) :
    Tendsto (lineGap f k) atBot (𝓝 (∫ t, cdf γ (f t) ∂γ)) := by
  have h1 : Tendsto (fun x ↦ tailMass (fun t ↦ f x - k * x + k * t) x) atBot (𝓝 0) := by
    refine squeeze_zero (fun x ↦ (tailMass_mem_Icc (by fun_prop) x).1) (fun x ↦ ?_)
      ((tendsto_cdf_atBot γ).comp ((h.tendsto_sub_mul_atBot k).atBot_div_const
        (show 0 < √(1 + k ^ 2) by positivity)))
    rw [Function.comp_apply, ← integral_cdf_line]
    exact sub_nonneg.1 (integral_sub_tailMass_mem_Icc (by fun_prop) x).1
  have h2 := (tendsto_tailMass_atBot h.continuous.measurable).sub h1
  rwa [sub_zero] at h2

/-- `lineGap f k` strictly decreases up to the point where `f` has slope `k`, and is negative from
there on. -/
private theorem IsSteepConcave.exists_critical (h : IsSteepConcave f f') (k : ℝ) :
    ∃ y, f' y = k ∧ StrictAntiOn (lineGap f k) (Iic y) ∧ ∀ x, y ≤ x → lineGap f k x < 0 := by
  obtain ⟨y, hy⟩ := h.continuous_deriv.surjective' h.tendsto_deriv_atBot h.tendsto_deriv_atTop k
  refine ⟨y, hy, ?_, fun x hx ↦ ?_⟩
  · refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic y)
      (fun x _ ↦ (h.hasDerivAt_lineGap k x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (h.hasDerivAt_lineGap k x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Iic] at hx
    have := h.strictAnti_deriv hx
    exact mul_neg_of_neg_of_pos (by linarith) (lineDensity_pos _ _ _)
  · have hmono : StrictMonoOn (lineGap f k) (Ici y) := by
      refine strictMonoOn_of_hasDerivAt_pos (convex_Ici y) (fun x _ ↦ h.hasDerivAt_lineGap k x)
        fun x hx ↦ ?_
      rw [interior_Ici] at hx
      have := h.strictAnti_deriv hx
      exact mul_pos (by linarith) (lineDensity_pos _ _ _)
    refine (hmono hx (show y ≤ x + 1 by linarith) (lt_add_one x)).trans_le ?_
    refine ge_of_tendsto (tendsto_lineGap_atTop h.continuous.measurable k) ?_
    filter_upwards [eventually_ge_atTop (x + 1)] with z hz
    exact hmono.monotoneOn (show y ≤ x + 1 by linarith) (show y ≤ z by linarith) hz

/-- For every slope `k` some line of slope `k`, the *balancing line*, crosses the graph of `f`
downwards at a point `x` beyond which it carries the same mass as `f`. -/
private theorem IsSteepConcave.exists_lineGap_eq_zero (h : IsSteepConcave f f') (k : ℝ) :
    ∃ x, k < f' x ∧ lineGap f k x = 0 := by
  obtain ⟨y, hy, -, hneg⟩ := h.exists_critical k
  have hpos : 0 < ∫ t, cdf γ (f t) ∂γ := integral_cdf_pos h.continuous.measurable.aemeasurable
  obtain ⟨x, hx, hxy⟩ := (((h.tendsto_lineGap_atBot k).eventually_const_lt hpos).and
    (eventually_le_atBot y)).exists
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hxy
    (fun x _ ↦ (h.hasDerivAt_lineGap k x).continuousAt.continuousWithinAt)
    ⟨(hneg y le_rfl).le, hx.le⟩
  refine ⟨z, ?_, hz0⟩
  rw [← hy]
  refine h.strictAnti_deriv (lt_of_le_of_ne hz.2 fun hzy ↦ ?_)
  exact (hneg z hzy.ge).ne hz0

private theorem IsSteepConcave.lt_of_lineGap_lt (h : IsSteepConcave f f') {k x y : ℝ}
    (hx : 0 ≤ lineGap f k x) (hy : k < f' y) (hxy : lineGap f k y < lineGap f k x) : x < y := by
  obtain ⟨z, hz, hanti, hneg⟩ := h.exists_critical k
  have hxz : x < z := not_le.1 fun hzx ↦ (hneg x hzx).not_ge hx
  have hyz : y < z := h.strictAnti_deriv.lt_iff_gt.1 (hz.trans_lt hy)
  exact (hanti.lt_iff_gt hyz.le hxz.le).1 hxy

private theorem IsSteepConcave.eq_of_lineGap_eq_zero (h : IsSteepConcave f f') {k x y : ℝ}
    (hx : k < f' x) (hx0 : lineGap f k x = 0) (hy : k < f' y) (hy0 : lineGap f k y = 0) :
    x = y := by
  obtain ⟨z, hz, hanti, -⟩ := h.exists_critical k
  have hxz : x < z := h.strictAnti_deriv.lt_iff_gt.1 (hz.trans_lt hx)
  have hyz : y < z := h.strictAnti_deriv.lt_iff_gt.1 (hz.trans_lt hy)
  exact hanti.injOn hxz.le hyz.le (hx0.trans hy0.symm)

/-- The crossing point is a differentiable function of the slope. -/
private theorem IsSteepConcave.differentiableAt_root (h : IsSteepConcave f f') {X : ℝ → ℝ}
    (hX : ∀ k, k < f' (X k)) (hX0 : ∀ k, lineGap f k (X k) = 0) (k : ℝ) :
    DifferentiableAt ℝ X k := by
  have hc := h.continuous
  have hc' := h.continuous_deriv
  have hq : Continuous fun v : ℝ × ℝ ↦ (v.2, f v.2 - v.1 * v.2, v.1) := by fun_prop
  have hD := continuous_lineDensity.comp hq
  have hM := continuous_lineMean.comp hq
  have df₁ (v : ℝ × ℝ) := (hasDerivAt_lineGap_slope f v.1 v.2).hasFDerivAt
  have df₂ (v : ℝ × ℝ) := (h.hasDerivAt_lineGap v.1 v.2).hasFDerivAt
  have cf₁ : ContinuousAt ↿(fun k x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ
      (lineDensity x (f x - k * x) k * (x - lineMean x (f x - k * x) k))) (k, X k) :=
    (ContinuousLinearMap.toSpanSingletonCLE.continuous.comp
      (hD.mul (continuous_snd.sub hM))).continuousAt
  have cf₂ : ContinuousAt ↿(fun k x : ℝ ↦ ContinuousLinearMap.toSpanSingleton ℝ
      ((k - f' x) * lineDensity x (f x - k * x) k)) (k, X k) :=
    (ContinuousLinearMap.toSpanSingletonCLE.continuous.comp
      ((continuous_fst.sub (hc'.comp continuous_snd)).mul hD)).continuousAt
  have hinv := ContinuousLinearMap.isInvertible_toSpanSingleton_iff.2
    (mul_ne_zero (sub_neg.2 (hX k)).ne (lineDensity_pos (X k) (f (X k) - k * X k) k).ne')
  have e₁ := Eventually.of_forall (f := 𝓝 (k, X k)) df₁
  have e₂ := Eventually.of_forall (f := 𝓝 (k, X k)) df₂
  have hψ := hasStrictFDerivAt_implicitFunctionOfBivariate e₁ e₂ cf₁ cf₂ hinv
  have ht := tendsto_implicitFunctionOfBivariate e₁ e₂ cf₁ cf₂ hinv
  have he := eventually_apply_implicitFunctionOfBivariate e₁ e₂ cf₁ cf₂ hinv
  refine hψ.hasFDerivAt.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [he, tendsto_id.eventually_lt ((hc'.tendsto _).comp ht) (hX k)] with j h1 h2
  exact h.eq_of_lineGap_eq_zero (hX j) (hX0 j) h2 (h1.trans (hX0 k))

/-- As the slope increases the crossing point moves left, and the intercept of the balancing line
has derivative `-lineMean`. -/
private theorem IsSteepConcave.hasDerivAt_root (h : IsSteepConcave f f') {X : ℝ → ℝ}
    (hX : ∀ k, k < f' (X k)) (hX0 : ∀ k, lineGap f k (X k) = 0) (k : ℝ) :
    ∃ X' ≤ 0, HasDerivAt X X' k ∧ HasDerivAt (fun k ↦ f (X k) - k * X k)
      (-lineMean (X k) (f (X k) - k * X k) k) k := by
  have hd := (h.differentiableAt_root hX hX0 k).hasDerivAt
  have hc := ((h.hasDerivAt (X k)).comp k hd).sub ((hasDerivAt_id' k).mul hd)
  have h1 := (((hasDerivAt_tailMass h.continuous (X k)).comp k hd).sub
    (hasDerivAt_tailMass_line hd hc (hasDerivAt_id' k))).unique
      ((hasDerivAt_const k (0 : ℝ)).congr_of_eventuallyEq (.of_forall hX0))
  simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, sub_add_cancel, one_mul,
    mul_one] at h1
  have h2 : lineDensity (X k) (f (X k) - k * X k) k *
      (f' (X k) * deriv X k - (X k + k * deriv X k) +
        lineMean (X k) (f (X k) - k * X k) k) = 0 := by linear_combination -h1
  have h3 := (mul_eq_zero.1 h2).resolve_left (lineDensity_pos _ _ _).ne'
  have h4 := lt_lineMean (X k) (f (X k) - k * X k) k
  refine ⟨deriv X k, ?_, hd, hc.congr_deriv ?_⟩
  · by_contra! hpos
    nlinarith [mul_pos (sub_pos.2 (hX k)) hpos]
  · linear_combination h3

private theorem IsSteepConcave.tendsto_root_atTop (h : IsSteepConcave f f') {X : ℝ → ℝ}
    (hX : ∀ k, k < f' (X k)) : Tendsto X atTop atBot := by
  refine tendsto_atBot.2 fun R ↦ ?_
  filter_upwards [eventually_ge_atTop (f' R)] with k hk
  exact (h.strictAnti_deriv.lt_iff_gt.1 (hk.trans_lt (hX k))).le

private theorem IsSteepConcave.tendsto_root_atBot (h : IsSteepConcave f f') {X : ℝ → ℝ}
    (hX : ∀ k, k < f' (X k)) (hX0 : ∀ k, lineGap f k (X k) = 0) : Tendsto X atBot atTop := by
  refine tendsto_atTop.2 fun R ↦ ?_
  have h1 : Tendsto (fun k ↦ tailMass (fun t ↦ f R - k * R + k * t) R) atBot (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (l := atBot)
      (μ := (γ).restrict (Ioi R)) (F := fun k t ↦ cdf γ (f R - k * R + k * t)) (f := fun _ ↦ 0)
      (fun _ ↦ 1) (.of_forall fun k ↦ (integrable_cdf (by fun_prop)).aestronglyMeasurable)
      (.of_forall fun k ↦ .of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (cdf_nonneg _ _)]; exact cdf_le_one _ _)
      (integrable_const _) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦ ?_))
    · simpa [tailMass] using this
    · refine (tendsto_cdf_atBot γ).comp ?_
      have := tendsto_atBot_add_const_left atBot (f R)
        (tendsto_id.atBot_mul_const (sub_pos.2 (show R < t from ht)))
      refine this.congr fun k ↦ ?_
      simp only [id_eq]
      ring
  have : NeZero ((γ).restrict (Ioi R)) := ⟨by
    rw [Ne, Measure.restrict_eq_zero]
    exact fun h0 ↦ by simpa using gaussianReal_absolutelyContinuous' 0 one_ne_zero h0⟩
  have hpos : 0 < tailMass f R := integral_cdf_pos h.continuous.measurable.aemeasurable
  have h2 := h1.const_sub (tailMass f R)
  rw [sub_zero] at h2
  filter_upwards [h2.eventually_const_lt hpos] with k hk
  exact (h.lt_of_lineGap_lt hk.le (hX k) ((hX0 k).trans_lt hk)).le

private theorem tendsto_cdf_intercept_sub_tailMass {l : Filter ℝ} {z c : ℝ → ℝ}
    (hz : Tendsto z l atBot) :
    Tendsto (fun k ↦ cdf γ (c k / √(1 + k ^ 2)) - tailMass (fun t ↦ c k + k * t) (z k)) l
      (𝓝 0) := by
  simp only [← integral_cdf_line]
  exact squeeze_zero (fun k ↦ (integral_sub_tailMass_mem_Icc (by fun_prop) _).1)
    (fun k ↦ (integral_sub_tailMass_mem_Icc (by fun_prop) _).2) ((tendsto_cdf_atBot γ).comp hz)

private theorem continuousAt_quantile_gaussian {u : ℝ} (hu : u ∈ Ioo 0 1) :
    ContinuousAt (γ).quantile u := by
  exact (hasDerivAt_quantile_gaussianReal (m := 0) 1 hu).continuousAt

/-- The balancing lines of slope `k → ∞` tend, after normalization, to the half-plane with the
mass of the hypograph of `f`. -/
private theorem IsSteepConcave.tendsto_intercept (h : IsSteepConcave f f') {X : ℝ → ℝ}
    (hX : ∀ k, k < f' (X k)) (hX0 : ∀ k, lineGap f k (X k) = 0) :
    Tendsto (fun k ↦ (f (X k) - k * X k) / √(1 + k ^ 2)) atTop
      (𝓝 ((γ).quantile (∫ t, cdf γ (f t) ∂γ))) := by
  have hX' := h.tendsto_root_atTop hX
  have h1 := (tendsto_cdf_intercept_sub_tailMass (c := fun k ↦ f (X k) - k * X k) hX').add
    ((tendsto_tailMass_atBot h.continuous.measurable).comp hX')
  rw [zero_add] at h1
  have h2 := (continuousAt_quantile_gaussian
    (integral_cdf_mem_Ioo h.continuous.measurable.aemeasurable)).tendsto.comp h1
  refine h2.congr fun k ↦ ?_
  have h3 : tailMass f (X k) = tailMass (fun t ↦ f (X k) - k * X k + k * t) (X k) :=
    sub_eq_zero.1 (hX0 k)
  simp only [Function.comp_apply, h3, sub_add_cancel]
  exact quantile_cdf_gaussianReal (m := 0) one_ne_zero _

/-! ### Combining two families of lines -/

private theorem lineShift_combo {a b : ℝ} (x y c d k : ℝ) :
    lineShift (a * x + b * y) (a * c + b * d) k = a * lineShift x c k + b * lineShift y d k := by
  simp only [lineShift]
  ring

/-- `lineMean` is convex in the base point and the intercept, because the hazard rate is convex. -/
private theorem lineMean_combo_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y c d k : ℝ) :
    lineMean (a * x + b * y) (a * c + b * d) k ≤ a * lineMean x c k + b * lineMean y d k := by
  have h := strictConvexOn_gaussianHazard.convexOn.2 (mem_univ (lineShift x c k))
    (mem_univ (lineShift y d k)) ha hb hab
  simp only [smul_eq_mul, ← lineShift_combo] at h
  have hN : 0 < √(1 + k ^ 2) := by positivity
  have h' := div_le_div_of_nonneg_right h hN.le
  simp only [lineMean]
  have h3 := lineShift_combo (a := a) (b := b) x y c d k
  rw [sub_div, sub_div, sub_div, h3]
  rw [h3] at h'
  linear_combination h'

/-- If balancing lines `t ↦ c k + k * t` and `t ↦ d k + k * t` are combined at the combined
crossing point, the excess of the tail mass of `f` over that of the combined line has a nonnegative
derivative in the slope. -/
private theorem exists_nonneg_hasDerivAt_combo (hf : Continuous f) {a b k X' Y' : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a + b = 1) {X Y c d : ℝ → ℝ} (hX' : X' ≤ 0) (hY' : Y' ≤ 0)
    (hX : HasDerivAt X X' k) (hY : HasDerivAt Y Y' k)
    (hc : HasDerivAt c (-lineMean (X k) (c k) k) k) (hd : HasDerivAt d (-lineMean (Y k) (d k) k) k)
    (h : a * (c k + k * X k) + b * (d k + k * Y k) ≤ f (a * X k + b * Y k)) :
    ∃ E' ≥ 0, HasDerivAt (fun k ↦ tailMass f (a * X k + b * Y k) -
      tailMass (fun t ↦ a * c k + b * d k + k * t) (a * X k + b * Y k)) E' k := by
  have hz := (hX.const_mul a).add (hY.const_mul b)
  refine ⟨_, ?_, ((hasDerivAt_tailMass hf _).comp k hz).sub
    (hasDerivAt_tailMass_line hz ((hc.const_mul a).add (hd.const_mul b)) (hasDerivAt_id' k))⟩
  have h1 : cdf γ (a * c k + b * d k + k * (a * X k + b * Y k)) ≤ cdf γ (f (a * X k + b * Y k)) :=
    monotone_cdf γ (le_of_eq_of_le (by ring) h)
  have h2 := lineMean_combo_le ha hb hab (X k) (Y k) (c k) (d k) k
  have h3 : a * X' + b * Y' ≤ 0 := by nlinarith
  have h4 := mul_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 (a * X k + b * Y k))
    (neg_nonneg.2 h3)) (sub_nonneg.2 h1)
  have h5 := mul_nonneg (lineDensity_pos (a * X k + b * Y k) (a * c k + b * d k) k).le
    (sub_nonneg.2 h2)
  change 0 ≤ _
  simp only [Pi.add_apply]
  linear_combination h4 + h5

/-- The functional inequality for steep concave functions. -/
private theorem IsSteepConcave.cdf_combo_le {f₀ f₀' f₁ f₁' : ℝ → ℝ} (h₀ : IsSteepConcave f₀ f₀')
    (h₁ : IsSteepConcave f₁ f₁') (hf : Continuous f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (h : ∀ x y, a * f₀ x + b * f₁ y ≤ f (a * x + b * y)) :
    cdf γ (a * (γ).quantile (∫ t, cdf γ (f₀ t) ∂γ) +
      b * (γ).quantile (∫ t, cdf γ (f₁ t) ∂γ)) ≤ ∫ t, cdf γ (f t) ∂γ := by
  choose X hX hX0 using h₀.exists_lineGap_eq_zero
  choose Y hY hY0 using h₁.exists_lineGap_eq_zero
  let z : ℝ → ℝ := fun k ↦ a * X k + b * Y k
  let C : ℝ → ℝ := fun k ↦ a * (f₀ (X k) - k * X k) + b * (f₁ (Y k) - k * Y k)
  let E : ℝ → ℝ := fun k ↦ tailMass f (z k) - tailMass (fun t ↦ C k + k * t) (z k)
  have hE (k : ℝ) : ∃ E' ≥ 0, HasDerivAt E E' k := by
    obtain ⟨X', hX'0, hX', hc⟩ := h₀.hasDerivAt_root hX hX0 k
    obtain ⟨Y', hY'0, hY', hd⟩ := h₁.hasDerivAt_root hY hY0 k
    exact exists_nonneg_hasDerivAt_combo hf ha.le hb.le hab hX'0 hY'0 hX' hY' hc hd
      (by simpa using h (X k) (Y k))
  have hmono : Monotone E := monotone_of_deriv_nonneg
    (fun k ↦ (hE k).choose_spec.2.differentiableAt)
    fun k ↦ (hE k).choose_spec.2.deriv.symm ▸ (hE k).choose_spec.1
  have hz_bot : Tendsto z atBot atTop :=
    ((h₀.tendsto_root_atBot hX hX0).const_mul_atTop ha).atTop_add_atTop
      ((h₁.tendsto_root_atBot hY hY0).const_mul_atTop hb)
  have hz_top : Tendsto z atTop atBot :=
    ((h₀.tendsto_root_atTop hX).const_mul_atBot ha).atBot_add_atBot
      ((h₁.tendsto_root_atTop hY).const_mul_atBot hb)
  have hE_bot : Tendsto E atBot (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ abs_tailMass_sub_le hf.measurable (by fun_prop) (z k))
      (tendsto_one_sub_cdf.comp hz_bot)
  have hC_top : Tendsto (fun k ↦ C k / √(1 + k ^ 2)) atTop
      (𝓝 (a * (γ).quantile (∫ t, cdf γ (f₀ t) ∂γ) + b * (γ).quantile (∫ t, cdf γ (f₁ t) ∂γ))) :=
    (((h₀.tendsto_intercept hX hX0).const_mul a).add
      ((h₁.tendsto_intercept hY hY0).const_mul b)).congr fun k ↦ by simp only [C]; ring
  have hlim := (((tendsto_tailMass_atBot hf.measurable).comp hz_top).add
    (tendsto_cdf_intercept_sub_tailMass (c := C) hz_top)).sub
      ((continuous_cdf_gaussian.tendsto _).comp hC_top)
  have := ge_of_tendsto' hlim (b := 0) fun k ↦ by
    refine (hmono.le_of_tendsto hE_bot k).trans_eq ?_
    simp only [E, Function.comp_apply]
    ring
  linarith

/-! ### Regularization of concave functions -/

/-- The average of `f` over `[x - r, x + r]`, minus `r * x ^ 2`. -/
private noncomputable def steepen (f : ℝ → ℝ) (r x : ℝ) : ℝ :=
  (∫ u in (-1 : ℝ)..1, f (x + r * u)) / 2 - r * x ^ 2

private theorem isSteepConcave_steepen (hf : ConcaveOn ℝ univ f) {r : ℝ} (hr : 0 < r) :
    IsSteepConcave (steepen f r) fun x ↦ r⁻¹ * (f (x + r) - f (x - r)) / 2 - r * (2 * x) := by
  have hc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have hanti {x y : ℝ} (hxy : x ≤ y) : f (y + r) - f (y - r) ≤ f (x + r) - f (x - r) := by
    have := hf.neg.sub_le_sub_of_le (mem_univ (x - r)) (mem_univ _) (c := 2 * r) (by positivity)
      (sub_le_sub_right hxy r)
    simp only [Pi.neg_apply, show x - r + 2 * r = x + r by ring,
      show y - r + 2 * r = y + r by ring] at this
    linarith
  refine ⟨fun x ↦ ?_, by fun_prop, fun x y hxy ↦ ?_, ?_, ?_⟩
  · have hP (y : ℝ) : HasDerivAt (fun y ↦ ∫ t in (0 : ℝ)..y, f t) (f y) y :=
      (hc.integral_hasStrictDerivAt 0 y).hasDerivAt
    have heq : steepen f r = fun x ↦ r⁻¹ * ((∫ t in (0 : ℝ)..(x + r), f t) -
        ∫ t in (0 : ℝ)..(x - r), f t) / 2 - r * x ^ 2 := by
      funext x
      rw [steepen, intervalIntegral.integral_comp_add_mul _ hr.ne',
        intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
          (hc.intervalIntegrable _ _)]
      simp [sub_eq_add_neg]
    rw [heq]
    refine ((((((hP (x + r)).comp_add_const x r).sub
      ((hP (x - r)).comp_sub_const x r)).const_mul r⁻¹).div_const 2).sub
        (((hasDerivAt_id' x).fun_pow 2).const_mul r)).congr_deriv ?_
    simp
  · have h1 := mul_le_mul_of_nonneg_left (hanti hxy.le) (inv_pos.2 hr).le
    have h2 := mul_lt_mul_of_pos_left hxy hr
    linarith
  · refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_left _
      (r⁻¹ * (f (0 + r) - f (0 - r)) / 2) (tendsto_id.const_mul_atBot_of_neg
        (show -(2 * r) < 0 by linarith)))
    filter_upwards [eventually_le_atBot 0] with x hx
    have := mul_le_mul_of_nonneg_left (hanti hx) (inv_pos.2 hr).le
    simp only [id_eq]
    linarith
  · refine tendsto_atBot_mono' _ ?_ (tendsto_atBot_add_const_left _
      (r⁻¹ * (f (0 + r) - f (0 - r)) / 2) (tendsto_id.const_mul_atTop_of_neg
        (show -(2 * r) < 0 by linarith)))
    filter_upwards [eventually_ge_atTop 0] with x hx
    have := mul_le_mul_of_nonneg_left (hanti hx) (inv_pos.2 hr).le
    simp only [id_eq]
    linarith

private theorem steepen_le (hf : ConcaveOn ℝ univ f) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    steepen f r x ≤ f x := by
  have hc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have h1 : ∫ u in (-1 : ℝ)..1, f (x + r * -u) = ∫ u in (-1 : ℝ)..1, f (x + r * u) := by
    simpa using intervalIntegral.integral_comp_neg (a := -1) (b := 1) fun u ↦ f (x + r * u)
  have h2 : ∫ u in (-1 : ℝ)..1, (f (x + r * u) + f (x + r * -u)) ≤
      ∫ _ in (-1 : ℝ)..1, 2 * f x := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _) intervalIntegrable_const fun u _ ↦ ?_
    have := hf.2 (mem_univ (x + r * u)) (mem_univ (x + r * -u))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [show 1 / 2 * (x + r * u) + 1 / 2 * (x + r * -u) = x by ring] at this
    linarith
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), h1, intervalIntegral.integral_const] at h2
  have h3 := mul_nonneg hr (sq_nonneg x)
  simp only [smul_eq_mul] at h2
  rw [steepen]
  linarith

private theorem tendsto_steepen (hf : ConcaveOn ℝ univ f) (x : ℝ) :
    Tendsto (fun r ↦ steepen f r x) (𝓝 0) (𝓝 (f x)) := by
  have hc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
  have h : Continuous fun r ↦ steepen f r x := by
    unfold steepen
    refine ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop) _ _).div_const 2).sub (by fun_prop)
  convert h.tendsto 0 using 2
  simp only [steepen, zero_mul, add_zero, intervalIntegral.integral_const, smul_eq_mul]
  ring

private theorem tendsto_quantile_integral_cdf {F : ℕ → ℝ → ℝ} (hF : ∀ n, Continuous (F n))
    (hf : Continuous f) (h : ∀ x, Tendsto (F · x) atTop (𝓝 (f x))) :
    Tendsto (fun n ↦ (γ).quantile (∫ t, cdf γ (F n t) ∂γ)) atTop
      (𝓝 ((γ).quantile (∫ t, cdf γ (f t) ∂γ))) := by
  refine (continuousAt_quantile_gaussian
    (integral_cdf_mem_Ioo hf.measurable.aemeasurable)).tendsto.comp ?_
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
    (fun n ↦ (integrable_cdf (hF n).measurable.aemeasurable).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ .of_forall fun t ↦ ?_) (.of_forall fun t ↦
      (continuous_cdf_gaussian.tendsto _).comp (h t))
  rw [Real.norm_of_nonneg (cdf_nonneg _ _)]
  exact cdf_le_one _ _

/-- **Functional form of Ehrhard's inequality on the line**, for concave profiles `f₀` and `f₁`. -/
private theorem quantile_integral_cdf_combo_le {f₀ f₁ : ℝ → ℝ} (h₀ : ConcaveOn ℝ univ f₀)
    (h₁ : ConcaveOn ℝ univ f₁) (hf : Continuous f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (h : ∀ x y, a * f₀ x + b * f₁ y ≤ f (a * x + b * y)) :
    a * (γ).quantile (∫ t, cdf γ (f₀ t) ∂γ) + b * (γ).quantile (∫ t, cdf γ (f₁ t) ∂γ) ≤
      (γ).quantile (∫ t, cdf γ (f t) ∂γ) := by
  have hr (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity
  have hr' : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have key (n : ℕ) := (isSteepConcave_steepen h₀ (hr n)).cdf_combo_le
    (isSteepConcave_steepen h₁ (hr n)) hf ha hb hab fun x y ↦ (add_le_add
      (mul_le_mul_of_nonneg_left (steepen_le h₀ (hr n).le x) ha.le)
      (mul_le_mul_of_nonneg_left (steepen_le h₁ (hr n).le y) hb.le)).trans (h x y)
  have hlim {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g) :=
    tendsto_quantile_integral_cdf (F := fun n x ↦ steepen g (1 / ((n : ℝ) + 1)) x)
      (fun n ↦ (isSteepConcave_steepen hg (hr n)).continuous)
      (continuousOn_univ.1 (hg.continuousOn isOpen_univ))
      fun x ↦ (tendsto_steepen hg x).comp hr'
  have hle := le_of_tendsto'
    ((continuous_cdf_gaussian.tendsto _).comp
      (((hlim h₀).const_mul a).add ((hlim h₁).const_mul b))) key
  refine ((strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le).1 (hle.trans_eq ?_)
  exact (cdf_quantile_gaussianReal (m := 0) one_ne_zero
    (integral_cdf_mem_Ioo hf.measurable.aemeasurable)).symm

/-! ### Arbitrary dimension -/

section Sections

variable {E G : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E}

private theorem convex_of_prod_univ [AddCommGroup G] [Module ℝ G]
    (hs : Convex ℝ (s ×ˢ (univ : Set G))) : Convex ℝ s := by
  have := hs.linear_image (LinearMap.fst ℝ E G)
  rwa [LinearMap.coe_fst, fst_image_prod _ univ_nonempty] at this

private theorem concaveOn_section [AddCommGroup G] [Module ℝ G] {f : E × G → ℝ}
    (hf : ConcaveOn ℝ (s ×ˢ univ) f) {x : E} (hx : x ∈ s) :
    ConcaveOn ℝ univ fun y ↦ f (x, y) := by
  refine ⟨convex_univ, fun y _ z _ a b ha hb hab ↦ ?_⟩
  simpa [← add_smul, hab] using
    hf.2 (mk_mem_prod hx (mem_univ y)) (mk_mem_prod hx (mem_univ z)) ha hb hab

private theorem continuous_section [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {f : E × G → ℝ} (hf : ConcaveOn ℝ (s ×ˢ univ) f) {x : E}
    (hx : x ∈ s) : Continuous fun y ↦ f (x, y) := by
  exact continuousOn_univ.1 ((concaveOn_section hf hx).continuousOn isOpen_univ)

private theorem concaveOn_quantile_integral_cdf_line {f : E × ℝ → ℝ}
    (hf : ConcaveOn ℝ (s ×ˢ univ) f) :
    ConcaveOn ℝ s fun x ↦ (γ).quantile (∫ y, cdf γ (f (x, y)) ∂γ) := by
  have hs := convex_of_prod_univ hf.1
  refine concaveOn_iff_forall_pos.2 ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  refine quantile_integral_cdf_combo_le (concaveOn_section hf hx) (concaveOn_section hf hy)
    (continuous_section hf (hs hx hy ha.le hb.le hab)) ha hb hab fun u v ↦ ?_
  simpa using hf.2 (mk_mem_prod hx (mem_univ u)) (mk_mem_prod hy (mem_univ v)) ha.le hb.le hab

end Sections

private theorem concaveOn_quantile_integral_cdf_pi (n : ℕ) {E : Type*} [AddCommGroup E]
    [Module ℝ E] {s : Set E} {f : E × (Fin n → ℝ) → ℝ} (hf : ConcaveOn ℝ (s ×ˢ univ) f) :
    ConcaveOn ℝ s fun x ↦
      (γ).quantile (∫ y, cdf γ (f (x, y)) ∂Measure.pi fun _ : Fin n ↦ γ) := by
  induction n generalizing E with
  | zero =>
    refine ((hf.comp_linearMap (LinearMap.inl ℝ E (Fin 0 → ℝ))).subset
      (fun x hx ↦ by simpa using hx) (convex_of_prod_univ hf.1)).congr fun x _ ↦ ?_
    rw [Measure.pi_of_empty _ 0, integral_dirac, quantile_cdf_gaussianReal 0 one_ne_zero]
    rfl
  | succ n ih =>
    let L : (E × ℝ) × (Fin n → ℝ) →ₗ[ℝ] E × (Fin (n + 1) → ℝ) :=
      (LinearMap.id.prodMap (Fin.consLinearEquiv ℝ fun _ ↦ ℝ).toLinearMap) ∘ₗ
        (LinearEquiv.prodAssoc ℝ E ℝ (Fin n → ℝ)).toLinearMap
    have hL : ConcaveOn ℝ ((s ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set (Fin n → ℝ))) (f ∘ L) := by
      convert hf.comp_linearMap L using 1
      ext p
      simp [L]
    refine (concaveOn_quantile_integral_cdf_line (ih hL)).congr fun x hx ↦ ?_
    refine congrArg (γ).quantile ?_
    rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ γ) 0).symm.integral_comp
      (MeasurableEquiv.measurableEmbedding _), integral_prod]
    · refine integral_congr_ae (.of_forall fun u ↦ ?_)
      dsimp only
      rw [cdf_quantile_gaussianReal (m := 0) one_ne_zero (integral_cdf_mem_Ioo
        (continuous_section hL (mk_mem_prod hx (mem_univ u))).measurable.aemeasurable)]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      simp [L, MeasurableEquiv.piFinSuccAbove, Fin.consLinearEquiv]
    · exact integrable_cdf ((continuous_section hf hx).measurable.comp
        (MeasurableEquiv.measurable _)).aemeasurable

section StdGaussian

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  {s : Set E} {f : E × F → ℝ}

/-- **Ehrhard's inequality for hypographs of concave functions.** If `f` is concave on `s × F`,
then `x ↦ Φ⁻¹ (∫ Φ (f (x, y)) dγ(y))` is concave on `s`, where `Φ` is the standard normal
distribution function and `γ` the standard Gaussian measure of `F`.

The integral is the standard Gaussian mass of the hypograph of `f (x, ·)` in `F × ℝ`, and it
always lies strictly between `0` and `1`. -/
theorem _root_.ConcaveOn.quantile_integral_cdf_stdGaussian (hf : ConcaveOn ℝ (s ×ˢ univ) f) :
    ConcaveOn ℝ s fun x ↦ (gaussianReal 0 1).quantile
      (∫ y, cdf (gaussianReal 0 1) (f (x, y)) ∂stdGaussian F) := by
  let e : (Fin (Module.finrank ℝ F) → ℝ) →ₗ[ℝ] F :=
    Fintype.linearCombination ℝ (stdOrthonormalBasis ℝ F)
  have hL := hf.comp_linearMap (LinearMap.id.prodMap e : E × _ →ₗ[ℝ] E × F)
  have hpre : (LinearMap.id.prodMap e : E × _ →ₗ[ℝ] E × F) ⁻¹' (s ×ˢ univ) = s ×ˢ univ := by
    ext p
    simp
  rw [hpre] at hL
  refine (concaveOn_quantile_integral_cdf_pi _ hL).congr fun x hx ↦ ?_
  rw [stdGaussian_eq_map_pi_orthonormalBasis (stdOrthonormalBasis ℝ F), integral_map]
  · simp [e, Fintype.linearCombination_apply]
  · exact Measurable.aemeasurable (by fun_prop)
  · exact (integrable_cdf
      (continuous_section hf hx).measurable.aemeasurable).aestronglyMeasurable

/-- **The Gaussian symmetral of a concave hypograph is convex.** Let `f` be concave on `s × F`.
Replace the section over each `x ∈ s` of `{(x, y, r) | r ≤ f (x, y)}`, a subset of `F × ℝ`, by the
closed half-line of the same standard Gaussian mass. The resulting subset of `E × ℝ` is convex. -/
theorem _root_.ConcaveOn.convex_setOf_cdf_le_measureReal_hypograph
    (hf : ConcaveOn ℝ (s ×ˢ univ) f) :
    Convex ℝ {p : E × ℝ | p.1 ∈ s ∧ cdf (gaussianReal 0 1) p.2 ≤
      ((stdGaussian F).prod (gaussianReal 0 1)).real {q : F × ℝ | q.2 ≤ f (p.1, q.1)}} := by
  convert hf.quantile_integral_cdf_stdGaussian.convex_hypograph using 1
  ext ⟨x, r⟩
  refine and_congr_right fun hx ↦ ?_
  have hm := (continuous_section hf hx).measurable
  have h := Measure.real_prod_hypograph (stdGaussian F) γ MeasurableSet.univ
    ((monotone_cdf γ).measurable.comp hm).aemeasurable
  simp only [mem_univ, true_and, setIntegral_univ] at h
  change cdf γ r ≤ ((stdGaussian F).prod γ).real {q : F × ℝ | q.2 ≤ f (x, q.1)} ↔ _
  rw [h]
  conv_lhs => rw [← cdf_quantile_gaussianReal (m := 0) one_ne_zero
    (integral_cdf_mem_Ioo (μ := stdGaussian F) hm.aemeasurable)]
  exact (strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le

end StdGaussian

end TauCeti.Probability
