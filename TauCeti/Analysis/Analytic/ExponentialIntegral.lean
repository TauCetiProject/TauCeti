/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Power series for exponential integrals

An exponential envelope permits termwise integration of the exponential series. We allow
a real weight in the integral so that the same series applies to the partition function and
its directional derivatives. The proof uses Mathlib's `NormedSpace.expSeries` for each
integrand and `hasSum_integral_of_dominated_convergence` to integrate its coefficients.
For a complex scalar parameter and complex weight, the coefficients are the complex
moments of the exponent divided by factorials.

For an a.e. bounded statistic and an integrable weight with values in a real normed space, the
weighted exponential integrand is integrable at every parameter
(`TauCeti.integrable_exp_inner_smul`; for a finite measure and the weight `1`,
`TauCeti.integrable_exp_inner`), and the integral may be differentiated under the integral sign
(`TauCeti.hasFDerivAt_integral_exp_inner_smul`). For a real parameter and a real statistic, the
derivative is `MeasureTheory.AEStronglyMeasurable.hasDerivAt_integral_exp_mul_smul`. The first two
are cases of the statements for an a.e. bounded family of continuous linear functionals over `ℝ` or
`ℂ`
(`TauCeti.integrable_exp_apply_smul`, `TauCeti.hasFDerivAt_integral_exp_apply_smul`). For a
measure that is not finite the exponential is bounded below by a positive constant, so its integral
is the junk value `0` (`TauCeti.integral_exp_inner_eq_zero_of_not_isFiniteMeasure`); in particular
this holds for the integral over a set of infinite measure
(`TauCeti.setIntegral_exp_inner_eq_zero_of_measure_eq_top`).

For a continuous family of complex-linear functionals and an integrable weight with compact
support, the exponential integral is entire
(`TauCeti.differentiable_integral_cexp_apply_smul_of_hasCompactSupport`).

## References

* L. D. Brown, *Fundamentals of Statistical Exponential Families* (1986), Theorem 2.2.
-/

public section

noncomputable section

open MeasureTheory Real ContinuousMultilinearMap
open scoped ENNReal Nat NNReal RealInnerProductSpace

namespace TauCeti

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ν : Measure X} {T : X → E} {w : X → ℝ} {η : E} {r : ℝ≥0}

/-- The integrand of an exponential series coefficient is the corresponding coefficient
of the real exponential composed with the linear functional associated to the statistic. -/
private def exponentialIntegralTerm (T : X → E) (w : X → ℝ) (η : E) (n : ℕ) (x : X) :
    E [×n]→L[ℝ] ℝ :=
  (exp ⟪η, T x⟫ * w x) •
    (NormedSpace.expSeries ℝ ℝ n).compContinuousLinearMap (fun _ ↦ innerSL ℝ (T x))

/-- The exponential series integrated coefficientwise against a real weight. -/
def exponentialIntegralSeries (ν : Measure X) (T : X → E) (w : X → ℝ) (η : E) :
    FormalMultilinearSeries ℝ E ℝ :=
  fun n ↦ ∫ x, exponentialIntegralTerm T w η n x ∂ν

private theorem aestronglyMeasurable_exponentialIntegralTerm
    (hT : AEStronglyMeasurable T ν) (hw : AEStronglyMeasurable w ν) (n : ℕ) :
    AEStronglyMeasurable (exponentialIntegralTerm T w η n) ν := by
  let multilinearComp := compContinuousLinearMapContinuousMultilinear ℝ
    (fun _ : Fin n ↦ E) (fun _ ↦ ℝ) ℝ
  have hc : Continuous fun y : E ↦
      (NormedSpace.expSeries ℝ ℝ n).compContinuousLinearMap (fun _ ↦ innerSL ℝ y) := by
    have h := (multilinearComp.cont.comp
      (continuous_pi fun _ ↦ (innerSL ℝ (E := E)).continuous))
    convert h.clm_apply (continuous_const (y := NormedSpace.expSeries ℝ ℝ n)) using 1
    funext y
    exact (compContinuousLinearMapContinuousMultilinear_apply_apply ℝ _ _ ℝ
      (fun _ : Fin n ↦ innerSL ℝ y) (NormedSpace.expSeries ℝ ℝ n)).symm
  exact ((hT.const_inner.aemeasurable.exp.aestronglyMeasurable).mul hw).smul
    (hc.comp_aestronglyMeasurable hT)

omit [MeasurableSpace X] in
private theorem norm_exponentialIntegralTerm_le (n : ℕ) (x : X) :
    ‖exponentialIntegralTerm T w η n x‖ ≤
      exp ⟪η, T x⟫ * ‖w x‖ * (‖T x‖ ^ n / n !) := by
  have hnorm : ‖NormedSpace.expSeries ℝ ℝ n‖ = ((n ! : ℕ) : ℝ)⁻¹ := by
    simp [NormedSpace.expSeries, norm_smul]
  rw [exponentialIntegralTerm, norm_smul, norm_mul, Real.norm_eq_abs (exp _),
    abs_of_pos (exp_pos _)]
  gcongr
  simpa [hnorm, Finset.prod_const, div_eq_inv_mul] using
    (NormedSpace.expSeries ℝ ℝ n).norm_compContinuousLinearMap_le
      (fun _ ↦ innerSL ℝ (T x))

omit [MeasurableSpace X] in
private theorem norm_exponentialIntegralTerm_mul_pow_le (n : ℕ) (x : X) :
    ‖exponentialIntegralTerm T w η n x‖ * (r : ℝ) ^ n ≤
      (exp ⟪η, T x⟫ * ‖w x‖) * (((r : ℝ) * ‖T x‖) ^ n / n !) := by
  rw [mul_pow]
  convert mul_le_mul_of_nonneg_right (norm_exponentialIntegralTerm_le (T := T)
    (w := w) (η := η) n x) (pow_nonneg r.coe_nonneg n) using 1
  ring

omit [MeasurableSpace X] in
private theorem norm_exponentialIntegralTerm_mul_pow_le_exp (n : ℕ) (x : X) :
    ‖exponentialIntegralTerm T w η n x‖ * (r : ℝ) ^ n ≤
      exp (⟪η, T x⟫ + (r : ℝ) * ‖T x‖) * ‖w x‖ := by
  refine (norm_exponentialIntegralTerm_mul_pow_le n x).trans ?_
  have h := pow_div_factorial_le_exp (x := (r : ℝ) * ‖T x‖) (by positivity) n
  calc
    _ ≤ (exp ⟪η, T x⟫ * ‖w x‖) * exp ((r : ℝ) * ‖T x‖) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by rw [exp_add]; ring

private theorem integrable_exponentialIntegralTerm
    (hT : AEStronglyMeasurable T ν) (hw : AEStronglyMeasurable w ν) (hr : 0 < r)
    (h : Integrable (fun x ↦ exp (⟪η, T x⟫ + (r : ℝ) * ‖T x‖) * ‖w x‖) ν) (n : ℕ) :
    Integrable (exponentialIntegralTerm T w η n) ν := by
  have hrn : 0 < (r : ℝ) ^ n := pow_pos (by exact_mod_cast hr) _
  refine (h.div_const ((r : ℝ) ^ n)).mono' (aestronglyMeasurable_exponentialIntegralTerm hT hw n)
    (ae_of_all _ fun x ↦ (le_div_iff₀ hrn).2 (norm_exponentialIntegralTerm_mul_pow_le_exp n x))

/-- Evaluating a coefficient gives the corresponding mixed moment divided by a factorial. -/
theorem exponentialIntegralSeries_apply
    (hT : AEStronglyMeasurable T ν) (hw : AEStronglyMeasurable w ν) (hr : 0 < r)
    (h : Integrable (fun x ↦ exp (⟪η, T x⟫ + (r : ℝ) * ‖T x‖) * ‖w x‖) ν)
    {n : ℕ} (v : Fin n → E) :
    exponentialIntegralSeries ν T w η n v =
      ∫ x, (exp ⟪η, T x⟫ * w x) * ((∏ i, ⟪T x, v i⟫) / n !) ∂ν := by
  rw [exponentialIntegralSeries, ContinuousMultilinearMap.integral_apply
    (integrable_exponentialIntegralTerm hT hw hr h n)]
  congr with x
  simp [exponentialIntegralTerm, NormedSpace.expSeries, div_eq_inv_mul, List.prod_ofFn]

omit [MeasurableSpace X] in
private theorem hasSum_exponentialIntegralTerm (x : X) (y : E) :
    HasSum (fun n ↦ exponentialIntegralTerm T w η n x (fun _ ↦ y))
      (exp ⟪η + y, T x⟫ * w x) := by
  simpa only [exponentialIntegralTerm, compContinuousLinearMap_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, real_inner_comm (T x) y, ← exp_eq_exp_ℝ, inner_add_left, exp_add,
    mul_right_comm (exp ⟪η, T x⟫)] using
    (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ⟪y, T x⟫).mul_left (exp ⟪η, T x⟫ * w x)

/-- An integrable exponential envelope justifies integrating the power series in a ball.
The result also applies in infinite dimensions when the envelope is available. -/
theorem hasFPowerSeriesOnBall_exponentialIntegral
    (hT : AEStronglyMeasurable T ν) (hw : AEStronglyMeasurable w ν) (hr : 0 < r)
    (h : Integrable (fun x ↦ exp (⟪η, T x⟫ + (r : ℝ) * ‖T x‖) * ‖w x‖) ν) :
    HasFPowerSeriesOnBall (fun t ↦ ∫ x, exp ⟪t, T x⟫ * w x ∂ν)
      (exponentialIntegralSeries ν T w η) η r := by
  refine ⟨?_, by exact_mod_cast hr, ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _
      (∫ x, exp (⟪η, T x⟫ + (r : ℝ) * ‖T x‖) * ‖w x‖ ∂ν) (r := r) fun n ↦ ?_
    rw [exponentialIntegralSeries, mul_comm, ← Real.norm_of_nonneg (pow_nonneg r.coe_nonneg n),
      ← norm_smul, ← integral_smul]
    exact norm_integral_le_of_norm_le h (ae_of_all _ fun x ↦ by
      simpa [norm_smul, abs_of_nonneg r.coe_nonneg, mul_comm] using
        (norm_exponentialIntegralTerm_mul_pow_le_exp (r := r) (T := T) (w := w) (η := η) n x))
  · intro y hy
    have hy' : ‖y‖ ≤ r := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm, ENNReal.coe_lt_coe] at hy
      exact_mod_cast hy.le
    let bound (n : ℕ) (x : X) :=
      (exp ⟪η, T x⟫ * ‖w x‖) * (((r : ℝ) * ‖T x‖) ^ n / n !)
    have hsum (x : X) : HasSum (fun n ↦ bound n x)
        (exp (⟪η, T x⟫ + (r : ℝ) * ‖T x‖) * ‖w x‖) := by
      simpa [bound, ← exp_eq_exp_ℝ, exp_add, mul_right_comm (exp ⟪η, T x⟫)] using
        (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * ‖T x‖)).mul_left
          (exp ⟪η, T x⟫ * ‖w x‖)
    have hb (n : ℕ) (x : X) : ‖exponentialIntegralTerm T w η n x (fun _ ↦ y)‖ ≤ bound n x := by
      refine (le_opNorm _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc
        _ ≤ ‖exponentialIntegralTerm T w η n x‖ * (r : ℝ) ^ n := by gcongr
        _ ≤ bound n x := norm_exponentialIntegralTerm_mul_pow_le n x
    have hl := hasSum_integral_of_dominated_convergence bound
      (fun n ↦ (ContinuousMultilinearMap.apply ℝ _ ℝ (fun _ : Fin n ↦ y)).continuous
        |>.comp_aestronglyMeasurable (aestronglyMeasurable_exponentialIntegralTerm hT hw n))
      (fun n ↦ ae_of_all _ (hb n)) (ae_of_all _ fun x ↦ (hsum x).summable)
      (by simpa only [funext fun x ↦ (hsum x).tsum_eq] using h)
      (ae_of_all _ fun x ↦ hasSum_exponentialIntegralTerm (T := T) (w := w) (η := η) x y)
    simpa only [exponentialIntegralSeries, ContinuousMultilinearMap.apply_apply,
      ContinuousMultilinearMap.integral_apply
      (integrable_exponentialIntegralTerm hT hw hr h _)] using hl

/-- The derivative of an exponential integral is its first weighted moment. -/
theorem fderiv_exponentialIntegral_apply
    (hT : AEStronglyMeasurable T ν) (hw : AEStronglyMeasurable w ν) (hr : 0 < r)
    (h : Integrable (fun x ↦ exp (⟪η, T x⟫ + (r : ℝ) * ‖T x‖) * ‖w x‖) ν) (v : E) :
    fderiv ℝ (fun t ↦ ∫ x, exp ⟪t, T x⟫ * w x ∂ν) η v =
      ∫ x, exp ⟪η, T x⟫ * w x * ⟪v, T x⟫ ∂ν := by
  rw [(hasFPowerSeriesOnBall_exponentialIntegral hT hw hr h).hasFPowerSeriesAt.hasFDerivAt.fderiv]
  simp [exponentialIntegralSeries_apply hT hw hr h, real_inner_comm v]

/-- An exponential moment of order `r > 0` gives the Taylor expansion of the exponential
integral on the complex ball of radius `r`. -/
theorem hasFPowerSeriesOnBall_integral_cexp_mul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {L f : α → ℂ} (hL : AEStronglyMeasurable L μ) {r : ℝ≥0} (hr : 0 < r)
    (hf : Integrable (fun x ↦ (Real.exp ((r : ℝ) * ‖L x‖) : ℂ) * f x) μ) :
    HasFPowerSeriesOnBall (fun z : ℂ ↦ ∫ x, Complex.exp (z * L x) * f x ∂μ)
      (.ofScalars ℂ fun n ↦ ∫ x, L x ^ n / n.factorial * f x ∂μ) 0 r := by
  let B (n : ℕ) (x : α) : ℝ := ((r : ℝ) * ‖L x‖) ^ n / n.factorial * ‖f x‖
  have hB (x : α) : HasSum (B · x) (Real.exp ((r : ℝ) * ‖L x‖) * ‖f x‖) := by
    simpa only [B, ← Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp ((r : ℝ) * ‖L x‖)).mul_right ‖f x‖
  have hBint : Integrable (fun x ↦ ∑' n, B n x) μ := hf.norm.congr <| .of_forall fun x ↦ by
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      using (hB x).tsum_eq.symm
  have hfmeas : AEStronglyMeasurable f μ := by
    have hc : Continuous fun t : ℝ ↦ (Real.exp (-((r : ℝ) * t)) : ℂ) := by fun_prop
    have he := hc.comp_aestronglyMeasurable hL.norm
    exact (he.mul hf.aestronglyMeasurable).congr <| .of_forall fun x ↦ by
      simp [Pi.mul_apply, ← mul_assoc, ← Complex.exp_add]
  have hs (z : ℂ) (hz : ‖z‖ ≤ r) :
      HasSum (fun n : ℕ ↦ (∫ x, L x ^ n / n.factorial * f x ∂μ) * z ^ n)
        (∫ x, Complex.exp (z * L x) * f x ∂μ) := by
    have heq (n : ℕ) (x : α) : (z * L x) ^ n / n.factorial * f x =
        (L x ^ n / n.factorial * f x) * z ^ n := by rw [mul_pow]; ring
    simp_rw [← integral_mul_const, ← heq]
    refine hasSum_integral_of_dominated_convergence B
      (fun n ↦ by
        simp only [div_eq_mul_inv]
        exact (((aestronglyMeasurable_const.mul hL).pow n).mul
          aestronglyMeasurable_const).mul hfmeas)
      (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ (hB x).summable) hBint
      (.of_forall fun x ↦ ?_)
    · simp only [B, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      gcongr
    · simpa only [← Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp (z * L x)).mul_right (f x)
  refine ⟨?_, by exact_mod_cast hr, ?_⟩
  · apply FormalMultilinearSeries.le_radius_of_tendsto
    simpa only [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg r.coe_nonneg] using
        (hs (r : ℝ) (by simp)).summable.norm.tendsto_atTop_zero
  · intro z hz
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    exact hs z (le_of_lt (by simpa [edist_zero_right] using hz))

section BoundedFunctional

variable {𝕜 W F : Type*} [RCLike 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {Φ : X → StrongDual 𝕜 W} {v : X → F} {K : ℝ}

/-- For an a.e. bounded family `Φ` of continuous linear functionals and an integrable weight `v`,
the weighted exponential `x ↦ e^{Φ x ζ} v x` is integrable for every parameter `ζ`. The scalars
are `ℝ` or `ℂ`. -/
theorem integrable_exp_apply_smul (hΦ : AEStronglyMeasurable Φ ν) (hK : ∀ᵐ x ∂ν, ‖Φ x‖ ≤ K)
    (hv : Integrable v ν) (ζ : W) : Integrable (fun x ↦ NormedSpace.exp (Φ x ζ) • v x) ν := by
  refine (hv.norm.const_mul (exp (K * ‖ζ‖))).mono' (((NormedSpace.exp_continuous (𝔸 := 𝕜)).comp
    (ContinuousLinearMap.apply 𝕜 𝕜 ζ).continuous).comp_aestronglyMeasurable hΦ
      |>.smul hv.aestronglyMeasurable) ?_
  filter_upwards [hK] with x hx
  rw [norm_smul]
  refine mul_le_mul_of_nonneg_right ((norm_exp_le_exp_norm norm_one.le _).trans
    (exp_le_exp.2 ?_)) (norm_nonneg _)
  exact (Φ x).le_of_opNorm_le hx ζ

/-- **Differentiation under the integral sign for bounded functionals.** For an a.e. bounded
family `Φ` of continuous linear functionals and an integrable weight `v`, over `𝕜 = ℝ` or `𝕜 = ℂ`,
the weighted exponential integral `ζ ↦ ∫ e^{Φ x ζ} v x dν` has derivative
`∫ e^{Φ x ζ} Φ x(·) v x dν` at every `ζ`. -/
theorem hasFDerivAt_integral_exp_apply_smul [NormedSpace ℝ F] (hΦ : AEStronglyMeasurable Φ ν)
    (hK : ∀ᵐ x ∂ν, ‖Φ x‖ ≤ K) (hv : Integrable v ν) (ζ : W) :
    HasFDerivAt (𝕜 := 𝕜) (fun η ↦ ∫ x, NormedSpace.exp (Φ x η) • v x ∂ν)
      (∫ x, NormedSpace.exp (Φ x ζ) • (Φ x).smulRight (v x) ∂ν) ζ := by
  have hΦ' : AEStronglyMeasurable (fun x ↦ (Φ x).smulRight (v x)) ν :=
    (StrongDual.smulRightL 𝕜 W F).aestronglyMeasurable_comp₂ hΦ hv.aestronglyMeasurable
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun η x ↦ NormedSpace.exp (Φ x η) • (Φ x).smulRight (v x))
    (bound := fun x ↦ exp (K * (‖ζ‖ + 1)) * (K * ‖v x‖)) (Metric.ball_mem_nhds ζ one_pos)
    (.of_forall fun η ↦ (integrable_exp_apply_smul hΦ hK hv η).aestronglyMeasurable)
    (integrable_exp_apply_smul hΦ hK hv ζ)
    (((NormedSpace.exp_continuous (𝔸 := 𝕜)).comp
      (ContinuousLinearMap.apply 𝕜 𝕜 ζ).continuous).comp_aestronglyMeasurable hΦ |>.smul hΦ') ?_
    ((hv.norm.const_mul K).const_mul _) (ae_of_all _ fun x η _ ↦ ?_)
  · filter_upwards [hK] with x hx η hη
    have hη' : ‖η‖ ≤ ‖ζ‖ + 1 := by
      rw [Metric.mem_ball, dist_eq_norm] at hη
      linarith [norm_le_insert' η ζ]
    have : 0 ≤ K := (norm_nonneg _).trans hx
    rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
    refine mul_le_mul ((norm_exp_le_exp_norm norm_one.le _).trans (exp_le_exp.2 ?_))
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _)) (by positivity) (exp_pos _).le
    exact ((Φ x).le_of_opNorm_le hx η).trans (mul_le_mul_of_nonneg_left hη' this)
  · convert ((hasDerivAt_exp (𝕂 := 𝕜)).comp_hasFDerivAt η
      (Φ x).hasFDerivAt).smul_const (v x) using 1
    · ext w
      simp
    · ext w
      simp [smul_smul]

end BoundedFunctional

/-- **An exponential integral over a compact set is entire.** If `f` is integrable with compact
support and `x ↦ Φ x` is a continuous family of complex-linear functionals on `W`, then
`ζ ↦ ∫ e^{Φ x ζ} f(x) dμ` is complex differentiable on `W`. -/
theorem differentiable_integral_cexp_apply_smul_of_hasCompactSupport {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {X W : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup W]
    [NormedSpace ℂ W] {μ : Measure X} {Φ : X → StrongDual ℂ W} {f : X → E} (hΦ : Continuous Φ)
    (hf : Integrable f μ) (hc : HasCompactSupport f) :
    Differentiable ℂ fun ζ : W ↦ ∫ x, Complex.exp (Φ x ζ) • f x ∂μ := by
  obtain ⟨K, hK⟩ := hc.isCompact.exists_bound_of_continuousOn hΦ.continuousOn
  have hs := (isClosed_tsupport f).measurableSet
  intro ζ
  have h := hasFDerivAt_integral_exp_apply_smul
    (hΦ.continuousOn.aestronglyMeasurable_of_isCompact hc.isCompact hs)
    ((ae_restrict_iff' hs).2 (ae_of_all μ hK)) hf.integrableOn ζ
  refine h.differentiableAt.congr_of_eventuallyEq (.of_forall fun η ↦ ?_)
  beta_reduce
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport f)
    fun x hx ↦ by rw [image_eq_zero_of_notMem_tsupport hx, smul_zero], Complex.exp_eq_exp_ℂ]

section Bounded

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {v : X → F} {K : ℝ}

/-- For an a.e. bounded statistic `T` and an integrable weight `v`, the weighted exponential
`x ↦ e^{⟪η, T x⟫} v x` is integrable for every parameter `η`. -/
theorem integrable_exp_inner_smul (hT : AEStronglyMeasurable T ν) (hK : ∀ᵐ x ∂ν, ‖T x‖ ≤ K)
    (hv : Integrable v ν) (η : E) : Integrable (fun x ↦ exp ⟪η, T x⟫ • v x) ν := by
  simpa only [innerSL_apply_apply, real_inner_comm, exp_eq_exp_ℝ] using
    integrable_exp_apply_smul ((innerSL ℝ).continuous.comp_aestronglyMeasurable hT)
      (by simpa using hK) hv η

/-- For a finite measure and an a.e. bounded statistic `T`, the exponential `x ↦ e^{⟪η, T x⟫}`
is integrable for every parameter `η`. -/
theorem integrable_exp_inner [IsFiniteMeasure ν] (hT : AEStronglyMeasurable T ν)
    (hK : ∀ᵐ x ∂ν, ‖T x‖ ≤ K) (η : E) : Integrable (fun x ↦ exp ⟪η, T x⟫) ν := by
  simpa using integrable_exp_inner_smul hT hK (integrable_const (1 : ℝ)) η

/-- **Differentiation under the integral sign for bounded statistics.** For an a.e. bounded
statistic `T` and an integrable weight `v` with values in a real normed space, the weighted
exponential integral `η ↦ ∫ e^{⟪η, T x⟫} v x dν` has derivative
`∫ e^{⟪η, T x⟫} ⟪T x, ·⟫ v x dν` at every `η`. -/
theorem hasFDerivAt_integral_exp_inner_smul (hT : AEStronglyMeasurable T ν)
    (hK : ∀ᵐ x ∂ν, ‖T x‖ ≤ K) (hv : Integrable v ν) (η : E) :
    HasFDerivAt (fun ζ ↦ ∫ x, exp ⟪ζ, T x⟫ • v x ∂ν)
      (∫ x, exp ⟪η, T x⟫ • (innerSL ℝ (T x)).smulRight (v x) ∂ν) η := by
  simpa only [innerSL_apply_apply, real_inner_comm, exp_eq_exp_ℝ] using
    hasFDerivAt_integral_exp_apply_smul ((innerSL ℝ).continuous.comp_aestronglyMeasurable hT)
      (by simpa using hK) hv η

/-- **Differentiation under the integral sign for a bounded real statistic.** For an a.e. strongly
measurable and a.e. bounded function `g : X → ℝ` and an integrable weight `v` with values in a real
normed space, the integral `t ↦ ∫ e^{t g x} v x dν` has the derivative `∫ e^{t₀ g x} g x v x dν` at
every `t₀`. -/
theorem _root_.MeasureTheory.AEStronglyMeasurable.hasDerivAt_integral_exp_mul_smul {g : X → ℝ}
    (hg : AEStronglyMeasurable g ν) (hK : ∀ᵐ x ∂ν, |g x| ≤ K) (hv : Integrable v ν) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ x, exp (t * g x) • v x ∂ν)
      (∫ x, exp (t₀ * g x) • g x • v x ∂ν) t₀ := by
  have hi : Integrable (fun x ↦ (innerSL ℝ (g x)).smulRight (v x)) ν := by
    refine (hv.norm.const_mul K).mono' ((StrongDual.smulRightL ℝ ℝ F).aestronglyMeasurable_comp₂
      ((innerSL ℝ).continuous.comp_aestronglyMeasurable hg) hv.aestronglyMeasurable) ?_
    filter_upwards [hK] with x hx
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  have h := (hasFDerivAt_integral_exp_inner_smul hg hK hv t₀).hasDerivAt
  rw [ContinuousLinearMap.integral_apply (integrable_exp_inner_smul hg hK hi t₀)] at h
  simpa [mul_comm] using h

/-- For an a.e. bounded statistic `T` and a measure `ν` that is not finite, the exponential
`x ↦ e^{⟪η, T x⟫}` is bounded below by a positive constant, so it is not integrable and its Bochner
integral is `0`. -/
theorem integral_exp_inner_eq_zero_of_not_isFiniteMeasure (hK : ∀ᵐ x ∂ν, ‖T x‖ ≤ K)
    (hν : ¬IsFiniteMeasure ν) (η : E) : ∫ x, exp ⟪η, T x⟫ ∂ν = 0 := by
  refine integral_undef fun hi ↦ hν ?_
  refine (integrable_const_iff_isFiniteMeasure (exp_pos (-(‖η‖ * K))).ne').1 <|
    hi.mono aestronglyMeasurable_const ?_
  filter_upwards [hK] with x hx
  rw [norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le, exp_le_exp, neg_le]
  exact (neg_le_abs _).trans ((abs_real_inner_le_norm η (T x)).trans
    (mul_le_mul_of_nonneg_left hx (norm_nonneg η)))

/-- For a statistic `T` that is a.e. bounded on a set `s` of infinite measure, the exponential
`x ↦ e^{⟪η, T x⟫}` is not integrable on `s`, so its Bochner integral over `s` is `0`. -/
theorem setIntegral_exp_inner_eq_zero_of_measure_eq_top {s : Set X}
    (hK : ∀ᵐ x ∂ν.restrict s, ‖T x‖ ≤ K) (hs : ν s = ∞) (η : E) :
    ∫ x in s, exp ⟪η, T x⟫ ∂ν = 0 :=
  integral_exp_inner_eq_zero_of_not_isFiniteMeasure hK
    (fun _ ↦ measure_ne_top (ν.restrict s) Set.univ (by rwa [Measure.restrict_apply_univ])) η

end Bounded

end TauCeti
