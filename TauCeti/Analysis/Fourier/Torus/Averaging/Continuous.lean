/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.Torus.FourierCoeff
public import TauCeti.Analysis.Fourier.Torus.SchwartzMultiplier
public import TauCeti.MeasureTheory.Function.Lp.Dilation
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.MeasureTheory.Integral.BoundedContinuousFunction
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Averaging rapidly oscillating periodic functions

A continuous function on the torus, evaluated at increasingly rapid Euclidean dilations,
converges weakly to its Haar mean against every integrable window. The window can take values
in any complex Banach space. Nonconstant Fourier modes vanish by the Riemann–Lebesgue lemma;
uniform approximation by Fourier polynomials gives the result for continuous functions.

Applied to powers of pointwise norms, this gives the periodic averaging limit for continuous
Banach-valued inputs used in transferring Fourier multiplier estimates to the torus.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Sections 5.2 and 5.7.
-/

public noncomputable section

open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace ENNReal

namespace TauCeti.UnitAddTorus

open _root_.UnitAddTorus

variable {d E : Type*} [Fintype d]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

private def periodicAverage {k : EuclideanSpace ℝ d → E} (hk : Integrable k) (R : ℝ) :
    C(UnitAddTorus d, ℂ) →L[ℂ] E :=
  ((ContinuousLinearMap.lsmul ℂ ℂ).boundedContinuousFunctionIntegralCLM hk).comp
    ((BoundedContinuousFunction.compContinuousCLM ℂ ℂ
      ⟨fun x ↦ fun i ↦ ((R • x) i : UnitAddCircle),
        continuous_euclidean_coe.comp (continuous_const_smul R)⟩).comp
      (ContinuousMap.linearIsometryBoundedOfCompact
        (UnitAddTorus d) ℂ ℂ).toLinearIsometry.toContinuousLinearMap)

private theorem periodicAverage_apply {k : EuclideanSpace ℝ d → E} (hk : Integrable k)
    (R : ℝ) (g : C(UnitAddTorus d, ℂ)) :
    periodicAverage hk R g = ∫ x, g (fun i ↦ ((R • x) i : UnitAddCircle)) • k x := by
  simp [periodicAverage]

private theorem norm_periodicAverage_le {k : EuclideanSpace ℝ d → E} (hk : Integrable k)
    (R : ℝ) : ‖periodicAverage hk R‖ ≤ ∫ x, ‖k x‖ := by
  have hcomp := BoundedContinuousFunction.norm_compContinuousCLM_le_one (β := ℂ) (𝕜 := ℂ)
    (⟨fun x : EuclideanSpace ℝ d ↦ fun i ↦ ((R • x) i : UnitAddCircle),
      continuous_euclidean_coe.comp (continuous_const_smul R)⟩)
  have hnorm := (ContinuousMap.linearIsometryBoundedOfCompact
    (UnitAddTorus d) ℂ ℂ).toLinearIsometry.norm_toContinuousLinearMap_le
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have hle := (ContinuousLinearMap.lsmul ℂ ℂ (E := E)).norm_boundedContinuousFunctionIntegralCLM_le
    hk
  calc
    _ ≤ (1 * ∫ x, ‖k x‖) * (1 * 1) := by
      gcongr
      · exact hle.trans (mul_le_mul_of_nonneg_right
          ContinuousLinearMap.opNorm_lsmul_le (integral_nonneg fun x ↦ norm_nonneg _))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hcomp hnorm
          (norm_nonneg _) zero_le_one)
    _ = _ := by ring

private theorem tendsto_periodicAverage_mFourier {k : EuclideanSpace ℝ d → E}
    (hk : Integrable k) (n : d → ℤ) :
    Tendsto (fun R : ℝ ↦ periodicAverage hk R (mFourier n)) atTop
      (𝓝 ((∫ z, mFourier n z) • ∫ x, k x)) := by
  classical
  by_cases hn : n = 0
  · subst n
    simp [periodicAverage_apply, mFourier_zero]
  have hnorm : Tendsto (fun R : ℝ ↦ ‖(-R) • latticePoint n‖) atTop atTop := by
    simp only [norm_smul, norm_neg, Real.norm_eq_abs]
    exact tendsto_abs_atTop_atTop.atTop_mul_const
      ((norm_pos_iff.mpr hn).trans_le (norm_le_norm_latticePoint n))
  have hfreq : Tendsto (fun R : ℝ ↦ (-R) • latticePoint n) atTop
      (cocompact (EuclideanSpace ℝ d)) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    exact hnorm
  have h := (tendsto_integral_exp_inner_smul_cocompact k).comp hfreq
  have hmean : (∫ z, mFourier n z) = 0 := by simp [integral_mFourier, hn]
  rw [hmean, zero_smul]
  convert h using 1
  ext R
  rw [periodicAverage_apply]
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    dsimp only
    rw [mFourier_euclidean_apply, inner_smul_left, inner_smul_right]
    simp [Circle.smul_def]

/-- Rapid Euclidean dilations of a continuous periodic scalar function converge to its Haar
mean against every Bochner-integrable window. No decay or regularity of the window is needed. -/
theorem tendsto_integral_periodic_smul {k : EuclideanSpace ℝ d → E} (hk : Integrable k)
    (g : C(UnitAddTorus d, ℂ)) :
    Tendsto (fun R : ℝ ↦ ∫ x, g (fun i ↦ ((R • x) i : UnitAddCircle)) • k x) atTop
      (𝓝 ((∫ z, g z) • ∫ x, k x)) := by
  let A := periodicAverage hk
  let B : C(UnitAddTorus d, ℂ) →L[ℂ] E :=
    (ContinuousLinearMap.smulRight (mFourierCoeffContinuousMapCLM 0) (∫ x, k x))
  have hB (g : C(UnitAddTorus d, ℂ)) : B g = (∫ z, g z) • ∫ x, k x := by
    simp [B, mFourierCoeff_zero_eq_integral]
  have hbound (R : ℝ) : ‖A R‖ ≤ ∫ x, ‖k x‖ := norm_periodicAverage_le hk R
  let S : Submodule ℂ C(UnitAddTorus d, ℂ) :=
    { carrier := {g | Tendsto (fun R : ℝ ↦ A R g) atTop (𝓝 (B g))}
      zero_mem' := by simp
      add_mem' := fun {g h} hg hh ↦ by simpa using hg.add hh
      smul_mem' := fun c {g} hg ↦ by simpa using hg.const_smul c }
  have hspan : Submodule.span ℂ (range (mFourier (d := d))) ≤ S := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    have h := tendsto_periodicAverage_mFourier hk n
    rw [← hB] at h
    exact h
  have h : Tendsto (fun R ↦ A R g) atTop (𝓝 (B g)) :=
    ContinuousLinearMap.tendsto_apply_of_dense
      (Submodule.dense_iff_topologicalClosure_eq_top.mpr span_mFourier_closure_eq_top)
      (.of_forall hbound) (fun u hu ↦ hspan hu) g
  simpa only [A, periodicAverage_apply, hB] using h

/-- Real-valued periodic averaging against an arbitrary integrable real window. -/
theorem tendsto_integral_periodic_mul {k : EuclideanSpace ℝ d → ℝ} (hk : Integrable k)
    (g : C(UnitAddTorus d, ℝ)) :
    Tendsto (fun R : ℝ ↦ ∫ x, g (fun i ↦ ((R • x) i : UnitAddCircle)) * k x) atTop
      (𝓝 ((∫ z, g z) * ∫ x, k x)) := by
  let gc : C(UnitAddTorus d, ℂ) := ⟨fun z ↦ (g z : ℂ), by fun_prop⟩
  have hkc : Integrable (fun x ↦ (k x : ℂ)) := hk.ofReal
  have h := tendsto_integral_periodic_smul hkc gc
  simp only [gc, ContinuousMap.coe_mk, smul_eq_mul] at h
  simp_rw [← Complex.ofReal_mul, integral_complex_ofReal] at h
  simpa only [Function.comp_def, ← Complex.ofReal_mul, Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp h

/-- The `Lᵖ` norm of a window times a rapidly oscillating continuous periodic input tends to
the product of their `Lᵖ` norms. This holds for every finite positive exponent. -/
theorem tendsto_lpNorm_window_smul_periodic {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : MemLp w p volume) (f : C(UnitAddTorus d, X)) :
    Tendsto (fun R : ℝ ↦ lpNorm
      (fun x ↦ w x • f (fun i ↦ ((R • x) i : UnitAddCircle))) p volume) atTop
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  let g : C(UnitAddTorus d, ℝ) := ⟨fun z ↦ ‖f z‖ ^ p.toReal, by fun_prop⟩
  have h := tendsto_integral_periodic_mul (hw.integrable_norm_rpow hp0 hp) g
  have hroot := (Real.continuous_rpow_const (q := p.toReal⁻¹) (by positivity)).tendsto
    ((∫ z, g z) * ∫ x, ‖w x‖ ^ p.toReal) |>.comp h
  have hmeas (R : ℝ) : AEStronglyMeasurable
      (fun x ↦ w x • f (fun i ↦ ((R • x) i : UnitAddCircle))) volume :=
    hw.aestronglyMeasurable.smul (f.continuous.comp
      (continuous_euclidean_coe.comp (continuous_const_smul R))).aestronglyMeasurable
  convert hroot using 1
  · ext R
    rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp (hmeas R)]
    congr 1
    apply integral_congr_ae
    exact .of_forall fun x ↦ by simp [g, norm_smul, Real.mul_rpow, mul_comm]
  · rw [lpNorm_eq_integral_norm_rpow_toReal hp0 hp hw.aestronglyMeasurable,
      lpNorm_eq_integral_norm_rpow_toReal hp0 hp f.continuous.aestronglyMeasurable]
    dsimp only [g, ContinuousMap.coe_mk]
    rw [Real.mul_rpow (integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _)
        (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)]
    simp [mul_comm]

/-- Rescaling a periodic averaging limit gives the normalized expanding-window limit.
No regularity of either factor is needed for this change of variables. -/
theorem tendsto_rpow_mul_lpNorm_window_smul_of_tendsto
    {𝕜 X : Type*} [NormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    {p : ℝ≥0∞} {w : EuclideanSpace ℝ d → 𝕜} {f : UnitAddTorus d → X}
    (hav : Tendsto (fun R : ℝ ↦ lpNorm
      (fun x ↦ w x • f (fun i ↦ ((R • x) i : UnitAddCircle))) p volume) atTop
      (𝓝 (lpNorm w p volume * lpNorm f p volume))) :
    Tendsto (fun ε : ℝ ↦ ε ^ ((Fintype.card d : ℝ) / p.toReal) * lpNorm
      (fun x ↦ w (ε • x) • f (fun i ↦ (x i : UnitAddCircle))) p volume) (𝓝[>] 0)
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  have h := hav.comp tendsto_inv_nhdsGT_zero
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  let F : EuclideanSpace ℝ d → X :=
    fun x ↦ w (ε • x) • f (fun i ↦ (x i : UnitAddCircle))
  have heq : (fun x ↦ F (ε⁻¹ • x)) =
      (fun x ↦ w x • f (fun i ↦ ((ε⁻¹ • x) i : UnitAddCircle))) := by
    ext x
    simp only [F, smul_smul, mul_inv_cancel₀ hεpos.ne', one_smul]
  have hs := congrArg ENNReal.toReal (Measure.eLpNorm_comp_inv_smul volume F hεpos.ne' p)
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    toReal_eLpNorm, toReal_eLpNorm, abs_of_pos hεpos, finrank_euclideanSpace] at hs
  exact hs


/-- The normalized periodic averaging limit for a continuous Banach-valued torus input.
For `ε ↓ 0`, multiplying by `ε^(d/p)` compensates for the expanding window `w(ε ·)`. -/
theorem tendsto_rpow_mul_lpNorm_window_smul_periodic {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {w : EuclideanSpace ℝ d → 𝕜} (hw : MemLp w p volume) (f : C(UnitAddTorus d, X)) :
    Tendsto (fun ε : ℝ ↦ ε ^ ((Fintype.card d : ℝ) / p.toReal) * lpNorm
      (fun x ↦ w (ε • x) • f (fun i ↦ (x i : UnitAddCircle))) p volume) (𝓝[>] 0)
      (𝓝 (lpNorm w p volume * lpNorm f p volume)) := by
  exact tendsto_rpow_mul_lpNorm_window_smul_of_tendsto
    (tendsto_lpNorm_window_smul_periodic hp0 hp hw f)

end TauCeti.UnitAddTorus
