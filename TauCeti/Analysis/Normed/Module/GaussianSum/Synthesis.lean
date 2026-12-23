/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Cotype.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import TauCeti.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Gaussian
import TauCeti.Analysis.Normed.Operator.AbsolutelySumming.Pietsch
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-!
# Gaussian cotype bounds for scalar synthesis

Suppose a finite family of real square-integrable functions defines a scalar
synthesis operator of norm at most `A` from Euclidean space into `L²(μ)`.
In a space of Gaussian cotype two with constant `C`, the same synthesis applied
to vectors `x i` has `L²` norm at most `C * A * gaussianSecondMoment x`.
The measure is arbitrary, and the vector space need not be complete.

The proof uses the Gaussian cotype bound for the absolutely two-summing norm
of `gaussianSumCLM x`, followed by integrated Pietsch domination. Restricting
to a sigma-finite support of the coefficient vector removes any finiteness
assumption on the original measure.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 69–71.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {Ω ι E : Type*} [MeasurableSpace Ω] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {C : ℝ≥0}

private theorem integral_norm_sq_synthesis_le [SFinite μ]
    (hE : HasGaussianCotype E 2 C) {f : ι → Ω → ℝ}
    (hf : ∀ i, MemLp (f i) 2 μ) (x : ι → E) {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ a : EuclideanSpace ℝ ι,
      lpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ‖a‖) :
    (∫ ω, ‖∑ i, f i ω • x i‖ ^ 2 ∂μ) ≤
      (C * gaussianSecondMoment x) ^ 2 * A ^ 2 := by
  classical
  let F : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω)
  have hF : MemLp F 2 μ := MemLp.of_eval_piLp hf
  have hsum : (gaussianSumCLM x).summingENorm 2 ≤
      ENNReal.ofReal (C * gaussianSecondMoment x) := by
    simpa only [gaussianSumCLM_basisFun] using
      (gaussianSumCLM x).summingENorm_two_le_of_hasGaussianCotype
        (EuclideanSpace.basisFun ι ℝ) hE
  have hscalar (φ : StrongDual ℝ (EuclideanSpace ℝ ι)) (hφ : ‖φ‖ ≤ 1) :
      (∫ ω, ‖φ (F ω)‖ ^ (2 : ℝ≥0∞).toReal ∂μ) ≤ A ^ 2 := by
    let a := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm φ
    have ha : ‖a‖ ≤ 1 := by simpa only [a, LinearIsometryEquiv.norm_map] using hφ
    have heq (ω : Ω) : φ (F ω) = ∑ i, f i ω * a i := by
      rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr (F ω), map_sum]
      simp [F, a, EuclideanSpace.toDual_symm_apply]
    have hm : AEStronglyMeasurable (fun ω ↦ φ (F ω)) μ :=
      (φ.comp_memLp' hF).aestronglyMeasurable
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [← lpNorm_natCast_pow_eq_integral_norm_pow hm (n := 2) (by decide)]
    have hnorm : lpNorm (fun ω ↦ φ (F ω)) 2 μ ≤ A := by
      simp_rw [heq]
      exact (h a).trans ((mul_le_mul_of_nonneg_left ha hA).trans_eq (mul_one A))
    exact pow_le_pow_left₀ (lpNorm_nonneg) hnorm 2
  simpa only [gaussianSumCLM_apply, ENNReal.toReal_ofNat, Real.rpow_two] using
    (gaussianSumCLM x).integral_norm_apply_rpow_le_of_summingENorm_le (p := 2)
      (by simp) (mul_nonneg C.coe_nonneg (gaussianSecondMoment_nonneg x)) hsum hF hscalar

/-- A scalar `L²` synthesis bound gives the corresponding vector-valued bound
in a space of Gaussian cotype two. The measure can be arbitrary, the index type
can be empty, and completeness of the vector space is not required. -/
theorem HasGaussianCotype.lpNorm_sum_smul_le (hE : HasGaussianCotype E 2 C)
    {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) (x : ι → E)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ a : EuclideanSpace ℝ ι,
      lpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ‖a‖) :
    lpNorm (fun ω ↦ ∑ i, f i ω • x i) 2 μ ≤ C * A * gaussianSecondMoment x := by
  classical
  let F : Ω → EuclideanSpace ℝ ι := fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω)
  have hF : MemLp F 2 μ := MemLp.of_eval_piLp hf
  obtain ⟨s, hs, hzero, hfinite⟩ := hF.aefinStronglyMeasurable (by simp) |>.exists_set_sigmaFinite
  have := hfinite
  have hzero' : ∀ᵐ ω ∂μ, ω ∉ s → ∀ i, f i ω = 0 := by
    have hzero := (ae_restrict_iff' hs.compl).mp hzero
    filter_upwards [hzero] with ω hω hωs i
    exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) (hω hωs)
  have hscalar (a : EuclideanSpace ℝ ι) :
      lpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 (μ.restrict s) =
        lpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ := by
    rw [lpNorm, lpNorm, eLpNorm_restrict_eq_of_ae_compl_eq_zero]
    filter_upwards [hzero'] with ω hω hωs
    simp [hω hωs]
  have hbound := integral_norm_sq_synthesis_le hE (fun i ↦ (hf i).restrict s) x hA
    (fun a ↦ by rw [hscalar]; exact h a)
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero] at hbound
  swap
  · filter_upwards [hzero'] with ω hω hωs
    simp [hω hωs]
  have hm := Finset.aestronglyMeasurable_fun_sum Finset.univ
    (fun i _ ↦ (hf i).aestronglyMeasurable.smul_const (x i))
  rw [lpNorm_two_eq_sqrt_integral_norm_sq hm]
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (mul_nonneg C.coe_nonneg hA) (gaussianSecondMoment_nonneg x),
    hbound.trans_eq ?_⟩
  ring

/-- The extended-seminorm form of the Gaussian cotype synthesis estimate.
Only the upper scalar synthesis bound is needed. -/
theorem HasGaussianCotype.eLpNorm_sum_smul_le (hE : HasGaussianCotype E 2 C)
    {f : ι → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 μ) (x : ι → E) {A : ℝ≥0}
    (h : ∀ a : EuclideanSpace ℝ ι,
      eLpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ENNReal.ofReal ‖a‖) :
    eLpNorm (fun ω ↦ ∑ i, f i ω • x i) 2 μ ≤
      C * A * ENNReal.ofReal (gaussianSecondMoment x) := by
  have hF : MemLp (fun ω ↦ WithLp.toLp 2 (fun i ↦ f i ω)) 2 μ :=
    MemLp.of_eval_piLp hf
  have hS : MemLp (fun ω ↦ ∑ i, f i ω • x i) 2 μ := by
    simpa only [gaussianSumCLM_apply, Function.comp_def] using
      (gaussianSumCLM x).comp_memLp' hF
  have hreal (a : EuclideanSpace ℝ ι) :
      lpNorm (fun ω ↦ ∑ i, f i ω * a i) 2 μ ≤ A * ‖a‖ := by
    simpa only [toReal_eLpNorm, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (norm_nonneg a)] using
      ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) (h a)
  rw [← ofReal_lpNorm hS, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_mul (mul_nonneg C.coe_nonneg A.coe_nonneg)]
  exact ENNReal.ofReal_le_ofReal (hE.lpNorm_sum_smul_le hf x A.coe_nonneg hreal)

end TauCeti
