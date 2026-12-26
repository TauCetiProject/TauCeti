/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.Normed.Module.GaussianSum.ComplexCovariance
import TauCeti.Analysis.RCLike.Basic
import TauCeti.Probability.RandomSums.Norm.Map

/-!
# Covariance comparison for standard Gaussian laws

A comparison of scalar Euclidean norms with two scale factors gives the same
comparison of the random norms of Gaussian sums, at every moment. Either factor may vanish.
Transporting both the coefficients and the
dual tests along the canonical field identification reduces the comparison to
`TauCeti.eLpNorm_gaussianSum_le_of_weakTwo_le` over the reals and
`TauCeti.eLpNorm_complexGaussianSum_le_of_weakTwo_le` over the complexes.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.Measure.IsStandardGaussianLaw

variable {𝕜 ι κ E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g : Measure 𝕜}

private theorem scaled_comparison_of_ringEquiv {𝕜' : Type*} [RCLike 𝕜'] [MeasurableSpace 𝕜']
    [BorelSpace 𝕜'] (hg : IsStandardGaussianLaw g) (e : 𝕜 ≃+* 𝕜')
    (hre : ∀ z, RCLike.re (e z) = RCLike.re z) (s : ℝ≥0∞)
    (x : ι → E) (y : κ → E) {A B : ℝ≥0}
    (h : ∀ f : StrongDual 𝕜 E, A * ‖WithLp.toLp 2 (fun i ↦ f (x i))‖ ≤
      B * ‖WithLp.toLp 2 (fun j ↦ f (y j))‖)
    (hcomp : ∀ [NormedSpace 𝕜' E] (u : ι → E) (v : κ → E),
      (∀ f : StrongDual 𝕜' E, ∑ i, ‖f (u i)‖ ^ 2 ≤ ∑ j, ‖f (v j)‖ ^ 2) →
        lawNorm (g.map e) s u ≤ lawNorm (g.map e) s v) :
    A * lawNorm g s x ≤ B * lawNorm g s y := by
  have hnorm (a : 𝕜) : ‖e a‖ = ‖a‖ := e.toRingHom.norm_map_of_re hre a
  have hnorm' (a : 𝕜') : ‖e.symm a‖ = ‖a‖ := by simpa using (hnorm (e.symm a)).symm
  have he := (AddMonoidHomClass.isometry_of_norm e hnorm).continuous
  have he' := (AddMonoidHomClass.isometry_of_norm e.symm hnorm').continuous
  let : Module 𝕜' E := Module.compHom E e.symm.toRingHom
  have hact (a : 𝕜') (v : E) : a • v = e.symm a • v := by
    simp [MulAction.compHom_smul_def]
  let : NormedSpace 𝕜' E :=
    { norm_smul_le a v := by simpa only [hact, hnorm'] using norm_smul_le (e.symm a) v }
  have hsmul (a : 𝕜) (v : E) : e a • v = a • v := by rw [hact, e.symm_apply_apply]
  have := (hg.map_ringEquiv e hre).isProbabilityMeasure
  have hp : MeasurePreserving e g (g.map e) := he.measurable.measurePreserving g
  rw [← hp.lawNorm_eq_of_smul hsmul s x, ← hp.lawNorm_eq_of_smul hsmul s y]
  suffices lawNorm (g.map e) s (((A : ℝ) : 𝕜') • x) ≤
      lawNorm (g.map e) s (((B : ℝ) : 𝕜') • y) by
    simpa only [lawNorm_smul, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg A.coe_nonneg,
      abs_of_nonneg B.coe_nonneg, ENNReal.ofReal_coe_nnreal] using this
  refine hcomp _ _ fun f ↦ ?_
  let φ : StrongDual 𝕜 E :=
    { toFun := fun v ↦ e.symm (f v)
      map_add' := by simp
      map_smul' := fun a v ↦ by
        rw [← hsmul a v, map_smul, smul_eq_mul, map_mul, e.symm_apply_apply,
          RingHom.id_apply, smul_eq_mul]
      cont := he'.comp f.continuous }
  have hφ (v : E) : ‖φ v‖ = ‖f v‖ := hnorm' (f v)
  have hs := pow_le_pow_left₀ (by positivity) (h φ) 2
  simpa only [mul_pow, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, hφ, Pi.smul_apply,
    map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg A.coe_nonneg,
    abs_of_nonneg B.coe_nonneg, ← Finset.mul_sum] using hs

/-- A scaled Euclidean comparison of every scalar evaluation gives the same comparison
of the random norms with standard Gaussian coefficients, at every moment, including moments
below one and the essential supremum. The two tuples may have different lengths and the target
need not be complete. -/
theorem mul_lawNorm_le_mul_lawNorm_of_forall_dual (hg : IsStandardGaussianLaw g) (s : ℝ≥0∞)
    (x : ι → E) (y : κ → E) {A B : ℝ≥0}
    (h : ∀ f : StrongDual 𝕜 E, A * ‖WithLp.toLp 2 (fun i ↦ f (x i))‖ ≤
      B * ‖WithLp.toLp 2 (fun j ↦ f (y j))‖) :
    A * lawNorm g s x ≤ B * lawNorm g s y := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · have hre (z : 𝕜) : RCLike.re (RCLike.realRingEquiv hI z) = RCLike.re z := by simp
    refine hg.scaled_comparison_of_ringEquiv _ hre s x y h fun u v huv ↦ ?_
    rw [isStandardGaussianLaw_iff_eq_gaussianReal.mp (hg.map_ringEquiv _ hre),
      lawNorm_gaussianReal, lawNorm_gaussianReal]
    exact eLpNorm_gaussianSum_le_of_weakTwo_le u v (by simpa only [Real.norm_eq_abs] using huv) s
  · have hre (z : 𝕜) : RCLike.re (RCLike.complexRingEquiv hI z) = RCLike.re z := by simp
    refine hg.scaled_comparison_of_ringEquiv _ hre s x y h fun u v huv ↦ ?_
    rw [isStandardGaussianLaw_iff_eq_properComplexGaussianScalar.mp (hg.map_ringEquiv _ hre),
      lawNorm_def, lawNorm_def]
    exact eLpNorm_complexGaussianSum_le_of_weakTwo_le u v huv s

end MeasureTheory.Measure.IsStandardGaussianLaw
