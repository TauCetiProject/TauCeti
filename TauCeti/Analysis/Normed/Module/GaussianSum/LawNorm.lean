/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Probability.RandomSums.Norm.Map
import TauCeti.Analysis.Normed.Module.GaussianSum.Comparison
import TauCeti.Analysis.Normed.Module.GaussianSum.ComplexCovariance

/-!
# Covariance comparison for standard Gaussian laws

A comparison of scalar Euclidean norms with two scale factors gives the same
comparison of Gaussian second moments. Either factor may vanish.
Transporting both the coefficients and the
dual tests along the canonical field isometry reduces the comparison to
`TauCeti.gaussianSecondMoment_le_of_weakTwo_le` over the reals and
`TauCeti.eLpNorm_complexGaussianSum_le_of_weakTwo_le` over the complexes.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped NNReal

namespace MeasureTheory.Measure.IsStandardGaussianLaw

variable {𝕜 ι κ E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  [Fintype ι] [Fintype κ] [NormedAddCommGroup E] [NormedSpace 𝕜 E] {g : Measure 𝕜}

private theorem scaled_comparison_of_isometry {𝕜' : Type*} [RCLike 𝕜'] [MeasurableSpace 𝕜']
    [BorelSpace 𝕜'] {g' : Measure 𝕜'} [SigmaFinite g']
    (e : 𝕜 ≃+* 𝕜') (he : Isometry e) (hg : g.map e = g')
    (x : ι → E) (y : κ → E) {A B : ℝ≥0}
    (h : ∀ f : StrongDual 𝕜 E, A * ‖WithLp.toLp 2 (fun i ↦ f (x i))‖ ≤
      B * ‖WithLp.toLp 2 (fun j ↦ f (y j))‖)
    (hcomp : ∀ [NormedSpace 𝕜' E] (u : ι → E) (v : κ → E),
      (∀ f : StrongDual 𝕜' E, ∑ i, ‖f (u i)‖ ^ 2 ≤ ∑ j, ‖f (v j)‖ ^ 2) →
        lawNorm g' 2 u ≤ lawNorm g' 2 v) :
    A * lawNorm g 2 x ≤ B * lawNorm g 2 y := by
  have he' : Isometry e.symm := he.right_inv e.apply_symm_apply
  have hnorm (a : 𝕜') : ‖e.symm a‖ = ‖a‖ := by
    simpa using he'.dist_eq a 0
  let : NormedSpace 𝕜' E :=
    { Module.compHom E e.symm.toRingHom with
      norm_smul_le := fun a v ↦ (norm_smul_le (e.symm a) v).trans_eq (by rw [hnorm]) }
  have hsmul (a : 𝕜) (v : E) : e a • v = a • v :=
    congrArg (· • v) (e.symm_apply_apply a)
  have hp : MeasurePreserving e g g' := ⟨he.continuous.measurable, hg⟩
  rw [← hp.lawNorm_eq_of_smul hsmul 2 x, ← hp.lawNorm_eq_of_smul hsmul 2 y]
  suffices lawNorm g' 2 (((A : ℝ) : 𝕜') • x) ≤ lawNorm g' 2 (((B : ℝ) : 𝕜') • y) by
    simpa only [lawNorm_smul, ← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg A.coe_nonneg,
      abs_of_nonneg B.coe_nonneg, ENNReal.ofReal_coe_nnreal] using this
  refine hcomp _ _ fun f ↦ ?_
  let φ : StrongDual 𝕜 E :=
    { toFun := fun v ↦ e.symm (f v)
      map_add' := by simp
      map_smul' := fun a v ↦ by
        rw [← hsmul a v, map_smul, smul_eq_mul, map_mul, e.symm_apply_apply]
        rfl
      cont := he'.continuous.comp f.continuous }
  have hφ (v : E) : ‖φ v‖ = ‖f v‖ := hnorm (f v)
  have hs := pow_le_pow_left₀ (by positivity) (h φ) 2
  simpa only [mul_pow, EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, hφ, Pi.smul_apply,
    map_smul, smul_eq_mul, norm_mul, RCLike.norm_ofReal, abs_of_nonneg A.coe_nonneg,
    abs_of_nonneg B.coe_nonneg, ← Finset.mul_sum] using hs

/-- A scaled Euclidean comparison of every scalar evaluation gives the same comparison
of Gaussian second moments. The two tuples may have different lengths and the target
need not be complete. -/
theorem mul_lawNorm_two_le_mul_lawNorm_two_of_forall_dual (hg : IsStandardGaussianLaw g)
    (x : ι → E) (y : κ → E) {A B : ℝ≥0}
    (h : ∀ f : StrongDual 𝕜 E, A * ‖WithLp.toLp 2 (fun i ↦ f (x i))‖ ≤
      B * ‖WithLp.toLp 2 (fun j ↦ f (y j))‖) :
    A * lawNorm g 2 x ≤ B * lawNorm g 2 y := by
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI | hI
  · have hre : g.map RCLike.re = gaussianReal 0 1 := by
      simpa [hI] using isStandardGaussianLaw_iff.1 hg 1
    refine scaled_comparison_of_isometry (RCLike.realRingEquiv hI)
      (RCLike.realLinearIsometryEquiv hI).isometry hre x y h fun u v hxy ↦ ?_
    rw [lawNorm_gaussianReal_two, lawNorm_gaussianReal_two]
    exact ENNReal.ofReal_le_ofReal (gaussianSecondMoment_le_of_weakTwo_le u v
      (by simpa only [Real.norm_eq_abs] using hxy))
  · refine scaled_comparison_of_isometry (RCLike.complexRingEquiv hI)
      (RCLike.complexLinearIsometryEquiv hI).isometry (hg.map_complexLinearIsometryEquiv hI)
      x y h fun u v hxy ↦ ?_
    simpa only [lawNorm_def] using eLpNorm_complexGaussianSum_le_of_weakTwo_le u v hxy 2

end MeasureTheory.Measure.IsStandardGaussianLaw
