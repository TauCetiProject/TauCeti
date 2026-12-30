/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Distribution

/-!
# Splitting a coefficient while preserving covariance

Replacing a single coefficient `1` by two copies of `1 / √2` preserves every scalar
quadratic test. The Gaussian sum therefore retains its law. For independent signs,
the new law has an atom of mass one half at zero, although the original sign never
vanishes. Thus even equality of the covariance forms cannot force equality of
symmetric convex set probabilities for sign sums.

The Gaussian calculation uses the dual criterion
`MeasureTheory.Measure.IsStandardGaussianLaw.identDistrib_sum_smul_iff`. For signs we
rescale the convolution `TauCeti.Probability.rademacherMeasure_conv_rademacherMeasure`.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal Real

namespace TauCeti.Examples.CoefficientSplitting

/-- Two independent Gaussians with coefficients `1 / √2` give the same distribution
as one with coefficient one, for both standard Gaussian laws. -/
theorem hasLaw_add_div_sqrt_two_gaussian {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜]
    [BorelSpace 𝕜] {g : Measure 𝕜} (hg : g.IsStandardGaussianLaw) :
    HasLaw (fun z : Fin 2 → 𝕜 ↦ (z 0 + z 1) / (↑(√2) : 𝕜)) g
      (Measure.pi fun _ ↦ g) := by
  have := hg.isProbabilityMeasure
  have h := (hg.identDistrib_sum_smul_iff (fun _ : Fin 2 ↦ (↑(√2) : 𝕜)⁻¹)
    (fun _ : Unit ↦ (1 : 𝕜))).mpr fun f ↦ by
      have hf (a : 𝕜) : f a = a * f 1 := by simpa using f.map_smul a 1
      simp only [Fin.sum_univ_two, Fintype.sum_unique, hf ((↑(√2) : 𝕜)⁻¹), norm_mul, norm_inv,
        RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
        Real.sq_sqrt zero_le_two]
      ring
  simp only [Fin.sum_univ_two, Fintype.sum_unique, smul_eq_mul, mul_one, ← add_mul] at h
  simp only [div_eq_mul_inv]
  exact h.symm.hasLaw (measurePreserving_eval (fun _ : Unit ↦ g) ()).hasLaw

/-- Two independent signs with coefficients `1 / √2` have masses `1/4, 1/2, 1/4`
at `-√2, 0, √2`, respectively. -/
theorem hasLaw_add_div_sqrt_two_rademacherMeasure :
    HasLaw (fun z : Fin 2 → ℝ ↦ (z 0 + z 1) / √2)
      ((1 / 4 : ℝ≥0) • Measure.dirac (-√2) + (1 / 2 : ℝ≥0) • Measure.dirac 0 +
        (1 / 4 : ℝ≥0) • Measure.dirac √2)
      (Measure.pi fun _ ↦ rademacherMeasure) := by
  have hi : iIndepFun (fun i (z : Fin 2 → ℝ) ↦ z i) (Measure.pi fun _ ↦ rademacherMeasure) :=
    iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)
  have he (i : Fin 2) := (measurePreserving_eval (fun _ ↦ rademacherMeasure) i).hasLaw
  have h := (hi.indepFun (by decide : (0 : Fin 2) ≠ 1)).hasLaw_fun_add (he 0) (he 1)
  rw [rademacherMeasure_conv_rademacherMeasure] at h
  refine HasLaw.fun_comp (Y := fun t : ℝ ↦ t / √2) ⟨by fun_prop, ?_⟩ h
  have hm : Measurable (fun t : ℝ ↦ t / √2) := by fun_prop
  have htwo : 2 / √2 = √2 := (div_eq_iff (by positivity)).mpr (Real.mul_self_sqrt zero_le_two).symm
  simp only [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac' hm, neg_div, zero_div, htwo]

end TauCeti.Examples.CoefficientSplitting
