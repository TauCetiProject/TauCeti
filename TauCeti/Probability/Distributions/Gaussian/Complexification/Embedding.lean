/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Complexification.Space

/-!
# Gaussian complexifications embed in Bochner spaces

The normalized Gaussian combination of the real and imaginary coordinates realizes the
Gaussian complexification as a real linear subspace of a Bochner space at the same exponent.
This lets estimates inherited by Bochner spaces and subspaces pass to the complexification
without changing their constants.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §2.1.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.GaussianComplexification

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The unnormalized Gaussian combination of the two coordinates belongs to `Lᵖ`. -/
theorem memLp_gaussianCombination (z : GaussianComplexification p X) :
    MemLp (fun a : ℝ × ℝ ↦ a.1 • reCLM z + a.2 • imCLM z) p
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hg := memLp_id_gaussianReal' (μ := 0) (v := 1) p (Fact.out : p ≠ ∞)
  exact ((ContinuousLinearMap.toSpanSingleton ℝ (reCLM z)).comp_memLp'
    (hg.comp_measurePreserving measurePreserving_fst)).add
    ((ContinuousLinearMap.toSpanSingleton ℝ (imCLM z)).comp_memLp'
      (hg.comp_measurePreserving measurePreserving_snd))

/-- The normalized Gaussian combination embeds the Gaussian complexification real-linearly
and isometrically into `Lᵖ` of two independent standard real Gaussians. -/
def toGaussianLpₗᵢ : GaussianComplexification p X →ₗᵢ[ℝ]
    Lp X p ((gaussianReal 0 1).prod (gaussianReal 0 1)) where
  toFun z := (eLpNorm id p (gaussianReal 0 1)).toReal⁻¹ •
    (memLp_gaussianCombination z).toLp _
  map_add' z w := by
    rw [← smul_add, ← MemLp.toLp_add]
    congr 2
    ext a
    simp only [map_add, smul_add, Pi.add_apply]
    abel
  map_smul' c z := by
    have hfun : (fun a : ℝ × ℝ ↦ a.1 • reCLM (c • z) + a.2 • imCLM (c • z)) =
        c • (fun a : ℝ × ℝ ↦ a.1 • reCLM z + a.2 • imCLM z) := by
      ext a
      simp only [map_smul, Pi.smul_apply, smul_add]
      simp only [smul_smul, mul_comm]
    simp only [hfun, RingHom.id_apply]
    exact (congrArg ((eLpNorm id p (gaussianReal 0 1)).toReal⁻¹ • ·)
      (MemLp.toLp_const_smul c (memLp_gaussianCombination z))).trans
        (smul_comm _ c ((memLp_gaussianCombination z).toLp _))
  norm_map' z := by
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), Lp.norm_toLp, norm_def,
      Complexification.gaussianPairNorm_def, div_eq_inv_mul]
    simp only [reCLM_apply, imCLM_apply]

/-- The Gaussian embedding is represented by the normalized coordinate combination. -/
theorem toGaussianLpₗᵢ_ae_eq (z : GaussianComplexification p X) :
    toGaussianLpₗᵢ z =ᵐ[(gaussianReal 0 1).prod (gaussianReal 0 1)]
      fun a : ℝ × ℝ ↦ (eLpNorm id p (gaussianReal 0 1)).toReal⁻¹ •
        (a.1 • reCLM z + a.2 • imCLM z) := by
  exact (Lp.coeFn_smul _ _).trans
    ((MemLp.coeFn_toLp (memLp_gaussianCombination z)).const_smul _)

end TauCeti.GaussianComplexification
