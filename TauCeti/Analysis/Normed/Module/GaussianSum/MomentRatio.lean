/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Basic
public import TauCeti.Probability.Distributions.Gaussian.SingleCrossing
import Mathlib.Analysis.Normed.Module.Seminorm.Norm

/-!
# A width–perimeter test for Gaussian moment ratios

For a fixed finite Gaussian sum, it suffices to compare the product of centered
inradius and Gaussian perimeter with that of an equal-mass strip on the inverse
images of centered balls under the synthesis map. These sets can be unbounded.
The target need be neither complete nor finite-dimensional.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric
  sets*, Ann. Probab. 27 (1999), 1922–1938, Theorem 3 and Corollary 3.
-/

public section

open MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal

namespace TauCeti

/-- The moment ratio of a Gaussian sum is bounded by the scalar ratio if its ball
preimages satisfy the width–perimeter inequality. Only radii of mass strictly
between zero and one are tested. -/
theorem mul_lawNorm_gaussianReal_le_of_width_mul_perimeter {ι Y : Type*} [Fintype ι]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (x : ι → Y)
    (h : ∀ r : ℝ, 0 < r → ∀ a : ℝ, 0 < a →
      let C := gaussianSumCLM x ⁻¹' closedBall 0 r
      let μ := stdGaussian (EuclideanSpace ℝ ι)
      μ.real C = 2 * cdf (gaussianReal 0 1) a - 1 →
      2 * a * gaussianPDFReal 0 1 a ≤ infDist 0 Cᶜ *
        derivWithin (fun t ↦ μ.real (cthickening t C)) (Ici 0) 0)
    {p q : ℝ≥0∞} (hp : 0 < p) (hpq : p ≤ q) (hq : q ≠ ∞) :
    eLpNorm id p (gaussianReal 0 1) * (gaussianReal 0 1).lawNorm q x ≤
      eLpNorm id q (gaussianReal 0 1) * (gaussianReal 0 1).lawNorm p x := by
  let T := gaussianSumCLM x
  let N := (normSeminorm ℝ Y).comp T.toLinearMap
  have he (s : ℝ≥0∞) : (gaussianReal 0 1).lawNorm s x =
      eLpNorm N s (stdGaussian (EuclideanSpace ℝ ι)) := by
    rw [Measure.lawNorm_gaussianReal]
    simpa only [N, Seminorm.coe_comp, coe_normSeminorm, ContinuousLinearMap.coe_coe,
      Function.comp_def] using (eLpNorm_norm (p := s) T
        (μ := stdGaussian (EuclideanSpace ℝ ι)) T.continuous.aestronglyMeasurable).symm
  rw [he, he]
  refine N.eLpNorm_mul_eLpNorm_stdGaussian_le_of_integral ?_ hp hpq hq
  intro r hr a ha hm
  have hC : N.closedBall 0 r = T ⁻¹' closedBall 0 r := by
    unfold N
    rw [Seminorm.closedBall_comp, closedBall_normSeminorm, map_zero, ContinuousLinearMap.coe_coe]
  have hc : IsClosed (N.closedBall 0 r) := hC.symm ▸ isClosed_closedBall.preimage T.continuous
  have hv := N.convex_closedBall (0 : EuclideanSpace ℝ ι) r
  obtain ⟨hw, hg⟩ := hv.le_infDist_compl_and_isGreatest_of_measureReal_stdGaussian_eq hc
    (fun _ hx ↦ N.neg_mem_closedBall_zero.mpr hx) ha hm
  have hb := ball_subset_closedBall.trans hg.1
  have hd := (hv.differentiableWithinAt_measureReal_stdGaussian_cthickening
    (ha.trans_le hw) hb).hasDerivWithinAt
  refine le_trans ?_ (hv.mul_le_integral_of_hasDerivWithinAt_stdGaussian_cthickening
    (ha.trans_le hw) hb hd)
  rw [hC] at hm ⊢
  exact h r hr a ha hm

end TauCeti
