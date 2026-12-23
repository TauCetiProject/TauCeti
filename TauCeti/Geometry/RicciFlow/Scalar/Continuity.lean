/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.Volume.Density
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Relative.CompactSupport

/-!
# Continuity of scalar curvature on convex Ricci-flow time sets

The scalar curvature of a smooth Ricci flow is jointly continuous in time and space on a convex
time set, including at time endpoints belonging to the set and at the spatial boundary. On a
time set with nonempty interior the relative volume density equation identifies curvature with
its negative logarithmic time derivative. On a singleton only continuity of the fixed metric's
scalar curvature is needed.

## References

The relative volume density equation used here follows the Ricci-flow formalizations:

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Set
open scoped ContDiff Manifold Topology

namespace TauCeti

open Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)} {J : Set ℝ}

/-- Scalar curvature is jointly continuous on a convex Ricci-flow time set, including
at spatial boundary points and on a singleton time set. -/
theorem IsRicciFlowOn.continuousOn_scalarCurvature
    (hflow : IsRicciFlowOn g J) (hJ : Convex ℝ J) :
    ContinuousOn (fun p : ℝ × M ↦ (g p.1).scalarCurvature p.2) (J ×ˢ univ) := by
  rcases J.subsingleton_or_nontrivial with hsub | hnontrivial
  · intro p hp
    refine (((g p.1).continuous_scalarCurvature.comp continuous_snd).continuousWithinAt).congr
      (fun q hq ↦ by simp only [Function.comp_apply, hsub hq.1 hp.1]) rfl
  · have hdiffJ : UniqueDiffOn ℝ J :=
      uniqueDiffOn_convex hJ (hJ.nontrivial_iff_nonempty_interior.mp hnontrivial)
    let ρ (p : ℝ × M) := relativeVolumeDensity (g 0) (g p.1) p.2
    have hρ : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) 1 ρ (J ×ˢ univ) :=
      hflow.isSmoothMetricFamilyOn.contMDiffOn_relativeVolumeDensity (g 0)
    have hdiff := hρ.continuousOn_derivWithin_fst hdiffJ
    refine (hdiff.neg.div hρ.continuousOn
      (fun p _ ↦ relativeVolumeDensity_ne_zero _ _ _)).congr ?_
    intro p hp
    have hd := hasDerivWithinAt_relativeVolumeDensity_of_ricciFlow (g 0) p.2
      (fun v w ↦ by simpa only [(g p.1).ricciTensor_def] using
        hflow.hasDerivWithinAt p.1 hp.1 p.2 v w)
    simp only [Pi.div_apply, Pi.neg_apply, ρ]
    rw [hd.derivWithin (hdiffJ p.1 hp.1), ← neg_mul, neg_neg,
      mul_div_cancel_right₀ _ (relativeVolumeDensity_ne_zero _ _ _)]

end TauCeti
