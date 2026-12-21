/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ParametricArea.LeastSphereArea
public import TauCeti.Geometry.RicciFlow.Equation
public import TauCeti.Geometry.RicciFlow.Volume.ParametricArea

/-!
# Least sphere area under Ricci flow

The least sphere area is the infimum of the parametrized areas of `C¹` non-nullhomotopic
maps from the unit two-sphere. A uniform Ricci bound transfers the area estimate for each map
to the infimum, including when the infimum is not attained.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, §18.3.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public noncomputable section

open Bundle Module Set
open scoped ContDiff ENNReal EuclideanSpace Manifold

namespace TauCeti

variable {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]

/-- Under a uniform Ricci quadratic bound, least sphere area has the same exponential
comparison as an individual two-dimensional parametrized area. -/
theorem IsRicciFlowOn.leastSphereArea_le_exp_mul_of_ricci_bound
    [FiniteDimensional ℝ F] [T2Space N] [IsManifold J ∞ N]
    {g : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
    {S : Set ℝ} (hflow : IsRicciFlowOn g S) (hS : Convex ℝ S) (K : ℝ)
    (hRic : ∀ t ∈ S, ∀ x (v : TangentSpace J x),
      |(g t).ricciTensor x v v| ≤ K * (g t).inner x v v)
    {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    (g b).leastSphereArea ≤
      ENNReal.ofReal (Real.exp (2 * K * |b - a|)) * (g a).leastSphereArea := by
  rw [(g b).leastSphereArea_def, (g a).leastSphereArea_def,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      ENNReal.ofReal_ne_top]
  refine le_iInf fun f ↦ (iInf_le _ f).trans ?_
  simpa only [finrank_euclideanSpace_fin, Nat.cast_ofNat] using
    (sphereRoundMetric (n := 2)).parametricArea_le_exp_mul_of_ricci_bound g f.val hS
      (fun t ht x v ↦ by
        simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using
          (hflow.hasDerivWithinAt t ht (f.val x) v v))
      K (fun t ht x v ↦ by
        simpa only [ContMDiffRiemannianMetric.ricciTensor_def] using (hRic t ht (f.val x) v)) ha hb

end TauCeti
