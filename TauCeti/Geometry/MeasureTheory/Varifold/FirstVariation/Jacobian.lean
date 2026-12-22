/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Topology.Grassmannian.StarProjection.NormDet
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Basic

/-!
# Euclidean tangential Jacobians

The initial time derivative of the plane Jacobian of an ambient deformation is the
tangential divergence of its velocity.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983, §39.

Adapted from Riccardo Brasca's
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory)
formalization, commits
`2decfffcae50e5accd553d9ae986520ab2437a1a`,
`c796522d2e5923ab88447ab34cccab03995f048e`, and
`c6842a2473492459cd0b601de59a96c63c76f998`.
-/

public section

noncomputable section

open scoped ContDiff Real Topology

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- At a point where the initial spatial differential is the identity, the time derivative
of the plane Jacobian is the tangential divergence of the deformation velocity. -/
theorem hasDerivAt_normDet_spatialFDeriv_of_eq_one
    {k : ℕ} {Φ : ℝ × E → E} {t₀ : ℝ} {x : E} (P : grassmannian ℝ E k)
    (hΦ : ContDiffAt ℝ 2 Φ (t₀, x)) (hΦ₀ : spatialFDeriv (𝕜 := ℝ) Φ x t₀ = 1) :
    HasDerivAt
      (fun t ↦ ((spatialFDeriv (𝕜 := ℝ) Φ x t).toLinearMap.domRestrict
        P.val.range).normDet)
      (tangentialDivergence (timeFDeriv Φ t₀) x P.val) t₀ := by
  have hA := hasDerivAt_spatialFDeriv (F := Φ) (t := t₀) (x := x)
    (by simpa only [minSmoothness_of_isRCLikeNormedField] using hΦ)
  have hd := ContinuousLinearMap.hasDerivAt_normDet_domRestrict_of_eq_one P.val.range hA hΦ₀
  obtain ⟨_, hP⟩ := grassmannian.eq_starProjection_range P.property
  rwa [← hP, ← tangentialDivergence_def] at hd

end Euclidean
