/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Analysis.InnerProductSpace.NormDet.Derivative
public import TauCeti.Analysis.Calculus.ParametricFDeriv
public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Euclidean tangential Jacobians

The norm determinant on a plane is continuous in the linear map and the unoriented plane.
The initial time derivative of the plane Jacobian of an ambient deformation is the
tangential divergence of its velocity.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983, §39.
-/

public section

noncomputable section

open scoped ContDiff Real Topology

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The area Jacobian of a linear map on a plane varies continuously with the map and the
unoriented plane. -/
theorem grassmannian.continuous_normDet_domRestrict
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] {k : ℕ} :
    Continuous (fun z : (E →L[ℝ] V) × grassmannian ℝ E k ↦
      (z.1.toLinearMap.domRestrict z.2.val.range).normDet) := by
  have hadj : Continuous (fun z : (E →L[ℝ] V) × grassmannian ℝ E k ↦ z.1.adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp continuous_fst
  have hc : Continuous (fun z : (E →L[ℝ] V) × grassmannian ℝ E k ↦
      √(LinearMap.det ((1 : E →L[ℝ] E) +
        z.2.val * (z.1.adjoint.comp z.1 - 1)).toLinearMap)) :=
    (ContinuousLinearMap.continuous_det.comp
      (continuous_const.add ((continuous_subtypeVal.comp continuous_snd).mul
        ((hadj.clm_comp continuous_fst).sub continuous_const)))).sqrt
  refine hc.congr fun z ↦ ?_
  obtain ⟨_, hp⟩ := grassmannian.eq_starProjection_range z.2.property
  rw [ContinuousLinearMap.normDet_domRestrict_eq_sqrt_det, ← hp]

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
