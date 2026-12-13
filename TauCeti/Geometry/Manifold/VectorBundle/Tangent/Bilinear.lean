/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Bilinear tangent fields on a model space

Transport a bilinear field on the tangent fibres of a finite-dimensional model space to a
field of continuous bilinear maps, and check its regularity by evaluating it on constant vectors.
-/

public noncomputable section

open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A bilinear map on each tangent fibre of a normed space, read as a continuous bilinear
map on the model space at each point. -/
def bilinearModel
    (T : (x : E) → TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] F)
    (x : E) : E →L[ℝ] E →L[ℝ] F :=
  let e := (tangentSpaceCastModel 𝓘(ℝ, E) x).symm.toLinearMap
  (((T x).comp e).compl₂ e).toContinuousBilinearMap

/-- Evaluating the transported field uses the inverse identification of each tangent vector. -/
@[simp]
theorem bilinearModel_apply
    (T : (x : E) → TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] F)
    (x v w : E) :
    bilinearModel T x v w = T x ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm v)
      ((tangentSpaceCastModel 𝓘(ℝ, E) x).symm w) := by
  simp only [bilinearModel, LinearMap.toContinuousBilinearMap_apply,
    LinearMap.compl₂_apply, LinearMap.comp_apply]
  rfl

/-- Regularity of the constant-vector evaluations implies regularity of the transported field. -/
theorem contDiff_bilinearModel {n : ℕ∞ω}
    {T : (x : E) → TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) x →ₗ[ℝ] F}
    (hT : ∀ v w x : E, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n
      (fun y ↦ T y ((tangentSpaceCastModel 𝓘(ℝ, E) y).symm v)
        ((tangentSpaceCastModel 𝓘(ℝ, E) y).symm w)) x) :
    ContDiff ℝ n (bilinearModel T) := by
  refine contDiff_clm_apply_iff.2 fun v ↦ contDiff_clm_apply_iff.2 fun w ↦ ?_
  simp only [bilinearModel_apply]
  exact contMDiff_iff_contDiff.1 (hT v w)

end TauCeti.Manifold
