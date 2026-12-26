/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.Boundary.Model

/-!
# Translating a half-space chart along the boundary

A chart of a manifold with boundary, modelled on the half-space `𝓡∂ (m + 1)`, sends a boundary
point into the hyperplane where the zeroth coordinate vanishes, so it cannot be recentred at an
arbitrary point of the model. It can still be translated by a vector parallel to this hyperplane.
When the dimension is at least two such vectors are not all zero, and a translation moves the image
of a given point away from `0`. In dimension one every chart sends every boundary point to `0`.

## Main results

* `OpenPartialHomeomorph.exists_mem_maximalAtlas_translate_apply_ne_zero`: a chart of the maximal
  atlas can be translated along the boundary so that it does not send a given point to `0`.
-/

public section

open Set TauCeti.EuclideanHalfSpace
open scoped ContDiff Manifold

namespace OpenPartialHomeomorph

variable {m : ℕ} {k : ℕ∞ω} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) k M]

/-- **Moving a chart away from the origin.** A chart `σ` of the maximal atlas of a manifold with
boundary of dimension at least two can be translated by a vector `w` parallel to the boundary of the
half-space, so that it does not send a given point `x` to `0`. -/
theorem exists_mem_maximalAtlas_translate_apply_ne_zero
    (σ : OpenPartialHomeomorph M (EuclideanHalfSpace (m + 1)))
    (hσ : σ ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) k M) (hm : m ≠ 0) (x : M) :
    ∃ σ' ∈ IsManifold.maximalAtlas (𝓡∂ (m + 1)) k M, ∃ w : EuclideanSpace ℝ (Fin (m + 1)),
      w 0 = 0 ∧ σ'.source = σ.source ∧
        (∀ y, (𝓡∂ (m + 1)) (σ' y) = (𝓡∂ (m + 1)) (σ y) + w) ∧ (𝓡∂ (m + 1)) (σ' x) ≠ 0 := by
  let i : Fin (m + 1) := ⟨1, by lia⟩
  have hi : (0 : Fin (m + 1)) ≠ i := by simp [i, Fin.ext_iff]
  let w : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single i (1 - ((𝓡∂ (m + 1)) (σ x)) i)
  have hw : w 0 = 0 := by simp [w, hi]
  let T := translateDiffeomorph k hw
  have hT (z) : (𝓡∂ (m + 1)) (T z) = (𝓡∂ (m + 1)) z + w := by
    simp only [modelWithCornersEuclideanHalfSpace_apply, T, coe_translateDiffeomorph_apply]
  let σ' := σ.transHomeomorph T.toHomeomorph
  have hσ' : ⇑σ' = T ∘ σ := transHomeomorph_apply _ _
  refine ⟨σ', σ'.mem_maximalAtlas_of_contMDiffOn ?_ ?_, w, hw, transHomeomorph_source _ _,
    fun y ↦ by rw [hσ', Function.comp_apply, hT], fun h0 ↦ ?_⟩
  · rw [hσ', transHomeomorph_source]
    exact T.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas hσ)
  · rw [transHomeomorph_symm_apply, transHomeomorph_target]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hσ).comp T.symm.contMDiff.contMDiffOn
      fun _ hy ↦ hy
  · have h1 : ((𝓡∂ (m + 1)) (σ x) + w) i = 0 := by
      rw [← hT, ← Function.comp_apply (f := T), ← hσ', h0, PiLp.zero_apply]
    simp [w] at h1

end OpenPartialHomeomorph
