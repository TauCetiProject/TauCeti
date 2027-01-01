/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeForm

/-!
# The Riemannian volume form of an inner product space

Let `V` be a finite-dimensional real inner product space with an orientation `o`, seen as a
Riemannian manifold whose tangent spaces are all `V`. Its Riemannian volume form is the constant
form with value the volume form of `o` (`TauCeti.riemannianVolumeForm_model_eq_volumeFormL`).
-/

public section

open Bundle Module
open scoped Manifold

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
  [Fact (finrank ℝ V = n)]

/-- At every point the Riemannian volume form of an oriented inner product space `V` is the volume
form of `V`, each tangent space being read as `V`. -/
theorem riemannianVolumeForm_model_eq_volumeFormL (o : _root_.Orientation ℝ V (Fin n))
    (hn : Fintype.card (Fin n) = finrank ℝ V) (x : V) :
    riemannianVolumeForm (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn) x = o.volumeFormL := by
  let := (Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn).fact_finrank_tangentSpace x
  have he : _root_.Orientation.map (Fin n) (fromTangentSpaceₗᵢ x).toLinearEquiv
      ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn).orientationAt x) = o := by
    rw [fromTangentSpaceₗᵢ_toLinearEquiv]
    -- `NormedSpace.fromTangentSpace x` is the identity of `V`, as the tangent space is `V`.
    exact Manifold.Orientation.map_orientationAt_model o hn x
  ext v
  have h := ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn).orientationAt x).volumeForm_map
    (fromTangentSpaceₗᵢ x) (fromTangentSpaceₗᵢ x ∘ v)
  rw [he, ← Function.comp_assoc, LinearIsometryEquiv.symm_comp_self, Function.id_comp] at h
  rw [riemannianVolumeForm_apply]
  -- `fromTangentSpaceₗᵢ x ∘ v` is `v`, read in `V`.
  have hv : fromTangentSpaceₗᵢ x ∘ v = v := funext fun i ↦ fromTangentSpaceₗᵢ_apply x (v i)
  exact h.symm.trans ((congrArg o.volumeForm hv).trans (o.volumeFormL_apply v).symm)

end TauCeti
