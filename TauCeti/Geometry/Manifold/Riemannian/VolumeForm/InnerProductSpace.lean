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
  -- The identity of `V` is an isometry from the tangent space at `x`.
  let e : TangentSpace 𝓘(ℝ, V) x ≃ₗᵢ[ℝ] V :=
    ⟨LinearEquiv.refl ℝ V, fun v ↦ (norm_tangentSpace_vectorSpace (x := x) (v := v)).symm⟩
  have he : _root_.Orientation.map (Fin n) e.toLinearEquiv
      ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn).orientationAt x) = o := by
    rw [Manifold.Orientation.orientationAt_model]
    exact Equiv.ext_iff.mp (_root_.Orientation.map_refl (R := ℝ) (M := V) (Fin n)) o
  ext v
  have h := ((Manifold.Orientation.model (I := 𝓘(ℝ, V)) o hn).orientationAt x).volumeForm_map e
    (e ∘ v)
  rw [he, ← Function.comp_assoc, LinearIsometryEquiv.symm_comp_self, Function.id_comp] at h
  rw [riemannianVolumeForm_apply]
  -- `e ∘ v` is `v`, read in `V`.
  exact h.symm.trans (o.volumeFormL_apply _).symm

end TauCeti
