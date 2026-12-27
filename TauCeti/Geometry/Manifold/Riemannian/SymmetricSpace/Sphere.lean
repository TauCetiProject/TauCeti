/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.SymmetricSpace.Basic
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.FirstOrder

/-!
# The round sphere as a Riemannian symmetric space

The reflection `x ↦ 2 ⟪p, x⟫ p - x` of a Euclidean space in the line `ℝ p` fixes `p` and is `-1` on
the orthogonal complement of `p`, which is the tangent space at `p` of the unit sphere. It restricts
to a symmetry of the unit sphere at `p`, so the round sphere is a Riemannian symmetric space.

## Main results

* `TauCeti.isSymmetryAt_unitSphereRiemannianIsometry_reflection`: the restriction of the reflection
  in the line `ℝ p` is a symmetry at `p`.
* `TauCeti.isRiemannianSymmetricSpace_sphere`: the round sphere is a Riemannian symmetric space.
-/

public section

open Bundle Metric Module
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
  [Fact (finrank ℝ E = n + 1)]

/-- **The reflection in the line `ℝ p` restricts to a symmetry at `p` of the unit sphere.** -/
theorem isSymmetryAt_unitSphereRiemannianIsometry_reflection (p : sphere (0 : E) 1) :
    RiemannianIsometry.IsSymmetryAt (I := 𝓡 n)
      ((ℝ ∙ (p : E)).reflection.unitSphereRiemannianIsometry) p where
  involutive x := Subtype.ext (by simp)
  apply_self := Subtype.ext (by
    simpa using Submodule.reflection_mem_subspace_eq_self
      (Submodule.mem_span_singleton_self (p : E)))
  mfderiv_apply v := by
    have h : (ℝ ∙ (p : E)).reflection.toLinearIsometry =
        (LinearIsometryEquiv.neg ℝ (E := TangentSpace (𝓡 n) p)).extendSphereTangent.toLinearIsometry
        := by
      rw [LinearIsometryEquiv.eq_extendSphereTangent_iff]
      refine ⟨Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _),
        fun w ↦ ?_⟩
      have hw : mfderiv (𝓡 n) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) p w ∈ (ℝ ∙ (p : E))ᗮ := by
        rw [← range_mvfderiv_subtypeVal (n := n) p]
        exact ⟨w, rfl⟩
      rw [LinearIsometryEquiv.coe_neg, map_neg]
      exact Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hw
    have hcoe := (LinearIsometryEquiv.coe_unitSphereRiemannianIsometry (n := n) (k := n) _).trans
      (congrArg (fun e : E ≃ₗᵢ[ℝ] E ↦ (⇑e.unitSphereEquiv : sphere (0 : E) 1 → sphere (0 : E) 1))
        (LinearIsometryEquiv.toLinearIsometry_injective h))
    refine (congrArg (fun f : sphere (0 : E) 1 → sphere (0 : E) 1 ↦
      (mfderiv (𝓡 n) (𝓡 n) f p v : EuclideanSpace ℝ (Fin n))) hcoe).trans ?_
    exact DFunLike.congr_fun
      (LinearIsometryEquiv.mfderiv_unitSphereEquiv_extendSphereTangent _) v

/-- **The round sphere is a Riemannian symmetric space.** -/
instance isRiemannianSymmetricSpace_sphere :
    IsRiemannianSymmetricSpace (𝓡 n) (sphere (0 : E) 1) where
  exists_isSymmetryAt p := ⟨_, isSymmetryAt_unitSphereRiemannianIsometry_reflection p⟩

end TauCeti
