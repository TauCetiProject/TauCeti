/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Exponential
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Restriction

/-!
# Geodesic completeness of open subsets of Euclidean space

The geodesics of an open subset `U` of a finite-dimensional real inner product space `F`, with the
flat metric, are the affine segments contained in `U`. So `U` is geodesically complete at one of its
points only if it contains every line through that point, that is, if `U = F`.

## Main results

* `TauCeti.opens_eq_top_of_isGeodesicallyCompleteAt`: a nonempty open subset of Euclidean space
  which is geodesically complete at one of its points is the whole space.
-/

public section

open Bundle Manifold Set TopologicalSpace
open scoped ContDiff Manifold TauCeti

noncomputable section

namespace TauCeti

open TauCeti.Manifold

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A nonempty open subset of Euclidean space which is geodesically complete at one of its points
is the whole space. -/
theorem opens_eq_top_of_isGeodesicallyCompleteAt {U : Opens F} {p : U}
    (h : IsGeodesicallyCompleteAt 𝓘(ℝ, F) U p) : U = ⊤ := by
  refine Opens.ext (eq_univ_of_forall fun q ↦ ?_)
  have hf := IsLocalRiemannianIsometry.subtype_val (I := 𝓘(ℝ, F)) U
  obtain ⟨v, hv⟩ := hf.mfderiv_surjective p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (p : F)).symm
    (q - p))
  have hexp := hf.riemannianExp_mfderiv h v
  rw [hv, riemannianExp_model_space, ContinuousLinearEquiv.apply_symm_apply,
    add_sub_cancel] at hexp
  rw [hexp]
  exact Subtype.property _

end TauCeti
