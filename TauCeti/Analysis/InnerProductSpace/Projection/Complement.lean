/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Projections along orthogonal complements

For topologically complementary submodules `K` and `L` of an inner product space, the projection
`K.projectionOntoL L` onto `K` along `L` is the orthogonal projection onto `K` as soon as `L` is
orthogonal to `K` (`Submodule.coe_projectionOntoL_apply_eq_starProjection`). This applies to both
projections of a decomposition `E = K ⊕ Kᗮ`, since `K ≤ Kᗮᗮ`.

Every class of the quotient `E ⧸ K` has a unique representative orthogonal to `K`, the orthogonal
projection onto `Kᗮ` of any of its representatives. This gives the splitting
`K × (E ⧸ K) ≃ E`, `(a, [v]) ↦ a + v^⊥` (`Submodule.prodQuotientEquivOfOrthogonal`,
`Submodule.prodQuotientEquivOfOrthogonal_apply_mk`).
-/

public section

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The projection onto `K` along a topological complement `L` orthogonal to `K` is the orthogonal
projection onto `K`. -/
theorem coe_projectionOntoL_apply_eq_starProjection {K L : Submodule 𝕜 E}
    [K.HasOrthogonalProjection] (h : IsTopCompl K L) (hL : L ≤ Kᗮ) (x : E) :
    (K.projectionOntoL L h x : E) = K.starProjection x :=
  (eq_starProjection_of_mem_orthogonal' (K.projectionOntoL L h x).property
    (hL (L.projectionOntoL K h.symm x).property)
    (projection_add_projection_eq_self h.isCompl x).symm).symm

/-- The splitting `K × (E ⧸ K) ≃ E`, `(a, [v]) ↦ a + v^⊥`, of an inner product space along a
subspace with an orthogonal projection, where `v^⊥` is the orthogonal projection of `v` onto `Kᗮ`:
each class of `E ⧸ K` is represented by its unique vector orthogonal to `K`. -/
noncomputable def prodQuotientEquivOfOrthogonal (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] :
    (K × (E ⧸ K)) ≃ₗ[𝕜] E :=
  ((LinearEquiv.refl 𝕜 K).prodCongr (K.quotientEquivOfIsCompl Kᗮ K.isCompl_orthogonal)).trans
    (K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal)

/-- The orthogonal splitting sends `(a, [v])` to `a + v^⊥`, where `v^⊥` is the orthogonal
projection of `v` onto `Kᗮ`. -/
@[simp]
theorem prodQuotientEquivOfOrthogonal_apply_mk (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    (a : K) (v : E) :
    K.prodQuotientEquivOfOrthogonal (a, Submodule.Quotient.mk v) = a + Kᗮ.starProjection v := by
  have h := K.isCompl_orthogonal
  -- The components of `v` in `K ⊕ Kᗮ` are its two orthogonal projections.
  have hv : (K.prodEquivOfIsCompl Kᗮ h).symm v =
      (⟨K.starProjection v, K.starProjection_apply_mem v⟩,
        ⟨Kᗮ.starProjection v, Kᗮ.starProjection_apply_mem v⟩) := by
    rw [LinearEquiv.symm_apply_eq, Submodule.coe_prodEquivOfIsCompl',
      K.starProjection_add_starProjection_orthogonal]
  have hq : (K.quotientEquivOfIsCompl Kᗮ h (Submodule.Quotient.mk v) : E) =
      Kᗮ.starProjection v := by
    rw [Submodule.quotientEquivOfIsCompl_apply_mk]
    have h2 := congrArg (fun p : K × Kᗮ ↦ (p.2 : E)) hv
    rwa [Submodule.prodEquivOfIsCompl_symm_apply] at h2
  rw [← hq]
  -- The splitting is `(a, ν) ↦ a + q(ν)` for the isomorphism `q : E ⧸ K ≃ Kᗮ`, by the
  -- definitions of `LinearEquiv.prodCongr` and `Submodule.prodEquivOfIsCompl`.
  rfl

end Submodule
