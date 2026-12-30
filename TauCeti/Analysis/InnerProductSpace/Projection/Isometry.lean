/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Basic
import TauCeti.Analysis.InnerProductSpace.Projection.Basic

/-!
# Orthogonal projections under linear isometric equivalences

A linear isometric equivalence `U : V₁ ≃ₗᵢ[𝕜] V₂` identifying a submodule `E₁` with `E₂`
intertwines their orthogonal projections `orthogonalProjectionOnto` via the restricted isometry
`LinearIsometryEquiv.restrictSubmoduleIsometry`.

## Main results

* `LinearIsometryEquiv.orthogonalProjectionOnto_apply`: compatibility of
  `Submodule.orthogonalProjectionOnto` with `LinearIsometryEquiv.restrictSubmoduleIsometry`.
-/

public section

namespace LinearIsometryEquiv

variable {𝕜 V₁ V₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁]
  [NormedAddCommGroup V₂] [InnerProductSpace 𝕜 V₂]
  {E₁ : Submodule 𝕜 V₁} {E₂ : Submodule 𝕜 V₂}
  [E₁.HasOrthogonalProjection] [E₂.HasOrthogonalProjection]

/-- A linear isometric equivalence identifying `E₁` with `E₂` intertwines their orthogonal
projections via `LinearIsometryEquiv.restrictSubmoduleIsometry`. -/
theorem orthogonalProjectionOnto_apply (U : V₁ ≃ₗᵢ[𝕜] V₂)
    (hE : ∀ v : E₁, U (v : V₁) ∈ E₂) (hE' : ∀ v : E₂, U.symm (v : V₂) ∈ E₁) (v : V₁) :
    E₂.orthogonalProjectionOnto (U v) =
      U.restrictSubmoduleIsometry hE hE' (E₁.orthogonalProjectionOnto v) := by
  have hmap : E₁.map (U.toLinearEquiv : V₁ →ₗ[𝕜] V₂) = E₂ := Submodule.ext fun y ↦ by
    rw [Submodule.mem_map_equiv]
    exact ⟨fun hy ↦ by simpa only [U.apply_symm_apply] using hE ⟨U.symm y, hy⟩,
      fun hy ↦ hE' ⟨y, hy⟩⟩
  apply Subtype.ext
  rw [Submodule.coe_orthogonalProjectionOnto_apply, U.coe_restrictSubmoduleIsometry_apply,
    ← Submodule.starProjection_congr hmap (U v), Submodule.starProjection_map_apply,
    U.symm_apply_apply, Submodule.coe_orthogonalProjectionOnto_apply]

end LinearIsometryEquiv
