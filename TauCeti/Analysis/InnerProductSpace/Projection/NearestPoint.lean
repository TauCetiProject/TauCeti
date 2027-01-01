/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.Analysis.InnerProductSpace.Symmetric.Projection

/-!
# The derivative of a nearest-point projection

An idempotent bounded operator `P` on an inner product space for which `‖x - P x‖ ≤ ‖x‖` for every
`x` is the orthogonal projection onto its range: `1 - P` is an idempotent which does not increase
norms, hence an orthogonal projection
(`LinearMap.IsIdempotentElem.isSymmetricProjection_iff_norm_apply_le`). In particular the range of
`P` admits an orthogonal projection, also when the space is not complete.

If a map `r` satisfies `‖z - r z‖ ≤ ‖z - y‖` for `z` near a point `y`, as a nearest-point projection
onto a set containing `y` does, then its derivative `D` at `y` satisfies `‖v - D v‖ ≤ ‖v‖`. Hence
an idempotent derivative of such a map is an orthogonal projection.

## Main results

* `IsIdempotentElem.isSymmetricProjection_of_norm_sub_apply_le`: an idempotent operator with
  `‖x - P x‖ ≤ ‖x‖` is a symmetric projection.
* `IsIdempotentElem.eq_starProjection_of_norm_sub_apply_le`: such an operator is the orthogonal
  projection onto its range.
* `HasFDerivAt.norm_sub_apply_le_of_eventually_norm_sub_le`: the bound on the derivative.
* `HasFDerivAt.eq_starProjection_of_eventually_norm_sub_le`: an idempotent derivative at `y` of a
  map moving the points `z` near `y` by at most `‖z - y‖` is an orthogonal projection.
-/

public section

open Filter Topology
open scoped InnerProductSpace

section NormedSpace

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {r : E → E} {D : E →L[𝕜] E} {y : E}

/-- If `r` moves every point `z` near `y` by at most `‖z - y‖`, then its derivative `D` at `y`
satisfies `‖v - D v‖ ≤ ‖v‖`. -/
theorem HasFDerivAt.norm_sub_apply_le_of_eventually_norm_sub_le (hD : HasFDerivAt r D y)
    (h : ∀ᶠ z in 𝓝 y, ‖z - r z‖ ≤ ‖z - y‖) (v : E) : ‖v - D v‖ ≤ ‖v‖ := by
  have hy : r y = y := by simpa [sub_eq_zero, eq_comm] using h.self_of_nhds
  have hle : ‖ContinuousLinearMap.id 𝕜 E - D‖ ≤ 1 :=
    ((hasFDerivAt_id y).sub hD).le_of_lip' zero_le_one (h.mono fun z hz ↦ by simpa [hy] using hz)
  simpa using (ContinuousLinearMap.id 𝕜 E - D).le_of_opNorm_le hle v

end NormedSpace

section InnerProductSpace

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- An idempotent bounded operator `P` on an inner product space with `‖x - P x‖ ≤ ‖x‖` for every
`x` is a symmetric projection. -/
theorem IsIdempotentElem.isSymmetricProjection_of_norm_sub_apply_le {P : E →L[𝕜] E}
    (hP : IsIdempotentElem P) (h : ∀ x, ‖x - P x‖ ≤ ‖x‖) :
    (P : E →ₗ[𝕜] E).IsSymmetricProjection := by
  have hidem : IsIdempotentElem (P : E →ₗ[𝕜] E) :=
    ContinuousLinearMap.IsIdempotentElem.toLinearMap hP
  -- `1 - P` is idempotent and does not increase norms, so it is a symmetric projection
  have h' := (LinearMap.IsIdempotentElem.isSymmetricProjection_iff_norm_apply_le hidem.one_sub).2 h
  exact ⟨hidem, by simpa using LinearMap.IsSymmetric.one.sub h'.isSymmetric⟩

/-- An idempotent bounded operator `P` on an inner product space with `‖x - P x‖ ≤ ‖x‖` for every
`x` is the orthogonal projection onto its range. -/
theorem IsIdempotentElem.eq_starProjection_of_norm_sub_apply_le {P : E →L[𝕜] E}
    (hP : IsIdempotentElem P) (h : ∀ x, ‖x - P x‖ ≤ ‖x‖) :
    ∃ _ : P.range.HasOrthogonalProjection, P = P.range.starProjection := by
  obtain ⟨hproj, heq⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.1
    (hP.isSymmetricProjection_of_norm_sub_apply_le h)
  exact ⟨hproj, ContinuousLinearMap.coe_injective heq⟩

/-- **The derivative of a nearest-point projection.** If `r` moves every point `z` near `y` by at
most `‖z - y‖` and its derivative at `y` is idempotent, then the derivative is the orthogonal
projection onto its range. -/
theorem HasFDerivAt.eq_starProjection_of_eventually_norm_sub_le {r : E → E} {D : E →L[𝕜] E} {y : E}
    (hD : HasFDerivAt r D y) (hidem : IsIdempotentElem D)
    (h : ∀ᶠ z in 𝓝 y, ‖z - r z‖ ≤ ‖z - y‖) :
    ∃ _ : D.range.HasOrthogonalProjection, D = D.range.starProjection :=
  hidem.eq_starProjection_of_norm_sub_apply_le
    (hD.norm_sub_apply_le_of_eventually_norm_sub_le h)

end InnerProductSpace
