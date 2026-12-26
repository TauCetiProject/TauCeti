/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Charts from local diffeomorphisms of the model space

The inverse of a chart of the maximal atlas is a local diffeomorphism from the model space
(`OpenPartialHomeomorph.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas`). Conversely, for any model
with corners, a local diffeomorphism from the model space is near each point the inverse of a chart
of the maximal atlas (`IsLocalDiffeomorphAt.exists_mem_maximalAtlas_eqOn_symm`).
-/

public section

open Set
open scoped ContDiff Manifold

namespace IsLocalDiffeomorphAt

/-- A map `ψ` from the model space `H` that is a local diffeomorphism at `w` parametrizes a chart:
there is a chart of the maximal atlas around `ψ w` whose inverse is `ψ`. -/
theorem exists_mem_maximalAtlas_eqOn_symm {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
    [IsManifold I n M] {ψ : H → M} {w : H} (h : IsLocalDiffeomorphAt I I n ψ w) :
    ∃ e ∈ IsManifold.maximalAtlas I n M, w ∈ e.target ∧ EqOn e.symm ψ e.target := by
  let e := h.localInverse.toOpenPartialHomeomorph
  refine ⟨e, (IsManifold.mem_maximalAtlas_iff_contMDiffOn e).2 ⟨h.localInverse.contMDiffOn_toFun,
    h.localInverse.contMDiffOn_invFun⟩, h.localInverse_mem_target, fun y hy ↦ ?_⟩
  exact (h.localInverse_right_inv (e.map_target hy)).symm.trans (congrArg ψ (e.right_inv hy))

end IsLocalDiffeomorphAt
