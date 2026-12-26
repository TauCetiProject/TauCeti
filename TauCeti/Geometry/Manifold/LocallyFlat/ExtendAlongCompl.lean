/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Complement
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# Slice charts followed by an extension along a complement

Let `W` and `Z` be topological complements in a normed space `E`. A slice chart `ψ` of `P` onto
`Z`, followed by the extension `PartialDiffeomorph.extendAlongCompl` of a partial diffeomorphism
`ρ` of `W` with `ρ 0 = 0`, is still a slice chart of `P` onto `Z`
(`TauCeti.IsSliceChart.trans_extendAlongCompl`). The extension lies in `Z` exactly where
`ρ ∘ pr_W` vanishes, that is, where `pr_W` does.
-/

public section

open Set Submodule
open scoped Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {W Z : Submodule 𝕜 E} {n : WithTop ℕ∞} {G N : Type*} [TopologicalSpace G]
  [TopologicalSpace N] [ChartedSpace G N] {J : ModelWithCorners 𝕜 E G}
  {ψ : PartialDiffeomorph J 𝓘(𝕜, E) N E n} {P : Set N}

/-- A slice chart `ψ` of `P` onto `Z`, followed by the extension along `Z` of a partial
diffeomorphism `ρ` of `W` with `ρ 0 = 0`, is still a slice chart of `P` onto `Z`. -/
theorem IsSliceChart.trans_extendAlongCompl (hψP : IsSliceChart ψ.toOpenPartialHomeomorph Z P)
    (h : W.IsTopCompl Z) {ρ : PartialDiffeomorph 𝓘(𝕜, W) 𝓘(𝕜, W) W W n}
    (h0 : (0 : W) ∈ ρ.source) (hρ0 : ρ 0 = 0) (c : Z) :
    IsSliceChart (ψ.trans (ρ.extendAlongCompl h c)).toOpenPartialHomeomorph Z P := by
  refine isSliceChart_iff.2 fun y hy ↦ ?_
  simp only [PartialDiffeomorph.toOpenPartialHomeomorph_source, PartialDiffeomorph.trans_source,
    PartialDiffeomorph.extendAlongCompl_source, mem_inter_iff, mem_preimage] at hy
  simp only [hψP.mem_iff hy.1, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
    PartialDiffeomorph.coe_trans, Function.comp_apply, SetLike.mem_coe,
    PartialDiffeomorph.extendAlongCompl_apply_mem_iff]
  rw [← projectionOntoL_apply_eq_zero_iff h]
  exact ⟨fun h1 ↦ h1 ▸ hρ0, fun h1 ↦ ρ.injOn hy.2 h0 (h1.trans hρ0.symm)⟩

end TauCeti
