/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Charts from local diffeomorphisms

For manifolds modelled on a normed space `E` with the trivial model `𝓘(𝕜, E)`, extended charts are
the charts themselves. So a chart `c` of the maximal atlas at `f x` pulls back along a local
diffeomorphism `f` at `x` to a chart `e` of the maximal atlas at `x` with `e x = c (f x)`, in which
`f` reads as the identity: near `e x`, `f ∘ e.symm` agrees with `c.symm`. Composing with a function
`F` on the target (`Filter.EventuallyEq.fun_comp`), `F ∘ f` reads in `e` as `F` reads in `c`, so
local notions defined through charts of the maximal atlas pass from `F` to `F ∘ f`.

For any model with corners, a local diffeomorphism from the model space is the inverse of a chart of
the maximal atlas near the point.

## Main results

* `IsLocalDiffeomorphAt.exists_mem_maximalAtlas_comp_symm_eventuallyEq`: the pullback of a chart of
  the maximal atlas at `f x`.
* `IsLocalDiffeomorphAt.exists_mem_maximalAtlas_comp_symm_eventuallyEq_chartAt`: the pullback of
  the preferred chart at `f x`.
* `IsLocalDiffeomorphAt.exists_mem_maximalAtlas_eqOn_symm`: a local diffeomorphism from the model
  space parametrizes a chart of the maximal atlas.
-/

public section

open Set
open scoped ContDiff Manifold Topology

namespace IsLocalDiffeomorphAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {N : Type*}
  [TopologicalSpace N] [ChartedSpace E N] {n : ℕ∞ω} [IsManifold 𝓘(𝕜, E) n M] {f : M → N} {x : M}

/-- A chart `c` of the maximal `C^n` atlas of `N` at `f x` pulls back along a `C^n` local
diffeomorphism `f` at `x` to a chart `e` of the maximal `C^n` atlas of `M` at `x` with
`e x = c (f x)`, in which `f` reads as the identity: near `e x`, `f ∘ e.symm` agrees with
`c.symm`. -/
theorem exists_mem_maximalAtlas_comp_symm_eventuallyEq
    (hf : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) n f x) {c : OpenPartialHomeomorph N E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n N) (hfx : f x ∈ c.source) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M, x ∈ e.source ∧ e x = c (f x) ∧
      f ∘ e.symm =ᶠ[𝓝 (e x)] c.symm := by
  simpa only [OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.comp_apply, id_eq] using hf.exists_mem_maximalAtlas_extend_eventuallyEq hc hfx

/-- The preferred chart at `f x` pulls back along a `C^n` local diffeomorphism `f` at `x` to a chart
`e` of the maximal `C^n` atlas of `M` at `x` with `e x = chartAt E (f x) (f x)`, in which `f` reads
as the identity: near `e x`, `f ∘ e.symm` agrees with `(chartAt E (f x)).symm`. -/
theorem exists_mem_maximalAtlas_comp_symm_eventuallyEq_chartAt [IsManifold 𝓘(𝕜, E) n N]
    (hf : IsLocalDiffeomorphAt 𝓘(𝕜, E) 𝓘(𝕜, E) n f x) :
    ∃ e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M, x ∈ e.source ∧ e x = chartAt E (f x) (f x) ∧
      f ∘ e.symm =ᶠ[𝓝 (e x)] (chartAt E (f x)).symm :=
  hf.exists_mem_maximalAtlas_comp_symm_eventuallyEq (IsManifold.chart_mem_maximalAtlas (f x))
    (mem_chart_source E (f x))

omit [ChartedSpace E M] [IsManifold 𝓘(𝕜, E) n M] in
/-- A map `ψ` from the model space `H` that is a local diffeomorphism at `w` parametrizes a chart:
there is a chart of the maximal atlas around `ψ w` whose inverse is `ψ`. -/
theorem exists_mem_maximalAtlas_eqOn_symm {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [ChartedSpace H M] [IsManifold I n M] {ψ : H → M} {w : H}
    (h : IsLocalDiffeomorphAt I I n ψ w) :
    ∃ e ∈ IsManifold.maximalAtlas I n M, w ∈ e.target ∧ EqOn e.symm ψ e.target := by
  let e := h.localInverse.toOpenPartialHomeomorph
  refine ⟨e, (IsManifold.mem_maximalAtlas_iff_contMDiffOn e).2 ⟨h.localInverse.contMDiffOn_toFun,
    h.localInverse.contMDiffOn_invFun⟩, h.localInverse_mem_target, fun y hy ↦ ?_⟩
  exact (h.localInverse_right_inv (e.map_target hy)).symm.trans (congrArg ψ (e.right_inv hy))

end IsLocalDiffeomorphAt
