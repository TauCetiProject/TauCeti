/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.ContMDiffMap.Extension

/-!
# Pushing smooth functions forward along local diffeomorphisms

Let `κ : N → M` be a local diffeomorphism at `p`. A vector-valued function `g` that is smooth near
`p` factors near `p` through `κ` via a global smooth function on `M`: there is
`G : C^n⟮I, M; 𝓘(ℝ, F), F⟯` with `G ∘ κ = g` near `p`
(`IsLocalDiffeomorphAt.exists_contMDiffMap_comp_eventuallyEq`). Near `κ p`, `G` is `g` composed
with a local inverse of `κ`; it is extended to the whole of `M` by a bump function
(`ContMDiffOn.exists_contMDiffMap_eventuallyEq`).

Taking for `g` the inclusion of an open subset `U` of a normed space, a local diffeomorphism
`κ : U → M` has, near each point, an inverse that extends to a smooth function on the whole of `M`.
-/

public section

open Filter
open scoped ContDiff Manifold Topology

variable {E E' F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞}

/-- **Smooth functions factor through local diffeomorphisms.** If `κ : N → M` is a `C^n` local
diffeomorphism at `p` and `g : N → F` is `C^n` on a neighbourhood of `p`, then `g = G ∘ κ` near `p`
for a globally `C^n` function `G` on `M`. -/
theorem IsLocalDiffeomorphAt.exists_contMDiffMap_comp_eventuallyEq {κ : N → M} {p : N}
    (hκ : IsLocalDiffeomorphAt J I n κ p) {g : N → F} {s : Set N}
    (hg : ContMDiffOn J 𝓘(ℝ, F) n g s) (hs : s ∈ 𝓝 p) :
    ∃ G : C^n⟮I, M; 𝓘(ℝ, F), F⟯, (G : M → F) ∘ κ =ᶠ[𝓝 p] g := by
  have hinv : hκ.localInverse (κ p) = p :=
    hκ.localInverse_left_inv hκ.localInverse_mem_target
  have hsrc : hκ.localInverse.source ∈ 𝓝 (κ p) :=
    hκ.localInverse_open_source.mem_nhds hκ.localInverse_mem_source
  have hpre : hκ.localInverse ⁻¹' s ∈ 𝓝 (κ p) :=
    hκ.continuousAt_localInverse.preimage_mem_nhds (by rwa [hinv])
  obtain ⟨G, hG⟩ := ContMDiffOn.exists_contMDiffMap_eventuallyEq
    (hg.comp (hκ.contMDiffOn_localInverse.mono Set.inter_subset_left) fun _ hy ↦ hy.2)
    (Filter.inter_mem hsrc hpre)
  refine ⟨G, ?_⟩
  filter_upwards [hκ.contMDiffAt.continuousAt.eventually hG,
    hκ.localInverse_eventuallyEq_left] with y hy hy'
  exact hy.trans (congrArg g hy')
