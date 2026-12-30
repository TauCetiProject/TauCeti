/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Tangent
public import TauCeti.Geometry.Manifold.Instances.OpenBall.Diffeomorph
public import TauCeti.Geometry.Manifold.Measure
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Stable and unstable manifolds are embedded open discs

Let `f` be a Morse function on a compact boundaryless manifold `M` of dimension `n`, `X` a
pseudo-gradient field adapted to `f`, and `x` a critical point of index `k`. The unstable manifold
`W^u(x)` is the image of a smooth embedding of the open unit disc of `ℝᵏ`, sending the centre to
`x`, and the stable manifold `W^s(x)` is the image of a smooth embedding of the open unit disc of
`ℝⁿ⁻ᵏ`. In particular, each is diffeomorphic to an open disc.

This follows from their parametrization by vector spaces of dimensions `k` and `n - k`
(`TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_unstableSet` and its stable version),
since the open unit disc of `ℝᵐ` is diffeomorphic to `ℝᵐ` (`TauCeti.unitBallDiffeomorph`). By the
manifold version of Sard's theorem, the unstable manifold of a critical point of index less than `n`
is therefore a null set. When `k ≥ 2`, removing `x` from `W^u(x)` leaves the image of a punctured
disc of dimension `k`, which is connected.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_unitBall_stableSet`: `W^s(x)` is an
  embedded open disc of dimension `n - k`.
* `TauCeti.IsAdaptedPseudoGradient.exists_isSmoothEmbedding_unitBall_unstableSet`: `W^u(x)` is an
  embedded open disc of dimension `k`.
* `TauCeti.IsAdaptedPseudoGradient.isNullSet_unstableSet`: `W^u(x)` is null when `k < n`.
* `TauCeti.IsAdaptedPseudoGradient.isNullSet_compl_iUnion_unstableSet`: the unstable manifolds of
  the critical points of index `n` cover `M` up to a null set.
* `TauCeti.IsAdaptedPseudoGradient.exists_mem_unstableSet_ne`: `W^u(x)` is not a point when
  `k ≠ 0`.
* `TauCeti.IsAdaptedPseudoGradient.isPreconnected_unstableSet_diff_singleton`: `W^u(x) \ {x}` is
  preconnected when `k ≠ 1`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.1.
-/

public section

open Manifold Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {x : M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- **The stable manifold is an embedded open disc.** For a critical point `x` of index `k` on a
manifold of dimension `n`, the stable manifold `W^s(x)` of the flow of an adapted pseudo-gradient is
the image of a smooth embedding of the open unit disc of `ℝⁿ⁻ᵏ`, sending the centre to `x`. -/
theorem exists_isSmoothEmbedding_unitBall_stableSet
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) :
    ∃ ι : unitBallOpens
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f x))) → M,
      IsSmoothEmbedding
        𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f x)))
        𝓘(ℝ, E) ∞ ι ∧
      range ι = hX.flow.stableSet x ∧ ι ⟨0, zero_mem_unitBallOpens _⟩ = x := by
  obtain ⟨L, hL, ι, hι, hrange, hι0, -⟩ := hX.exists_isSmoothEmbedding_stableSet hx
  obtain ⟨ι', hι', hrange', hι'0⟩ := exists_isSmoothEmbedding_unitBall (Nat.eq_sub_of_add_eq hL) hι
  exact ⟨ι', hι', hrange'.trans hrange, hι'0.trans hι0⟩

/-- **The unstable manifold is an embedded open disc.** For a critical point `x` of index `k` of a
Morse function, the unstable manifold `W^u(x)` of the flow of an adapted pseudo-gradient is the
image of a smooth embedding of the open unit disc of `ℝᵏ`, sending the centre to `x`. -/
theorem exists_isSmoothEmbedding_unitBall_unstableSet (hf : IsMorse 𝓘(ℝ, E) f)
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) :
    ∃ ι : unitBallOpens (EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x))) → M,
      IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
        𝓘(ℝ, E) ∞ ι ∧
      range ι = hX.flow.unstableSet x ∧ ι ⟨0, zero_mem_unitBallOpens _⟩ = x := by
  obtain ⟨L, hL, ι, hι, hrange, hι0, -⟩ := hX.exists_isSmoothEmbedding_unstableSet hf hx
  obtain ⟨ι', hι', hrange', hι'0⟩ := exists_isSmoothEmbedding_unitBall hL hι
  exact ⟨ι', hι', hrange'.trans hrange, hι'0.trans hι0⟩

/-- **The unstable manifolds of nonmaximal index are null.** The unstable manifold of a critical
point of a Morse function of index less than `dim M` is the image of a smooth embedding of a disc
of smaller dimension, so its images in all charts are null. -/
theorem isNullSet_unstableSet [MeasurableSpace E] [BorelSpace E] (hf : IsMorse 𝓘(ℝ, E) f)
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f x < Module.finrank ℝ E) :
    IsNullSet 𝓘(ℝ, E) (hX.flow.unstableSet x) := by
  obtain ⟨ι, hι, hrange, -⟩ := hX.exists_isSmoothEmbedding_unitBall_unstableSet hf hx
  rw [← hrange, ← image_univ]
  exact isNullSet_image_of_finrank_lt_finrank (by simpa using hind)
    fun y _ ↦ hι.contMDiff.mdifferentiableAt (by simp)

/-- **The unstable manifolds of top index cover `M` up to a null set.** Every point of `M` lies on
the unstable manifold of a critical point, and those of index less than `dim M` are null. -/
theorem isNullSet_compl_iUnion_unstableSet [MeasurableSpace E] [BorelSpace E]
    (hf : IsMorse 𝓘(ℝ, E) f) :
    IsNullSet 𝓘(ℝ, E) (⋃ p : {p : criticalPoints 𝓘(ℝ, E) f //
      manifoldMorseIndex 𝓘(ℝ, E) f p = Module.finrank ℝ E}, hX.flow.unstableSet p.val.val)ᶜ := by
  have hN : IsNullSet 𝓘(ℝ, E) (⋃ x ∈ {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧
      manifoldMorseIndex 𝓘(ℝ, E) f x < Module.finrank ℝ E}, hX.flow.unstableSet x) :=
    IsNullSet.biUnion (hf.finite_criticalPoints.subset
      fun _ hx ↦ mem_criticalPoints_iff_mfderiv_eq_zero.2 (by exact hx.1)).countable
      fun x hx ↦ hX.isNullSet_unstableSet hf hx.1 hx.2
  refine hN.mono fun y hy ↦ ?_
  obtain ⟨x, hx, hyx⟩ := hX.exists_tendsto_atBot y
  have hyx := Flow.mem_unstableSet.2 hyx
  refine mem_biUnion ⟨hx, manifoldMorseIndex_le_finrank.lt_of_ne fun h ↦ hy ?_⟩ hyx
  exact mem_iUnion.2 ⟨⟨⟨x, mem_criticalPoints_iff_mfderiv_eq_zero.2 hx⟩, h⟩, hyx⟩

/-- **The unstable manifold of a critical point of positive index is not a point.** -/
theorem exists_mem_unstableSet_ne (hf : IsMorse 𝓘(ℝ, E) f) (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0)
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f x ≠ 0) :
    ∃ y ∈ hX.flow.unstableSet x, y ≠ x := by
  obtain ⟨L, hL, ι, hι, hrange, hι0, -⟩ := hX.exists_isSmoothEmbedding_unstableSet hf hx
  have : Nontrivial L := Module.finrank_pos_iff.1 (hL ▸ Nat.pos_of_ne_zero hk)
  obtain ⟨u, hu⟩ := exists_ne (0 : L)
  exact ⟨ι u, hrange ▸ mem_range_self u, fun he ↦ hu (hι.isEmbedding.injective (he.trans hι0.symm))⟩

/-- **The punctured unstable manifold is connected.** For a critical point `x` of a Morse function
whose index is not `1`, the unstable manifold `W^u(x)` with `x` removed is preconnected: it is empty
in index `0`, and otherwise the image of a punctured vector space of dimension at least `2`. In
index `1` it consists of two trajectories. -/
theorem isPreconnected_unstableSet_diff_singleton (hf : IsMorse 𝓘(ℝ, E) f)
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) (hk : manifoldMorseIndex 𝓘(ℝ, E) f x ≠ 1) :
    IsPreconnected (hX.flow.unstableSet x \ {x}) := by
  by_cases hk0 : manifoldMorseIndex 𝓘(ℝ, E) f x = 0
  · rw [hX.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero hf hx hk0, sdiff_self]
    exact isPreconnected_empty
  obtain ⟨L, hL, ι, hι, hrange, hι0, -⟩ := hX.exists_isSmoothEmbedding_unstableSet hf hx
  have hrank : 1 < Module.rank ℝ L := by
    rw [← Module.finrank_eq_rank, hL]
    exact_mod_cast (by omega : 1 < manifoldMorseIndex 𝓘(ℝ, E) f x)
  have hdiff : hX.flow.unstableSet x \ {x} = ι '' {0}ᶜ := by
    rw [compl_eq_univ_sdiff, image_sdiff hι.isEmbedding.injective, image_univ, image_singleton, hι0,
      hrange]
  rw [hdiff]
  exact (isConnected_compl_singleton_of_one_lt_rank hrank 0).isPreconnected.image ι
    hι.isEmbedding.continuous.continuousOn

end IsAdaptedPseudoGradient

end TauCeti
