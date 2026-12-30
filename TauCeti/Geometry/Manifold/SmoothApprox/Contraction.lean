/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.Homotopy.Path
import TauCeti.Geometry.Manifold.SmoothApprox.Basic

/-!
# Smooth contractions of contractible open sets

A contractible open subset `U` of a finite-dimensional real normed space admits, for every
`c₀ ∈ U`, a smooth map `Γ : ℝ × U → U` with `Γ (0, x) = x` and `Γ (1, x) = c₀`
(`TauCeti.exists_contMDiff_contraction_of_contractibleSpace`). The definition of contractibility
only provides a continuous contraction.

For a set which is star-convex about `c₀`, straight-line interpolation is a smooth contraction
(`TauCeti.exists_contMDiff_contraction_of_starConvex`). In general the identity of `U` and the
constant map `c₀` are homotopic smooth maps into a manifold embedded in a vector space, hence
smoothly homotopic (`TauCeti.SmoothEmbedding.exists_contMDiff_homotopy`).

## Main results

* `TauCeti.exists_contMDiff_contraction_of_contractibleSpace`: the smooth contraction.

## References

* M. W. Hirsch, *Differential Topology*, Springer GTM 33 (1976), Chapter 2, Section 2 (relative
  smooth approximation).
-/

public section

open Manifold TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- **Contractible open sets are smoothly contractible.** A contractible open subset `U` of a
finite-dimensional real normed space has a smooth contraction to each of its points `c₀`, defined
for all times: a smooth map `Γ : ℝ × U → U` with `Γ (0, x) = x` and `Γ (1, x) = c₀`. -/
theorem exists_contMDiff_contraction_of_contractibleSpace (U : Opens F) [ContractibleSpace U]
    (c₀ : U) : ∃ Γ : ℝ × U → U, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ Γ ∧
      (∀ x, Γ (0, x) = x) ∧ ∀ x, Γ (1, x) = c₀ := by
  have h : (ContinuousMap.id U).Homotopic (ContinuousMap.const U c₀) := by
    obtain ⟨y, hy⟩ := id_nullhomotopic U
    exact hy.trans (ContinuousMap.homotopic_const_iff.2 (PathConnectedSpace.joined y c₀))
  -- The inclusion `U → F` is a smooth embedding, so homotopic smooth maps are smoothly homotopic.
  have : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  obtain ⟨K, hK, hK₀, hK₁⟩ := (SmoothEmbedding.ofIsSmoothEmbedding _
    (IsSmoothEmbedding.of_opens (I := 𝓘(ℝ, F)) (n := ∞) U)).exists_contMDiff_homotopy ⊤
      contMDiff_id contMDiff_const h
  exact ⟨fun p ↦ K (p.2, p.1), hK.comp (contMDiff_snd.prodMk contMDiff_fst), hK₀, hK₁⟩

end TauCeti
