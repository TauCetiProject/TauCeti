/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Topology.Connected.Clopen
public import TauCeti.Geometry.Manifold.Orientation.Basic

import Mathlib.Tactic.TypeStar
import TauCeti.Geometry.Manifold.Boundary.Invariance.Homeomorph
import TauCeti.Geometry.Manifold.Orientation.Pullback
import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Topology.ConnectedComponents

/-!
# Topological surface invariants

A homeomorphism transports orientability by applying `Homeomorph.pullbackChartedSpace` and
`TauCeti.Manifold.Orientation.pullback` along its inverse. The boundary count is preserved because
`Homeomorph.image_boundary` lets the homeomorphism restrict to the boundary subtypes, which then
have equivalent types of connected components.
-/

public section

open scoped ContDiff Manifold

namespace TauCeti.Surface

/-- A surface is orientable if it admits a smooth half-plane atlas with a tangent orientation. -/
def IsOrientable (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ σ : ChartedSpace (EuclideanHalfSpace 2) M,
    @IsManifold _ _ _ _ _ _ _ (𝓡∂ 2) ∞ M _ σ ∧ @TauCeti.Orientable _ _ _ _ _ _ (𝓡∂ 2) M _ σ

/-- Orientability is witnessed by a half-plane atlas that is both smooth and orientable. -/
theorem isOrientable_iff (M : Type*) [TopologicalSpace M] :
    IsOrientable M ↔ ∃ σ : ChartedSpace (EuclideanHalfSpace 2) M,
      @IsManifold _ _ _ _ _ _ _ (𝓡∂ 2) ∞ M _ σ ∧ @TauCeti.Orientable _ _ _ _ _ _ (𝓡∂ 2) M _ σ :=
  (Iff.rfl)

/-- The number of connected components of the intrinsic boundary, using the `Nat.card`
convention of returning zero when there are infinitely many. -/
noncomputable def boundaryComponentCount (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] : ℕ :=
  Nat.card (ConnectedComponents ((𝓡∂ 2).boundary M))

/-- The boundary count is the natural-number cardinality of the boundary's component type. -/
theorem boundaryComponentCount_def (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] :
    boundaryComponentCount M = Nat.card (ConnectedComponents ((𝓡∂ 2).boundary M)) :=
  (rfl)

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

private theorem isOrientable_of_homeomorph (e : M ≃ₜ N) (h : IsOrientable M) : IsOrientable N := by
  obtain ⟨σ, hσ, ho⟩ := (isOrientable_iff M).mp h
  let := σ
  let := hσ
  let atlas := e.symm.pullbackChartedSpace (H := EuclideanHalfSpace 2)
  let := atlas
  have hAtlas : IsManifold (𝓡∂ 2) ∞ N := e.symm.pullback_isManifold (𝓡∂ 2) ∞
  let := hAtlas
  let d := e.symm.pullbackDiffeomorph (𝓡∂ 2) ∞
  obtain ⟨o⟩ := ho.nonempty_orientation
  exact (isOrientable_iff N).mpr ⟨atlas, hAtlas, ⟨⟨o.pullback (d.contMDiff.of_le (by simp))
    (fun _ ↦ d.isInvertible_mfderiv (by simp)) (Fintype.card_fin _)⟩⟩⟩

/-- Homeomorphisms preserve the existence of an orientable smooth half-plane atlas. -/
theorem isOrientable_homeomorph_iff (e : M ≃ₜ N) : IsOrientable M ↔ IsOrientable N :=
  ⟨isOrientable_of_homeomorph e, isOrientable_of_homeomorph e.symm⟩

/-- Homeomorphisms preserve the boundary count for independently chosen half-plane atlases. -/
theorem boundaryComponentCount_homeomorph [ChartedSpace (EuclideanHalfSpace 2) M]
    [ChartedSpace (EuclideanHalfSpace 2) N] (e : M ≃ₜ N) :
    boundaryComponentCount M = boundaryComponentCount N := by
  let boundaryHomeomorph := (e.isEmbedding.homeomorphImage ((𝓡∂ 2).boundary M)).trans
    (Homeomorph.setCongr (e.image_boundary (𝓡∂ 2) (𝓡∂ 2)))
  simpa only [boundaryComponentCount_def] using
    Nat.card_congr boundaryHomeomorph.connectedComponentsCongr.toEquiv

end TauCeti.Surface
