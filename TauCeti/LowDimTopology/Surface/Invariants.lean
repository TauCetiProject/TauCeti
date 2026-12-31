/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import TauCeti.Geometry.Manifold.Orientation.Basic

import Mathlib.SetTheory.Cardinal.NatCard
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.Invariance.Homeomorph
import TauCeti.Geometry.Manifold.Orientation.Pullback.Homeomorph
import TauCeti.Topology.ConnectedComponents

/-!
# Topological surface invariants

Orientability and the number of boundary components are invariant under homeomorphisms. In the
classification of compact connected surfaces, orientability distinguishes the orientable and
nonorientable families. The number of boundary components together with the Euler characteristic
then determines the genus in the orientable family or the number of crosscaps in the nonorientable
family.

The inverse homeomorphism pulls back a smooth atlas via `Homeomorph.pullback_isManifold`, and
`Homeomorph.pullback_orientable` transports the chart signs to that atlas. For the boundary count,
`Homeomorph.boundaryCongr` restricts the homeomorphism to the boundary subtypes, and
`Homeomorph.connectedComponentsCongr` induces their component equivalence. The boundary of a
compact charted surface is compact and locally connected by its one-dimensional atlas, so it has
finitely many connected components.
-/

public section

open scoped ContDiff Manifold

universe u v

namespace TauCeti.Surface

/-- A surface is orientable if it admits a smooth half-plane atlas with a tangent orientation. -/
def IsOrientable (M : Type u) [TopologicalSpace M] : Prop :=
  ∃ σ : ChartedSpace (EuclideanHalfSpace 2) M,
    @IsManifold _ _ _ _ _ _ _ (𝓡∂ 2) ∞ M _ σ ∧ @TauCeti.Orientable _ _ _ _ _ _ (𝓡∂ 2) M _ σ

/-- Orientability is witnessed by a half-plane atlas that is both smooth and orientable. -/
theorem isOrientable_iff (M : Type u) [TopologicalSpace M] :
    IsOrientable M ↔ ∃ σ : ChartedSpace (EuclideanHalfSpace 2) M,
      @IsManifold _ _ _ _ _ _ _ (𝓡∂ 2) ∞ M _ σ ∧ @TauCeti.Orientable _ _ _ _ _ _ (𝓡∂ 2) M _ σ :=
  (Iff.rfl)

/-- The number of connected components of the intrinsic boundary, using the `Nat.card`
convention of returning zero when there are infinitely many. -/
noncomputable def boundaryComponentCount (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] : ℕ :=
  Nat.card (ConnectedComponents ((𝓡∂ 2).boundary M))

/-- The boundary count is the natural-number cardinality of the boundary's component type. -/
theorem boundaryComponentCount_def (M : Type u) [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] :
    boundaryComponentCount M = Nat.card (ConnectedComponents ((𝓡∂ 2).boundary M)) :=
  (rfl)

variable (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 2) M]

/-- A boundaryless surface has zero boundary components. -/
@[simp]
theorem boundaryComponentCount_eq_zero_of_boundaryless [BoundarylessManifold (𝓡∂ 2) M] :
    boundaryComponentCount M = 0 := by
  have : IsEmpty (ConnectedComponents ((𝓡∂ 2).boundary M)) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  rw [boundaryComponentCount_def]
  exact Nat.card_of_isEmpty

/-- A surface with connected boundary has one boundary component. -/
@[simp]
theorem boundaryComponentCount_eq_one_of_connected [ConnectedSpace ((𝓡∂ 2).boundary M)] :
    boundaryComponentCount M = 1 := by
  rw [boundaryComponentCount_def]
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

/-- A surface with finitely many boundary components has count zero exactly when its boundary is
empty. -/
theorem boundaryComponentCount_eq_zero_iff_of_finite
    [Finite (ConnectedComponents ((𝓡∂ 2).boundary M))] :
    boundaryComponentCount M = 0 ↔ (𝓡∂ 2).boundary M = ∅ := by
  rw [boundaryComponentCount_def, Finite.card_eq_zero_iff, ConnectedComponents.isEmpty_iff_isEmpty,
    Set.isEmpty_coe_sort]

/-- A compact charted surface has zero boundary components exactly when its boundary is empty. -/
@[simp]
theorem boundaryComponentCount_eq_zero_iff [CompactSpace M] :
    boundaryComponentCount M = 0 ↔ (𝓡∂ 2).boundary M = ∅ := by
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary M) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  exact boundaryComponentCount_eq_zero_iff_of_finite M

end TauCeti.Surface

namespace Homeomorph

variable {M : Type u} {N : Type v} [TopologicalSpace M] [TopologicalSpace N]

private theorem isOrientable (e : M ≃ₜ N) (h : TauCeti.Surface.IsOrientable M) :
    TauCeti.Surface.IsOrientable N := by
  obtain ⟨atlas, hM, ho⟩ := (TauCeti.Surface.isOrientable_iff M).mp h
  let := atlas
  let := hM
  exact (TauCeti.Surface.isOrientable_iff N).mpr
    ⟨e.symm.pullbackChartedSpace, e.symm.pullback_isManifold (𝓡∂ 2) ∞,
      e.symm.pullback_orientable ho⟩

/-- Homeomorphisms preserve the existence of an orientable smooth half-plane atlas. -/
theorem isOrientable_iff (e : M ≃ₜ N) :
    TauCeti.Surface.IsOrientable M ↔ TauCeti.Surface.IsOrientable N :=
  ⟨e.isOrientable, e.symm.isOrientable⟩

/-- Homeomorphisms preserve the boundary count for independently chosen half-plane atlases. -/
theorem boundaryComponentCount_eq (e : M ≃ₜ N) [ChartedSpace (EuclideanHalfSpace 2) M]
    [ChartedSpace (EuclideanHalfSpace 2) N] :
    TauCeti.Surface.boundaryComponentCount M = TauCeti.Surface.boundaryComponentCount N := by
  simp only [TauCeti.Surface.boundaryComponentCount_def]
  exact Nat.card_congr (e.boundaryCongr (𝓡∂ 2) (𝓡∂ 2)).connectedComponentsCongr.toEquiv

end Homeomorph
