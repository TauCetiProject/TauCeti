/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Topology.VectorBundle.Section.Turaev
import TauCeti.Geometry.Manifold.CoordinateBall

/-!
# Turaev's homology relation over a three-manifold

On a nonempty three-manifold without boundary there is an embedded three-ball, so nowhere
vanishing sections homotopic through sections without zeros are homologous in Turaev's sense
(`TauCeti.NonvanishingHomotopicOn.homologousOffBall_of_chartedSpace`). In particular the relation
is reflexive on the continuous nowhere vanishing sections
(`TauCeti.HomologousOffBall.refl_of_chartedSpace`).

## Main results

* `TauCeti.NonvanishingHomotopicOn.homologousOffBall_of_chartedSpace`: homotopic vector fields on a
  three-manifold are homologous.
-/

public section

open Bundle Module Set
open scoped Manifold

namespace TauCeti

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E' H) [I.Boundaryless] {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [Nonempty X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] {V W : ∀ x, E x}

include I in
/-- On a nonempty three-manifold without boundary, sections homotopic through sections
without zeros are homologous. -/
theorem NonvanishingHomotopicOn.homologousOffBall_of_chartedSpace (hE' : finrank ℝ E' = 3)
    (h : NonvanishingHomotopicOn F univ V W) : HomologousOffBall F V W := by
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  let _ : ChartedSpace E' H := I.toHomeomorph.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ : ChartedSpace E' X := ChartedSpace.comp _ H X
  obtain ⟨φ, hφ, hU, -⟩ := isOpen_univ.exists_isEmbedding_closedBall
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (F := E')
      (by simp [hE'])) (mem_univ (Classical.arbitrary X))
  exact h.homologousOffBall hφ hU

include I in
/-- On a nonempty three-manifold without boundary, a continuous nowhere vanishing section
is homologous to itself. -/
theorem HomologousOffBall.refl_of_chartedSpace (hE' : finrank ℝ E' = 3)
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0) :
    HomologousOffBall F V V :=
  (NonvanishingHomotopicOn.refl hV.continuousOn fun x _ ↦ hV₀ x).homologousOffBall_of_chartedSpace
    I hE'

end TauCeti
