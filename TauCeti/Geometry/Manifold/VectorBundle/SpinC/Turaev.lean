/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Topology.VectorBundle.SpinStructure.PlaneField.Turaev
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
  -- Chart `X` on `ℝ³`, and restrict a coordinate embedding `ℝ³ → X` to the closed unit ball.
  let e : H ≃ₜ EuclideanSpace ℝ (Fin 3) := I.toHomeomorph.trans
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp [hE'])).toHomeomorph
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) H :=
    e.toOpenPartialHomeomorph.singletonChartedSpace rfl
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X := ChartedSpace.comp _ H X
  obtain ⟨κ, hκ, -⟩ := isOpen_univ.exists_isOpenEmbedding_apply_zero_eq
    (E := EuclideanSpace ℝ (Fin 3)) (mem_univ (Classical.arbitrary X))
  have hκ' := isOpen_univ.isOpenEmbedding_subtypeVal.comp hκ
  refine h.homologousOffBall (hκ'.isEmbedding.comp .subtypeVal) ?_
  have hball : {x : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
      ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1} =
        (↑) ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    ext; simp
  rw [image_comp, hball, Subtype.image_preimage_coe,
    inter_eq_right.2 Metric.ball_subset_closedBall]
  exact hκ'.isOpenMap _ Metric.isOpen_ball

include I in
/-- On a nonempty three-manifold without boundary, a continuous nowhere vanishing section
is homologous to itself. -/
theorem HomologousOffBall.refl_of_chartedSpace (hE' : finrank ℝ E' = 3)
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0) :
    HomologousOffBall F V V :=
  (NonvanishingHomotopicOn.refl hV.continuousOn fun x _ ↦ hV₀ x).homologousOffBall_of_chartedSpace
    I hE'

end TauCeti
