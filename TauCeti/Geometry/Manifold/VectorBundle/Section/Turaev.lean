/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import TauCeti.Topology.VectorBundle.Section.Turaev
import TauCeti.Geometry.Manifold.CoordinateBall
import TauCeti.Geometry.Manifold.ModelTransport.Finrank

/-!
# Turaev's homology relation over a three-manifold

On a nonempty three-manifold without boundary there is an embedded three-ball, so nowhere
vanishing sections homotopic through sections without zeros are homologous in Turaev's sense
(`TauCeti.NonvanishingHomotopicOn.homologousOffBall_of_chartedSpace`). In particular the relation
is reflexive on the continuous nowhere vanishing sections
(`TauCeti.HomologousOffBall.refl_of_chartedSpace`).

Finitely many points of a Hausdorff three-manifold lie in disjoint embedded three-balls, so nowhere
vanishing sections homotopic through sections without zeros outside a finite set have the same class
(`TauCeti.VectorFieldClass.mk_eq_mk_of_finite_of_nonvanishingHomotopicOn_compl`).

## Main results

* `TauCeti.NonvanishingHomotopicOn.homologousOffBall_of_chartedSpace`: homotopic vector fields on a
  three-manifold are homologous.
* `TauCeti.VectorFieldClass.mk_eq_mk_of_finite_of_nonvanishingHomotopicOn_compl`: vector fields on
  a three-manifold which are homotopic outside a finite set have the same class.
-/

public section

open Bundle Function Metric Module Set Topology
open scoped Manifold

namespace TauCeti

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E' H) [I.Boundaryless] {X : Type*} [TopologicalSpace X]
  [ChartedSpace H X] {F : Type*} {E : X → Type*}
  [TopologicalSpace (TotalSpace F E)] [∀ x, AddCommMonoid (E x)] {V W : ∀ x, E x}

/-- The Euclidean space `ℝ³`. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

include I in
/-- On a nonempty three-manifold without boundary, sections homotopic through sections
without zeros are homologous. -/
theorem NonvanishingHomotopicOn.homologousOffBall_of_chartedSpace [Nonempty X]
    (hE' : finrank ℝ E' = 3) (h : NonvanishingHomotopicOn F univ V W) :
    HomologousOffBall F V W := by
  -- Chart `X` on `ℝ³`, and restrict a coordinate embedding `ℝ³ → X` to the closed unit ball.
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  let _ : ChartedSpace E' X := I.toHomeomorph.chartedSpaceComp X
  let _ : ChartedSpace ℝ³ X := .ofFinrankEq (𝕜 := ℝ) (E := E') X (by simp [hE'])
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
theorem HomologousOffBall.refl_of_chartedSpace [Nonempty X] (hE' : finrank ℝ E' = 3)
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0) :
    HomologousOffBall F V V :=
  (NonvanishingHomotopicOn.refl hV.continuousOn fun x _ ↦ hV₀ x).homologousOffBall_of_chartedSpace
    I hE'

include I in
/-- **Vector fields on a three-manifold which are homotopic outside a finite set have the same
class.** Here `X` is a normal Hausdorff three-manifold without boundary, for instance a compact
one, and the homotopy is through sections without zeros over the complement of the finite set. -/
theorem VectorFieldClass.mk_eq_mk_of_finite_of_nonvanishingHomotopicOn_compl [T2Space X]
    [NormalSpace X] (hE' : finrank ℝ E' = 3) {P : Set X} (hP : P.Finite)
    (hV : Continuous fun x ↦ (⟨x, V x⟩ : TotalSpace F E)) (hV₀ : ∀ x, V x ≠ 0)
    (hW : Continuous fun x ↦ (⟨x, W x⟩ : TotalSpace F E)) (hW₀ : ∀ x, W x ≠ 0)
    (h : NonvanishingHomotopicOn F Pᶜ V W) : mk hV hV₀ = mk hW hW₀ := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · obtain rfl : V = W := funext fun x ↦ isEmptyElim x
    rfl
  have : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  let _ : ChartedSpace E' X := I.toHomeomorph.chartedSpaceComp X
  let _ : ChartedSpace ℝ³ X := .ofFinrankEq (𝕜 := ℝ) (E := E') X (by simp [hE'])
  -- Disjoint balls about the points of `P` and about one more point, so that there is a ball.
  have hS : (insert x₀ P).Finite := hP.insert x₀
  have := hS.to_subtype
  obtain ⟨κ, hκ, hκ₀⟩ := hS.exists_isOpenEmbedding_prod_ball (E := ℝ³) two_pos
  have hsub : closedBall (0 : ℝ³) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  have hι (s : ↥(insert x₀ P)) : IsEmbedding fun v : closedBall (0 : ℝ³) 1 ↦
      (s, inclusion hsub v) := (isEmbedding_prodMkRight s).comp (.inclusion hsub)
  refine mk_eq_mk_of_nonvanishingHomotopicOn_compl_of_subset_iUnion_ball
    (φ := fun s v ↦ κ (s, inclusion hsub v)) (fun s ↦ hκ.isEmbedding.comp (hι s)) (fun s ↦ ?_)
    (fun s t hst ↦ ?_) hP.isClosed (fun x hx ↦ ?_) hV hV₀ hW hW₀ h
  · have himage : (fun v : closedBall (0 : ℝ³) 1 ↦ κ (s, inclusion hsub v)) ''
        {v | ‖(v : ℝ³)‖ < 1} = κ '' ({s} ×ˢ {v : ball (0 : ℝ³) 2 | ‖(v : ℝ³)‖ < 1}) := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact mem_image_of_mem κ ⟨rfl, hv⟩
      · rintro ⟨⟨_, v⟩, ⟨rfl, hv⟩, rfl⟩
        exact ⟨⟨v, mem_closedBall_zero_iff.2 (le_of_lt hv)⟩, hv, rfl⟩
    rw [himage]
    exact hκ.isOpenMap _ ((isOpen_discrete _).prod
      (isOpen_lt continuous_subtypeVal.norm continuous_const))
  · refine disjoint_left.2 ?_
    rintro _ ⟨v, rfl⟩ ⟨w, hw⟩
    exact hst (congrArg Prod.fst (hκ.injective hw)).symm
  · exact mem_iUnion.2 ⟨⟨x, mem_insert_of_mem x₀ hx⟩, ⟨0, by simp⟩, by simp, hκ₀ _⟩

end TauCeti
