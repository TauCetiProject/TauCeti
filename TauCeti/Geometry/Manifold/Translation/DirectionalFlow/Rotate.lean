/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Isometry
public import TauCeti.Geometry.Manifold.Translation.DirectionalFlow.Basic
public import TauCeti.Geometry.Manifold.Translation.LinearChange
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# Rotating a translation surface

Let `T` be a translation surface structure on `X` and `η` a unit complex number. Multiplying all
translation charts by `η` gives another translation surface structure `T.rotate η` on `X`, with the
same cone points and multiplicities: a cone chart `φ` of multiplicity `k` is replaced by `ζ * φ`,
where `ζ ^ k = η`. The straight lines of direction `θ` of `T` are the straight lines of direction
`η * θ` of `T.rotate η`, so rotating the surface reduces statements about its directional flows to
the flow in one fixed direction.

## Main definitions

* `TauCeti.TranslationSurface.rotate`: the translation surface with the charts multiplied by `η`.

## Main results

* `TauCeti.TranslationSurface.singularLeaves_rotate`,
  `TauCeti.TranslationSurface.directionalFlow_rotate`: the singular leaves and the directional flow
  of direction `η * θ` of the rotated surface are those of direction `θ` of the surface.

## References

* J. Chaika, G. Forni, *Weakly mixing polygonal billiards*, Section 1 (the directional flows of a
  translation surface).
-/

public section

noncomputable section

open Set Filter Topology
open scoped Manifold

namespace TauCeti

/-- If `φ` is a cone chart of multiplicity `k` and `ζ ^ k = η`, then `ζ * φ` is a cone chart of
multiplicity `k` for the translation atlas multiplied by `η`. -/
theorem IsConeChart.transHomeomorph_rotation {X : Type*} [TopologicalSpace X] {S : Set X}
    [ChartedSpace ℂ ↥Sᶜ] [HasGroupoid ↥Sᶜ (translationGroupoid ℂ)] {k : ℕ} {p : X}
    {φ : OpenPartialHomeomorph X ℂ} (hφ : IsConeChart S k p φ) {η ζ : Circle} (hζ : ζ ^ k = η) :
    letI := chartedSpaceTransHomeomorph ↥Sᶜ (rotation η).toContinuousLinearEquiv.toHomeomorph
    IsConeChart S k p (φ.transHomeomorph (rotation ζ).toHomeomorph) := by
  have hcharts (q : ↥Sᶜ) (hq : ↑q ∈ φ.source) :
      letI := chartedSpaceTransHomeomorph ↥Sᶜ (rotation η).toContinuousLinearEquiv.toHomeomorph
      ∃ e ∈ (translationGroupoid ℂ).maximalAtlas ↥Sᶜ, q ∈ e.source ∧
        ∀ y ∈ e.source, ↑y ∈ φ.source ∧ e y = (ζ * φ y) ^ k / k := by
    obtain ⟨e, he, hqe, hey⟩ := hφ.exists_mem_maximalAtlas q hq
    refine ⟨_, transHomeomorph_mem_maximalAtlas_translationGroupoid
      (rotation η).toContinuousLinearEquiv he, hqe, fun y hy ↦ ⟨(hey y hy).1, ?_⟩⟩
    have hη : (η : ℂ) = ζ ^ k := by rw [← hζ, Circle.coe_pow]
    simp [(hey y hy).2, mul_pow, hη, mul_div_assoc]
  have hcenter := hφ.map_center
  obtain ⟨r, hr, hball⟩ := hφ.exists_target_eq_ball
  have hsource := hφ.mem_source
  have hS := hφ.eq_center_of_mem
  refine @IsConeChart.mk X _ S (_) k p _ hsource ?_ ⟨r, hr, ?_⟩ hS fun q hq ↦ ?_
  · simp [hcenter]
  · ext z
    simp [hball]
  · simpa using hcharts q hq

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [ConnectedSpace X] [T2Space X]

namespace TranslationSurface

variable (T : TranslationSurface X) (η : Circle)

/-- The translation surface obtained from `T` by multiplying all translation charts by the unit
complex number `η`. The cone points and their multiplicities do not change. -/
def rotate : TranslationSurface X where
  conePoints := T.conePoints
  finite_conePoints := T.finite_conePoints
  translationAtlas := chartedSpaceTransHomeomorph ↥T.conePointsᶜ
    (rotation η).toContinuousLinearEquiv.toHomeomorph
  hasGroupoid := hasGroupoid_translationGroupoid_transHomeomorph ↥T.conePointsᶜ
    (rotation η).toContinuousLinearEquiv
  multiplicity := T.multiplicity
  multiplicity_pos := T.multiplicity_pos
  exists_isConeChart p := by
    obtain ⟨φ, hφ⟩ := T.exists_isConeChart p
    obtain ⟨ζ, hζ⟩ := Circle.exists_pow_nat_eq η (T.multiplicity_pos p).ne'
    exact ⟨_, hφ.transHomeomorph_rotation hζ⟩

/-- Rotating a translation surface does not change the cone points. -/
@[simp]
theorem conePoints_rotate : (T.rotate η).conePoints = T.conePoints := (rfl)

/-- Rotating a translation surface does not change the multiplicities of the cone points. -/
@[simp]
theorem multiplicity_rotate (p : (T.rotate η).conePoints) :
    (T.rotate η).multiplicity p = T.multiplicity ⟨p, T.conePoints_rotate η ▸ p.property⟩ := (rfl)

/-- The preferred translation charts of the rotated surface are those of the surface multiplied
by `η`. -/
@[simp]
theorem chartAt_rotate_apply (q y : ↥(T.rotate η).conePointsᶜ) :
    chartAt ℂ q y = η * chartAt ℂ (⟨q, T.conePoints_rotate η ▸ q.property⟩ : ↥T.conePointsᶜ)
      ⟨y, T.conePoints_rotate η ▸ y.property⟩ :=
  (congrArg (fun e : OpenPartialHomeomorph ↥T.conePointsᶜ ℂ ↦ e y)
    (chartAt_chartedSpaceTransHomeomorph (H := ℂ) ↥T.conePointsᶜ
      (rotation η).toContinuousLinearEquiv.toHomeomorph q)).trans (rotation_apply η _)

variable (θ : Circle)

/-- The rotated surface has the same trajectories, with the direction multiplied by `η`: the
domain. -/
private theorem mem_flowDomain_rotate_iff {t : ℝ} {x : X} (hx : x ∈ T.conePointsᶜ) :
    (t, (⟨x, hx⟩ : ↥(T.rotate η).conePointsᶜ)) ∈ flowDomain ((T.rotate η).directionField (η * θ)) ↔
      (t, (⟨x, hx⟩ : ↥T.conePointsᶜ)) ∈ flowDomain (T.directionField θ) := by
  have h := mem_flowDomain_parallelVectorField_transHomeomorph_iff (M := ↥T.conePointsᶜ)
    (rotation η).toContinuousLinearEquiv (w := (θ : ℂ)) (t := t) (x := ⟨x, hx⟩)
  exact h

/-- **The singular leaves of the rotated surface** in the direction `η * θ` are those of the surface
in the direction `θ`. -/
@[simp]
theorem singularLeaves_rotate :
    (T.rotate η).singularLeaves (η * θ) = T.singularLeaves θ := by
  ext x
  by_cases hx : x ∈ T.conePoints
  · exact iff_of_true ((T.rotate η).conePoints_subset_singularLeaves _ hx)
      (T.conePoints_subset_singularLeaves _ hx)
  · exact (coe_mem_singularLeaves_iff (T := T.rotate η) (x := ⟨x, hx⟩)).trans <|
      (exists_congr fun t ↦ not_congr (T.mem_flowDomain_rotate_iff η θ hx)).trans
        (coe_mem_singularLeaves_iff (T := T) (x := ⟨x, hx⟩)).symm

/-- **The directional flow of the rotated surface** in the direction `η * θ` is the directional flow
of the surface in the direction `θ`. -/
@[simp]
theorem directionalFlow_rotate (t : ℝ) :
    (T.rotate η).directionalFlow (η * θ) t = T.directionalFlow θ t := by
  ext x
  by_cases hx : x ∈ T.singularLeaves θ
  · rw [directionalFlow_of_mem_singularLeaves hx,
      directionalFlow_of_mem_singularLeaves (by rwa [singularLeaves_rotate])]
  · have hx' := mem_compl_conePoints_of_notMem_singularLeaves hx
    have h := flowOf_parallelVectorField_transHomeomorph (M := ↥T.conePointsᶜ)
      (rotation η).toContinuousLinearEquiv (θ : ℂ) t ⟨x, hx'⟩
    exact (directionalFlow_coe (T := T.rotate η) (x := ⟨x, hx'⟩)
      (by rwa [singularLeaves_rotate]) t).trans <| (congrArg Subtype.val h).trans
        (directionalFlow_coe (T := T) (x := ⟨x, hx'⟩) hx t).symm

end TranslationSurface

end TauCeti
