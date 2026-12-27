/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Isometry
public import TauCeti.Geometry.Manifold.Translation.LinearChange
public import TauCeti.Geometry.Manifold.Translation.Surface
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# Rotating a translation surface

Let `T` be a translation surface structure on `X` and `η` a unit complex number. Multiplying all
translation charts by `η` gives another translation surface structure `T.rotate η` on `X`, with the
same cone points and multiplicities: a cone chart `φ` of multiplicity `k` is replaced by `ζ * φ`,
where `ζ ^ k = η`.

## Main definitions

* `TauCeti.TranslationSurface.rotate`: the translation surface with the charts multiplied by `η`.

## Main results

* `TauCeti.IsConeChart.transHomeomorph_rotation`: `ζ * φ` is a cone chart for the rotated atlas.
* `TauCeti.TranslationSurface.chartAt_rotate_apply`: the preferred charts of the rotated surface.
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
    letI := (rotation η).toContinuousLinearEquiv.toHomeomorph.chartedSpaceComp ↥Sᶜ
    IsConeChart S k p (φ.transHomeomorph (rotation ζ).toHomeomorph) := by
  have hcharts (q : ↥Sᶜ) (hq : ↑q ∈ φ.source) :
      letI := (rotation η).toContinuousLinearEquiv.toHomeomorph.chartedSpaceComp ↥Sᶜ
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
  translationAtlas :=
    (rotation η).toContinuousLinearEquiv.toHomeomorph.chartedSpaceComp ↥T.conePointsᶜ
  hasGroupoid := hasGroupoid_translationGroupoid_chartedSpaceComp ↥T.conePointsᶜ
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
    ((rotation η).toContinuousLinearEquiv.toHomeomorph.chartAt_chartedSpaceComp
      (M := ↥T.conePointsᶜ) q)).trans (rotation_apply η _)

end TranslationSurface

end TauCeti
