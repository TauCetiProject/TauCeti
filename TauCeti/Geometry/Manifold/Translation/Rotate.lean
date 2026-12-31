/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Isometry
public import TauCeti.Geometry.Manifold.Translation.Area
public import TauCeti.Geometry.Manifold.Translation.LinearChange
public import TauCeti.Geometry.Manifold.Translation.Surface
import TauCeti.Analysis.Complex.Circle.Basic

/-!
# Rotating a translation surface

Let `T` be a translation surface structure on `X` and `η` a unit complex number. Multiplying all
translation charts by `η` gives another translation surface structure `T.rotate η` on `X`, with the
same cone points and multiplicities: a cone chart `φ` of multiplicity `k` is replaced by `ζ * φ`,
where `ζ ^ k = η`.

The regular parts of `T` and `T.rotate η`, the complements of the cone points, are the same space
with two atlases. The results below compare them along the identity map
`TauCeti.TranslationSurface.complConePointsRotate`, so that the definition of `T.rotate η` need not
be unfolded elsewhere.

## Main definitions

* `TauCeti.TranslationSurface.rotate`: the translation surface with the charts multiplied by `η`.
* `TauCeti.TranslationSurface.complConePointsRotate`: the identity map between the regular parts.

## Main results

* `TauCeti.IsConeChart.transHomeomorph_rotation`: `ζ * φ` is a cone chart for the rotated atlas.
* `TauCeti.TranslationSurface.rotate_one`, `TauCeti.TranslationSurface.rotate_rotate`: rotations
  act on translation surfaces.
* `TauCeti.TranslationSurface.translationAtlas_rotate`: the translation atlas of the rotated
  surface.
* `TauCeti.TranslationSurface.chartAt_rotate`: the preferred charts of the rotated surface.
* `TauCeti.TranslationSurface.transHomeomorph_rotation_mem_maximalAtlas_rotate`: the charts of the
  maximal translation atlas of the rotated surface.
* `TauCeti.TranslationSurface.complConePointsRotate_flowOf_parallelVectorField`: the straight lines
  of velocity `η * w` of the rotated surface are the straight lines of velocity `w` of the surface.
* `TauCeti.TranslationSurface.area_rotate`: multiplying the charts by a unit complex number does not
  change the flat area.
-/

public section

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Manifold

namespace TauCeti

/-- If `φ` is a cone chart of multiplicity `k` and `ζ ^ k = η`, then `ζ * φ` is a cone chart of
multiplicity `k` for the translation atlas multiplied by `η`. -/
theorem IsConeChart.transHomeomorph_rotation {X : Type*} [TopologicalSpace X] {S : Set X}
    [ChartedSpace ℂ ↥Sᶜ] [HasGroupoid ↥Sᶜ (translationGroupoid ℂ)] {k : ℕ} {p : X}
    {φ : OpenPartialHomeomorph X ℂ} (hφ : IsConeChart S k p φ) {η ζ : Circle} (hζ : ζ ^ k = η) :
    letI := (rotation η).toContinuousLinearEquiv.toHomeomorph.chartedSpaceComp ↥Sᶜ
    IsConeChart S k p (φ.transHomeomorph (rotation ζ).toHomeomorph) := by
  -- What concerns the original atlas is extracted before the composed atlas becomes an instance,
  -- because afterwards instance resolution finds the composed atlas.
  obtain ⟨hsource, hcenter, ⟨r, hr, hball⟩, hS, hcharts⟩ := hφ
  have hatlas {e : OpenPartialHomeomorph ↥Sᶜ ℂ}
      (he : e ∈ (translationGroupoid ℂ).maximalAtlas ↥Sᶜ) :=
    (rotation η).toContinuousLinearEquiv.transHomeomorph_mem_maximalAtlas_translationGroupoid he
  let := (rotation η).toContinuousLinearEquiv.toHomeomorph.chartedSpaceComp ↥Sᶜ
  refine ⟨hsource, by simp [hcenter], ⟨r, hr, ?_⟩, hS, fun q hq ↦ ?_⟩
  · ext z
    simp [hball]
  · obtain ⟨e, he, hqe, hey⟩ := hcharts q hq
    refine ⟨_, hatlas he, hqe, fun y hy ↦ ⟨(hey y hy).1, ?_⟩⟩
    have hη : (η : ℂ) = ζ ^ k := by rw [← hζ, Circle.coe_pow]
    simp [(hey y hy).2, mul_pow, hη, mul_div_assoc]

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
  hasGroupoid :=
    (rotation η).toContinuousLinearEquiv.hasGroupoid_translationGroupoid_chartedSpaceComp
      ↥T.conePointsᶜ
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

/-- The translation atlas of the rotated surface consists of the charts of the surface followed by
the multiplication by `η`. The two sides are compared by `HEq` because they are atlases on the
complements of two sets whose equality is `conePoints_rotate`. -/
theorem translationAtlas_rotate : (T.rotate η).translationAtlas ≍
    (rotation η).toContinuousLinearEquiv.toHomeomorph.chartedSpaceComp ↥T.conePointsᶜ :=
  HEq.rfl

omit [CompactSpace X] [ConnectedSpace X] [T2Space X] in
/-- Following the charts of equal atlases on the complements of equal sets with the same
homeomorphism gives equal atlases. -/
private theorem chartedSpaceComp_heq {S S' : Set X} (hS : S = S') {a : ChartedSpace ℂ ↥Sᶜ}
    {a' : ChartedSpace ℂ ↥S'ᶜ} (ha : a ≍ a') (Φ : ℂ ≃ₜ ℂ) :
    Φ.chartedSpaceComp ↥Sᶜ ≍ Φ.chartedSpaceComp ↥S'ᶜ := by
  subst hS
  cases ha
  rfl

/-- Rotating a translation surface by `1` does not change it. -/
@[simp]
theorem rotate_one : T.rotate 1 = T := by
  have h : (rotation 1).toContinuousLinearEquiv.toHomeomorph = Homeomorph.refl ℂ :=
    Homeomorph.ext fun z ↦ (rotation_apply 1 z).trans (by simp)
  refine TranslationSurface.ext (T.conePoints_rotate 1) ?_ fun p hp _ ↦
    T.multiplicity_rotate 1 ⟨p, hp⟩
  refine (T.translationAtlas_rotate 1).trans (heq_of_eq ?_)
  rw [h, Homeomorph.chartedSpaceComp_refl]

/-- Rotating a translation surface by `η` and then by `ζ` is rotating it by `ζ * η`. -/
@[simp]
theorem rotate_rotate (ζ : Circle) : (T.rotate η).rotate ζ = T.rotate (ζ * η) := by
  have h : (rotation η).toContinuousLinearEquiv.toHomeomorph.trans
      (rotation ζ).toContinuousLinearEquiv.toHomeomorph =
        (rotation (ζ * η)).toContinuousLinearEquiv.toHomeomorph :=
    Homeomorph.ext fun z ↦ DFunLike.congr_fun (rotation_trans η ζ) z
  refine TranslationSurface.ext (by simp) ?_ fun _ _ _ ↦ by simp
  refine ((T.rotate η).translationAtlas_rotate ζ).trans
    ((chartedSpaceComp_heq (T.conePoints_rotate η) (T.translationAtlas_rotate η) _).trans ?_)
  refine HEq.trans (heq_of_eq ?_) (T.translationAtlas_rotate (ζ * η)).symm
  rw [Homeomorph.chartedSpaceComp_chartedSpaceComp, h]

/-! ### The translation charts of the rotated surface -/

/-- The identity map from the regular part of the rotated surface, the complement of its cone
points, to the regular part of the surface. The two sets are equal, but they carry different
translation atlases. -/
def complConePointsRotate : ↥(T.rotate η).conePointsᶜ ≃ₜ ↥T.conePointsᶜ :=
  .setCongr (congrArg compl (T.conePoints_rotate η))

/-- The map `complConePointsRotate` does not move points. -/
@[simp]
theorem complConePointsRotate_apply (x : ↥(T.rotate η).conePointsᶜ) :
    T.complConePointsRotate η x = ⟨x, T.conePoints_rotate η ▸ x.property⟩ := (rfl)

/-- The inverse of `complConePointsRotate` does not move points. -/
@[simp]
theorem complConePointsRotate_symm_apply (x : ↥T.conePointsᶜ) :
    (T.complConePointsRotate η).symm x = ⟨x, (T.conePoints_rotate η).symm ▸ x.property⟩ := (rfl)

/-- **The preferred translation charts of the rotated surface** are those of the surface followed by
the multiplication by `η`. -/
theorem chartAt_rotate (q : ↥(T.rotate η).conePointsᶜ) :
    chartAt ℂ q = (T.complConePointsRotate η).transOpenPartialHomeomorph
      ((chartAt ℂ (T.complConePointsRotate η q)).transHomeomorph (rotation η).toHomeomorph) := by
  rw [OpenPartialHomeomorph.transHomeomorph_eq_trans]
  -- By definition of `rotate`, the space `(T.rotate η).conePointsᶜ` is `T.conePointsᶜ`, with the
  -- atlas `chartedSpaceComp`, and `complConePointsRotate` is the identity.
  exact Homeomorph.chartAt_chartedSpaceComp (M := ↥T.conePointsᶜ) _ q

/-- The preferred translation charts of the rotated surface are those of the surface multiplied
by `η`. -/
@[simp]
theorem chartAt_rotate_apply (q y : ↥(T.rotate η).conePointsᶜ) :
    chartAt ℂ q y = η * chartAt ℂ (⟨q, T.conePoints_rotate η ▸ q.property⟩ : ↥T.conePointsᶜ)
      ⟨y, T.conePoints_rotate η ▸ y.property⟩ := by
  simp [chartAt_rotate]

/-- A chart of the maximal translation atlas of the surface, followed by the multiplication by `η`,
is a chart of the maximal translation atlas of the rotated surface. -/
theorem transHomeomorph_rotation_mem_maximalAtlas_rotate
    {e : OpenPartialHomeomorph ↥T.conePointsᶜ ℂ}
    (he : e ∈ (translationGroupoid ℂ).maximalAtlas ↥T.conePointsᶜ) :
    (T.complConePointsRotate η).transOpenPartialHomeomorph
        (e.transHomeomorph (rotation η).toHomeomorph) ∈
      (translationGroupoid ℂ).maximalAtlas ↥(T.rotate η).conePointsᶜ :=
  -- By definition of `rotate`, the space `(T.rotate η).conePointsᶜ` is `T.conePointsᶜ`, with the
  -- atlas `chartedSpaceComp`, and `complConePointsRotate` is the identity.
  (rotation η).toContinuousLinearEquiv.transHomeomorph_mem_maximalAtlas_translationGroupoid
    (M := ↥T.conePointsᶜ) he

/-! ### The straight lines of the rotated surface -/

variable {T η} {w : ℂ} {t : ℝ}

/-- The trajectory of a point of the rotated surface with the velocity `η * w` is defined at time
`t` if and only if its trajectory in the surface with the velocity `w` is. -/
theorem mem_flowDomain_parallelVectorField_rotate_iff {x : ↥(T.rotate η).conePointsᶜ} :
    (t, x) ∈ flowDomain (parallelVectorField (η * w) :
        (x : ↥(T.rotate η).conePointsᶜ) → TangentSpace 𝓘(ℝ, ℂ) x) ↔
      (t, T.complConePointsRotate η x) ∈ flowDomain (parallelVectorField w :
        (x : ↥T.conePointsᶜ) → TangentSpace 𝓘(ℝ, ℂ) x) :=
  -- By definition of `rotate`, the space `(T.rotate η).conePointsᶜ` is `T.conePointsᶜ`, with the
  -- atlas `chartedSpaceComp`, and `complConePointsRotate` is the identity.
  (rotation η).toContinuousLinearEquiv.mem_flowDomain_parallelVectorField_chartedSpaceComp_iff
    (M := ↥T.conePointsᶜ)

variable (T η w t) in
/-- The trajectories of the rotated surface with the velocity `η * w` are those of the surface with
the velocity `w`. -/
theorem complConePointsRotate_flowOf_parallelVectorField (x : ↥(T.rotate η).conePointsᶜ) :
    T.complConePointsRotate η (flowOf (parallelVectorField (η * w)) t x) =
      flowOf (parallelVectorField w) t (T.complConePointsRotate η x) :=
  -- By definition of `rotate`, the space `(T.rotate η).conePointsᶜ` is `T.conePointsᶜ`, with the
  -- atlas `chartedSpaceComp`, and `complConePointsRotate` is the identity.
  (rotation η).toContinuousLinearEquiv.flowOf_parallelVectorField_chartedSpaceComp
    (M := ↥T.conePointsᶜ) w t x

/-! ### The flat area of the rotated surface -/

/-- **Rotating a translation surface does not change the flat area.** -/
@[simp]
theorem area_rotate [MeasurableSpace X] [BorelSpace X] (T : TranslationSurface X) (η : Circle) :
    (T.rotate η).area = T.area := by
  refine (eq_area (by simp) fun q ↦ ?_).symm
  set χ := (chartAt ℂ (T.complConePointsRotate η q)).liftOpenEmbedding
    T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal with hχ
  set χ' := (chartAt ℂ q).liftOpenEmbedding
    (T.rotate η).isOpen_compl_conePoints.isOpenEmbedding_subtypeVal with hχ'
  -- The charts `χ'` of the rotated surface and `χ` of the surface have the same source, and there
  -- `χ'` is `χ` followed by the rotation.
  have hsource : χ'.source = χ.source := by
    ext x
    simp [hχ, hχ', chartAt_rotate]
  have htarget : χ'.target = (rotation η).symm ⁻¹' χ.target := by
    simp [hχ, hχ', chartAt_rotate]
  have heq : EqOn χ' (rotation η ∘ χ) χ'.source := by
    rintro _ ⟨y, -, rfl⟩
    have hy := (chartAt ℂ (T.complConePointsRotate η q)).liftOpenEmbedding_apply
      T.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal (x := T.complConePointsRotate η y)
    rw [complConePointsRotate_apply T η y] at hy
    rw [hχ', OpenPartialHomeomorph.liftOpenEmbedding_apply, chartAt_rotate_apply,
      Function.comp_apply, hχ, hy, rotation_apply, complConePointsRotate_apply]
  have hpre : rotation η ⁻¹' χ'.target = χ.target := by
    rw [htarget, ← preimage_comp]
    simp
  have hR := (rotation η).measurePreserving.restrict_preimage χ'.open_target.measurableSet
  rw [Measure.map_congr ((ae_restrict_mem χ'.open_source.measurableSet).mono fun _ hx ↦ heq hx),
    hsource, ← AEMeasurable.map_map_of_aemeasurable (rotation η).continuous.aemeasurable
      (χ.continuousOn.aemeasurable χ.open_source.measurableSet),
    T.map_restrict_area ((translationGroupoid ℂ).chart_mem_maximalAtlas _), ← hR.map_eq, hpre]

end TranslationSurface

end TauCeti
