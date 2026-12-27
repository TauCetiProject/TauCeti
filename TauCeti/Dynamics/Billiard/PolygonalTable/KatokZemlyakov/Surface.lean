/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.InteriorAngle
public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.Translation
public import TauCeti.Geometry.Manifold.Translation.Surface
import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.ConeChart
import TauCeti.Dynamics.Billiard.PolygonalTable.ReflectionGroup.InteriorAngle

/-!
# The Katok–Zemlyakov surface of a rational table is a translation surface

Let `P` be a polygonal table whose reflection group `G` is finite. Its Katok–Zemlyakov surface `S_P`
is compact, connected and Hausdorff. This file makes it a translation surface
(`TauCeti.PolygonalTable.translationSurface`): on the copy `g` of the table the charts are
`x ↦ g x` up to a constant, and the cone points are the points over the vertices of `P`. If the
interior angle at a vertex is `π m / n` in lowest terms, the cone points over this vertex have
multiplicity `m` (`TauCeti.PolygonalTable.vertexMultiplicity`), that is, cone angle `2π m`, and
there are `|G| / (2n)` of them (`TauCeti.PolygonalTable.ncard_setOf_proj_eq_mul`).

A vertex with angle `π / n` gives regular points of the flat structure. They have multiplicity `1`
and belong to the cone points as marked points.

## Main definitions

* `TauCeti.PolygonalTable.translationSurface`: the translation surface `S_P`.

## Main results

* `TauCeti.PolygonalTable.coneAngle_translationSurface_of_interiorAngle_eq`: the cone angle over a
  vertex with interior angle `π m / n` is `2π m`.
* `TauCeti.PolygonalTable.exists_mem_maximalAtlas_translationSurface`: the charts on the copies of
  the interior and at the sides are translation charts.

## References

* H. Masur, S. Tabachnikov, *Rational billiards and flat structures*, Handbook of Dynamical
  Systems 1A (2002), Section 1.
* A. N. Zemlyakov, A. B. Katok, *Topological transitivity of billiards in polygons*, Mat. Zametki
  18 (1975), 291–300.
-/

public section

open Set Topology Filter
open scoped Real

namespace TauCeti.PolygonalTable

variable (T : PolygonalTable)

/-! ### The translation surface -/

variable [Finite T.reflectionGroup]

/-- **The Katok–Zemlyakov surface of a rational polygonal table, as a translation surface.** Its
translation charts are the charts on the copies of the interior and at the sides, its cone points
are the points over the vertices, and the multiplicity of a cone point over the vertex `v` is the
multiplicity of `v`. -/
noncomputable def translationSurface : TranslationSurface T.KatokZemlyakovSurface where
  conePoints := T.vertexPoints
  finite_conePoints := T.finite_vertexPoints
  translationAtlas := T.chartedSpaceComplVertexPoints
  hasGroupoid := hasGroupoid_compl_vertexPoints
  multiplicity p := T.vertexMultiplicity (T.mirrorStructure.proj p)
  multiplicity_pos := by
    rintro ⟨p, hp⟩
    induction p using MirrorStructure.Unfolding.induction_on with
    | point g x =>
      rw [MirrorStructure.proj_point]
      exact (exists_interiorAngle_eq_vertexMultiplicity
        (T.vertexSet_subset_frontier (point_mem_vertexPoints.1 hp))
        (T.exists_interiorAngle_eq_of_finite_reflectionGroup _)).1
  exists_isConeChart := by
    rintro ⟨p, hp⟩
    induction p using MirrorStructure.Unfolding.induction_on with
    | point g x =>
      have hx := T.vertexSet_subset_frontier (point_mem_vertexPoints.1 hp)
      obtain ⟨-, n, -, hmn, hα⟩ := exists_interiorAngle_eq_vertexMultiplicity hx
        (T.exists_interiorAngle_eq_of_finite_reflectionGroup _)
      rw [MirrorStructure.proj_point]
      exact exists_isConeChart g hx hmn hα

/-- The cone points of the Katok–Zemlyakov surface are the vertex points. -/
@[simp]
theorem conePoints_translationSurface : T.translationSurface.conePoints = T.vertexPoints :=
  (rfl)

/-- The multiplicity of a cone point is the multiplicity of the vertex below it. -/
@[simp]
theorem multiplicity_translationSurface (p : T.translationSurface.conePoints) :
    T.translationSurface.multiplicity p =
      T.vertexMultiplicity (T.mirrorStructure.proj (p : T.KatokZemlyakovSurface)) :=
  (rfl)

variable {T}

/-- **The multiplicity of a cone point over a vertex with interior angle `π m / n`**, in lowest
terms, is `m`. -/
theorem multiplicity_translationSurface_of_interiorAngle_eq {p : T.translationSurface.conePoints}
    {m n : ℕ} (hmn : m.Coprime n)
    (hα : T.interiorAngle (T.mirrorStructure.proj (p : T.KatokZemlyakovSurface)) = π * m / n) :
    T.translationSurface.multiplicity p = m := by
  have hn : n ≠ 0 := by
    rintro rfl
    have hp : (p : T.KatokZemlyakovSurface) ∈ T.vertexPoints := by
      rw [← conePoints_translationSurface]
      exact p.property
    simpa [hα] using (interiorAngle_mem_Ioo
      (T.vertexSet_subset_frontier (mem_vertexPoints_iff.1 hp))).1
  rw [multiplicity_translationSurface, vertexMultiplicity_eq hn hmn hα]

/-- **The cone angle over a vertex with interior angle `π m / n`**, in lowest terms, is `2π m`. -/
theorem coneAngle_translationSurface_of_interiorAngle_eq {p : T.translationSurface.conePoints}
    {m n : ℕ} (hmn : m.Coprime n)
    (hα : T.interiorAngle (T.mirrorStructure.proj (p : T.KatokZemlyakovSurface)) = π * m / n) :
    T.translationSurface.coneAngle p = 2 * π * m := by
  rw [TranslationSurface.coneAngle_def,
    multiplicity_translationSurface_of_interiorAngle_eq hmn hα]

/-- A developing function differs from the translation charts of the surface locally by a
constant. -/
theorem IsDevelopingOn.exists_eventuallyEq_chartAt_translationSurface
    {f : T.KatokZemlyakovSurface → ℂ} {V : Set T.KatokZemlyakovSurface} (hf : IsDevelopingOn f V)
    {q : ↥T.translationSurface.conePointsᶜ} (hq : ↑q ∈ V) :
    ∃ c : ℂ, (fun y : ↥T.translationSurface.conePointsᶜ => f y) =ᶠ[𝓝 q]
      fun y => c + chartAt ℂ q y :=
  -- By definition, `conePoints` and `translationAtlas` of `translationSurface` are `vertexPoints`
  -- and `chartedSpaceComplVertexPoints`, so this is the statement for the complement
  -- of the vertex points. The equality `conePoints_translationSurface` cannot be used to rewrite,
  -- since the type `↥conePointsᶜ` and its charted space structure depend on `conePoints`.
  hf.exists_eventuallyEq_chartAt hq

/-- **The charts on the copies of the interior of the table and at its sides are translation charts
of the surface.** -/
theorem exists_mem_maximalAtlas_translationSurface
    {e : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ} (he : e ∈ T.regularCharts) :
    ∃ e' ∈ (translationGroupoid ℂ).maximalAtlas ↥T.translationSurface.conePointsᶜ,
      (e'.liftOpenEmbedding
          T.translationSurface.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal).source =
        e.source ∧
      EqOn (e'.liftOpenEmbedding
          T.translationSurface.isOpen_compl_conePoints.isOpenEmbedding_subtypeVal) e e.source := by
  -- By definition, `conePoints` and `translationAtlas` of `translationSurface` are `vertexPoints`
  -- and `chartedSpaceComplVertexPoints`, so the goal is the statement for the complement
  -- of the vertex points. The equality `conePoints_translationSurface` cannot be used to rewrite,
  -- since the type `↥conePointsᶜ` and its charted space structure depend on `conePoints`.
  refine ⟨T.restrictChart e, mem_maximalAtlas_of_mem_regularCharts he, ?_, fun p hp => ?_⟩
  · refine ((T.restrictChart e).liftOpenEmbedding_source
      T.isOpen_compl_vertexPoints.isOpenEmbedding_subtypeVal).trans ?_
    have hs : (T.restrictChart e).source = {y : ↥T.vertexPointsᶜ | ↑y ∈ e.source} :=
      Set.ext fun _ => mem_source_restrictChart
    rw [hs]
    exact Subtype.coe_image_of_subset fun _ hp => notMem_vertexPoints_of_mem_source he hp
  · exact ((T.restrictChart e).liftOpenEmbedding_apply
      T.isOpen_compl_vertexPoints.isOpenEmbedding_subtypeVal
      (x := ⟨p, notMem_vertexPoints_of_mem_source he hp⟩)).trans (restrictChart_apply e _)

end TauCeti.PolygonalTable
