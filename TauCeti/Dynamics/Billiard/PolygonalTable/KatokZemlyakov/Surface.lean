/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.Translation
public import TauCeti.Dynamics.Billiard.PolygonalTable.KatokZemlyakov.Vertex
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
multiplicity `m`, that is, cone angle `2π m`, and there are `|G| / (2n)` of them.

A vertex with angle `π / n` gives regular points of the flat structure. They have multiplicity `1`
and belong to the cone points as marked points.

## Main definitions

* `TauCeti.PolygonalTable.vertexMultiplicity`: the numerator `m` of the interior angle `π m / n`.
* `TauCeti.PolygonalTable.translationSurface`: the translation surface `S_P`.

## Main results

* `TauCeti.PolygonalTable.coneAngle_translationSurface_of_interiorAngle_eq`: the cone angle over a
  vertex with interior angle `π m / n` is `2π m`.
* `TauCeti.PolygonalTable.ncard_setOf_proj_eq_mul`: the number of cone points over such a vertex,
  times `2n`, is `|G|`.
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

/-! ### The multiplicity of a vertex -/

open Classical in
/-- The **multiplicity** of a point `v` of the frontier of a table: the numerator `m` of its
interior angle `π m / n`, in lowest terms. It is `0` if the angle is not a rational multiple of `π`.
-/
noncomputable def vertexMultiplicity (v : ℂ) : ℕ :=
  if h : ∃ q : ℚ, T.interiorAngle v = q * π then h.choose.num.natAbs else 0

variable {T}

/-- If the interior angle is `π m / n` in lowest terms, the multiplicity is `m`. -/
theorem vertexMultiplicity_eq {v : ℂ} {m n : ℕ} (hn : n ≠ 0) (hmn : m.Coprime n)
    (hα : T.interiorAngle v = π * m / n) : T.vertexMultiplicity v = m := by
  have h : ∃ q : ℚ, T.interiorAngle v = q * π := ⟨m / n, by rw [hα]; push_cast; ring⟩
  have hq : h.choose = (m : ℚ) / n := by
    have h₁ := h.choose_spec.symm.trans hα
    rw [mul_div_assoc, mul_comm, mul_right_inj' Real.pi_ne_zero] at h₁
    exact Rat.cast_injective (α := ℝ) (by push_cast; exact h₁)
  rw [vertexMultiplicity, dite_eq_left h, hq]
  have := Rat.num_div_eq_of_coprime (a := m) (b := n) (by lia) (by simpa using hmn)
  rw [Int.cast_natCast, Int.cast_natCast] at this
  rw [this, Int.natAbs_natCast]

/-- The interior angle at a vertex, or another point of the frontier, of a rational table is
`π m / n` in lowest terms, where `m > 0` is the multiplicity of the point. -/
theorem exists_interiorAngle_eq_vertexMultiplicity [Finite T.reflectionGroup] {v : ℂ}
    (hv : v ∈ frontier T.carrier) : 0 < T.vertexMultiplicity v ∧ ∃ n : ℕ, n ≠ 0 ∧
      (T.vertexMultiplicity v).Coprime n ∧ T.interiorAngle v = π * T.vertexMultiplicity v / n := by
  obtain ⟨q, hq⟩ := T.exists_interiorAngle_eq_of_finite_reflectionGroup v
  have hpos := (interiorAngle_mem_Ioo hv).1
  have hq0 : 0 < q := by
    rw [hq] at hpos
    exact_mod_cast pos_of_mul_pos_left hpos Real.pi_pos.le
  have hnum : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg (Rat.num_nonneg.2 hq0.le)
  have hα : T.interiorAngle v = π * q.num.natAbs / q.den := by
    have h₁ : (q : ℝ) = (q.num.natAbs : ℝ) / q.den := by
      have h₂ : ((q.num.natAbs : ℤ) : ℝ) = q.num := by rw [hnum]
      rw [Int.cast_natCast] at h₂
      rw [h₂]
      exact Rat.cast_def q
    rw [hq, h₁]
    ring
  have hm := vertexMultiplicity_eq q.den_nz q.reduced hα
  rw [hm]
  exact ⟨Int.natAbs_pos.2 (Rat.num_pos.2 hq0).ne', q.den, q.den_nz, q.reduced, hα⟩

/-! ### The translation surface -/

variable (T) [Finite T.reflectionGroup]

/-- **The Katok–Zemlyakov surface of a rational polygonal table, as a translation surface.** Its
translation charts are the charts on the copies of the interior and at the sides, its cone points
are the points over the vertices, and the multiplicity of a cone point over the vertex `v` is the
multiplicity of `v`. -/
noncomputable def translationSurface : TranslationSurface T.KatokZemlyakovSurface where
  conePoints := T.vertexPoints
  finite_conePoints := T.finite_vertexPoints
  translationAtlas := T.chartedSpaceComplVertexPoints
  hasGroupoid := hasGroupoid_complVertexPoints
  multiplicity p := T.vertexMultiplicity (T.mirrorStructure.proj p)
  multiplicity_pos := by
    rintro ⟨p, hp⟩
    induction p using MirrorStructure.Unfolding.induction_on with
    | point g x =>
      rw [MirrorStructure.proj_point]
      exact (exists_interiorAngle_eq_vertexMultiplicity
        (T.vertexSet_subset_frontier (point_mem_vertexPoints.1 hp))).1
  exists_isConeChart := by
    rintro ⟨p, hp⟩
    induction p using MirrorStructure.Unfolding.induction_on with
    | point g x =>
      have hx := T.vertexSet_subset_frontier (point_mem_vertexPoints.1 hp)
      obtain ⟨-, n, hn, hmn, hα⟩ := exists_interiorAngle_eq_vertexMultiplicity hx
      rw [MirrorStructure.proj_point]
      exact exists_isConeChart g hx hn hmn hα

/-- The cone points of the Katok–Zemlyakov surface are the vertex points. -/
@[simp]
theorem conePoints_translationSurface : T.translationSurface.conePoints = T.vertexPoints :=
  (rfl)

/-- The multiplicity of a cone point is the multiplicity of the vertex below it. -/
theorem multiplicity_translationSurface (p : T.translationSurface.conePoints) :
    T.translationSurface.multiplicity p =
      T.vertexMultiplicity (T.mirrorStructure.proj (p : T.KatokZemlyakovSurface)) :=
  (rfl)

variable {T}

/-- **The multiplicity of a cone point over a vertex with interior angle `π m / n`**, in lowest
terms, is `m`. -/
theorem multiplicity_translationSurface_of_interiorAngle_eq {p : T.translationSurface.conePoints}
    {m n : ℕ} (hn : n ≠ 0) (hmn : m.Coprime n)
    (hα : T.interiorAngle (T.mirrorStructure.proj (p : T.KatokZemlyakovSurface)) = π * m / n) :
    T.translationSurface.multiplicity p = m := by
  rw [multiplicity_translationSurface, vertexMultiplicity_eq hn hmn hα]

/-- **The cone angle over a vertex with interior angle `π m / n`**, in lowest terms, is `2π m`. -/
theorem coneAngle_translationSurface_of_interiorAngle_eq {p : T.translationSurface.conePoints}
    {m n : ℕ} (hn : n ≠ 0) (hmn : m.Coprime n)
    (hα : T.interiorAngle (T.mirrorStructure.proj (p : T.KatokZemlyakovSurface)) = π * m / n) :
    T.translationSurface.coneAngle p = 2 * π * m := by
  rw [TranslationSurface.coneAngle_def,
    multiplicity_translationSurface_of_interiorAngle_eq hn hmn hα]

omit [Finite T.reflectionGroup] in
/-- **The number of cone points over a vertex.** Over a vertex, or another point of the frontier,
with interior angle `π m / n` in lowest terms, there are `|G| / (2n)` points of the surface. -/
theorem ncard_setOf_proj_eq_mul {x : T.carrier} (hx : (x : ℂ) ∈ frontier T.carrier) {m n : ℕ}
    (hn : n ≠ 0) (hmn : m.Coprime n) (hα : T.interiorAngle x = π * m / n) :
    {p : T.KatokZemlyakovSurface | T.mirrorStructure.proj p = x}.ncard * (2 * n) =
      Nat.card T.reflectionGroup := by
  obtain ⟨u, ρ, h⟩ := exists_isVertexNhd hx
  rw [← h.natCard_isotropy hn hmn hα, ← T.mirrorStructure.card_fiber_mul_card_isotropy x,
    ← Nat.card_coe_set_eq]
  rfl

/-- A developing function differs from the translation charts of the surface locally by a
constant. -/
theorem IsDevelopingOn.exists_eventuallyEq_chartAt_translationSurface
    {f : T.KatokZemlyakovSurface → ℂ} {V : Set T.KatokZemlyakovSurface} (hf : IsDevelopingOn f V)
    {q : ↥T.translationSurface.conePointsᶜ} (hq : ↑q ∈ V) :
    ∃ c : ℂ, (fun y : ↥T.translationSurface.conePointsᶜ => f y) =ᶠ[𝓝 q]
      fun y => c + chartAt ℂ q y :=
  hf.exists_eventuallyEq_chartAt hq

omit [Finite T.reflectionGroup] in
/-- The domain of a regular chart contains no vertex point. -/
theorem notMem_vertexPoints_of_mem_source {e : OpenPartialHomeomorph T.KatokZemlyakovSurface ℂ}
    (he : e ∈ T.regularCharts) {p : T.KatokZemlyakovSurface} (hp : p ∈ e.source) :
    p ∉ T.vertexPoints := by
  induction p using MirrorStructure.Unfolding.induction_on with
  | point k x =>
    rw [point_mem_vertexPoints]
    intro hx
    have hi : (x : ℂ) ∉ interior T.carrier := fun hi =>
      Set.disjoint_left.1 disjoint_interior_frontier hi (T.vertexSet_subset_frontier hx)
    have hs (s : T.Side) : (x : ℂ) ∉ T.sideInterior s := fun hs =>
      Set.disjoint_left.1 (T.disjoint_sideInterior_vertexSet s) hs hx
    obtain ⟨g, rfl⟩ | ⟨g, s, W, hW, rfl⟩ := mem_regularCharts_iff.1 he
    · exact hi (point_mem_source_interiorChart.1 hp).2
    · obtain ⟨-, h⟩ | ⟨-, h⟩ := (point_mem_source_sideChart hW).1 hp
      · exact (hW.mem_interior_or_mem_sideInterior h x.property).elim hi (hs s)
      · exact (hW.mem_interior_or_mem_sideInterior_of_reflection h x.property).elim hi (hs s)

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
  refine ⟨T.restrictChart e, mem_maximalAtlas_of_mem_regularCharts he, ?_, fun p hp => ?_⟩
  · refine ((T.restrictChart e).liftOpenEmbedding_source
      T.isOpen_compl_vertexPoints.isOpenEmbedding_subtypeVal).trans ?_
    ext p
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact mem_source_restrictChart.1 hy
    · exact fun hp => ⟨⟨p, notMem_vertexPoints_of_mem_source he hp⟩,
        mem_source_restrictChart.2 hp, rfl⟩
  · exact ((T.restrictChart e).liftOpenEmbedding_apply
      T.isOpen_compl_vertexPoints.isOpenEmbedding_subtypeVal
      (x := ⟨p, notMem_vertexPoints_of_mem_source he hp⟩)).trans (restrictChart_apply e _)

end TauCeti.PolygonalTable
