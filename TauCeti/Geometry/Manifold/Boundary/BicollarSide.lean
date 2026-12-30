/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
public import TauCeti.Geometry.Manifold.LocallyFlat.Bicollar
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# The side of a bicollared hypersurface is a manifold with boundary

Let `M` be a topological `(n + 1)`-manifold and `f : N → M` an `n`-manifold with a bicollar
`b : N × ℝ → M` (`TauCeti.IsBicollar`). A *side* of the bicollar is a set `C ⊆ M` which meets the
bicollar exactly in its half `b (N × [0, ∞))`, and which is open in `M` away from the image of `f`.
Cutting `M` along the image of `f` and keeping `C` produces a topological manifold with boundary:
this file equips `C` with charts in the Euclidean half-space `EuclideanHalfSpace (n + 1)`.

The charts are of two kinds.

* At a point of the image of `f`, the chart reads the bicollar backwards: a point `b (y, t)` with
  `t ≥ 0` goes to the chart coordinates of `y` in `N` together with the normal coordinate `t`,
  assembled into a point of the half-space by `TauCeti.EuclideanHalfSpace.collarDiffeomorph`. The
  image of `f` is sent to the boundary hyperplane.
* At any other point `x` of `C`, the chart is the restriction to `C`, away from the image of `f`, of
  a given open partial homeomorphism `e x` from `M` to the half-space, defined at `x`.

This atlas is `TauCeti.IsBicollar.sideChartedSpaceOfCharts`, for an arbitrary family `e`.
If `D ⊆ M` is the set on which the normal coordinate of `e x` at `x` is zero, the manifold boundary
of `C` is the
part of `range f ∪ D` in `C`. When `M` is itself a manifold with boundary and `e x` is its preferred
chart at `x`, then `D` is the boundary of `M`.

When `M` is modelled on `ℝⁿ⁺¹`, take for `e x` the preferred chart of `M` at `x`, followed by a
fixed homeomorphism of `ℝⁿ⁺¹` onto the open half-space `{x | 0 < x 0}` (exponentiating the zeroth
coordinate). Then `D` is empty, and the manifold boundary of `C` is exactly the image of `f`. This
special case is `TauCeti.IsBicollar.sideChartedSpace`.

This is how the manifolds with boundary of geometric topology arise from closed manifolds: the
exterior of a knot is the side of the boundary torus of a solid torus neighbourhood, and the
complement of an open ball, deleted for a connected sum, is a side of the boundary sphere.

When `N` is a `C^k` manifold, the bicollar is a `C^k` local diffeomorphism of `N × ℝ` into `M`, and
the maps `e x` and their inverses are `C^k`, these charts have `C^k` transition maps, so the side is
a `C^k` manifold with boundary.
Between two collar charts the transition is a chart change of `N` times the identity of the
normal coordinate, and between two charts off the image of `f` it is `e x'` after the inverse of
`e x`. Between a collar chart and a chart off the image of `f` it is the bicollar, or its inverse,
read in charts:
it is only defined at positive normal coordinate, where the truncation of the normal coordinate at
`0` plays no role.

## Main definitions

* `TauCeti.IsBicollar.offRangeChart`: the chart of `C` away from the image of `f` given by an open
  partial homeomorphism from `M` to the half-space.
* `TauCeti.IsBicollar.sideChartedSpaceOfCharts`: the charted-space structure on a side given by the
  collar charts and a family of charts off the image of `f`.
* `TauCeti.IsBicollar.sideChartedSpace`: the charted-space structure on a side of a bicollar,
  modelled on `EuclideanHalfSpace (n + 1)`. Every charted space is a `C⁰` manifold, so this is a
  topological manifold with boundary, and it is a smooth one when the bicollar is a smooth local
  diffeomorphism.

## Main results

* `TauCeti.IsBicollar.boundary_sideChartedSpaceOfCharts`,
  `TauCeti.IsBicollar.interior_sideChartedSpaceOfCharts`: the manifold boundary for this
  structure is `range f ∪ D`, and the manifold interior is its complement.
* `TauCeti.IsBicollar.isManifold_sideChartedSpaceOfCharts`: when the bicollar is a `C^k` local
  diffeomorphism and the charts off the image of `f` and their inverses are `C^k`, the side is a
  `C^k` manifold with boundary.
* `TauCeti.IsBicollar.contMDiff_subtypeVal_sideChartedSpaceOfCharts`: its inclusion into `M` is
  `C^k`.
* `TauCeti.IsBicollar.boundary_sideChartedSpace`: the manifold boundary of the side is the image
  of `f`.
* `TauCeti.IsBicollar.interior_sideChartedSpace`: its manifold interior is the rest of the side.
* `TauCeti.IsBicollar.isManifold_sideChartedSpace`: when the bicollar is a smooth local
  diffeomorphism, the side is a smooth manifold with boundary.
* `TauCeti.IsBicollar.contMDiff_subtypeVal_sideChartedSpace`: its inclusion into `M` is smooth.

## Implementation notes

The charted-space structure depends on the chosen bicollar: a set `C` may be a side of several
bicollars, so `sideChartedSpaceOfCharts` and `sideChartedSpace` are definitions rather than
instances.

## References

* M. Brown, *Locally flat imbeddings of topological manifolds*, Annals of Mathematics 75 (1962),
  331–341, for bicollared hypersurfaces.
* D. Rolfsen, *Knots and Links*, Publish or Perish (1976), Section 9F, for knot exteriors as
  manifolds with boundary.
-/

public section

noncomputable section

open Set Topology
open scoped Manifold
open OpenPartialHomeomorph (mem_target_and_mem_source_of_mem_symm_trans_source)

namespace TauCeti

variable {n : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {f : N → M} {b : N × ℝ → M} {C : Set M}

namespace IsBicollar

/-- The nonnegative half of a bicollar, read in the half-space model of the normal direction and
viewed in the side `C`. -/
def collarPiece (hC : b ⁻¹' C = univ ×ˢ Ici 0) : N × EuclideanHalfSpace 1 → C :=
  codRestrict (fun p => b (p.1, p.2.val 0)) C fun p => by
    have hp : (p.1, p.2.val 0) ∈ b ⁻¹' C := by
      rw [hC]
      exact ⟨mem_univ _, p.2.property⟩
    exact hp

omit [TopologicalSpace M] [TopologicalSpace N] in
/-- In the ambient space, the collar piece at `p` is the bicollar `b` at the point `p.1` of `N`
and the normal coordinate `p.2.val 0`. -/
@[simp]
theorem coe_collarPiece (hC : b ⁻¹' C = univ ×ˢ Ici 0) (p : N × EuclideanHalfSpace 1) :
    (collarPiece hC p : M) = b (p.1, p.2.val 0) :=
  (rfl)

/-- The nonnegative half of a bicollar is an open embedding into its side. -/
theorem isOpenEmbedding_collarPiece (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) : IsOpenEmbedding (collarPiece hC) := by
  have hcoord : IsEmbedding fun s : EuclideanHalfSpace 1 => s.val 0 :=
    Function.LeftInverse.isEmbedding EuclideanHalfSpace.normalRay_normalCoord
      EuclideanHalfSpace.continuous_normalRay (by fun_prop)
  refine ⟨((hb.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap hcoord)).codRestrict
    C _), ?_⟩
  have hrange : range (collarPiece hC) = Subtype.val ⁻¹' range b := by
    ext x
    refine ⟨?_, fun ⟨p, hp⟩ => ?_⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, (coe_collarPiece hC p).symm⟩
    · have hp' : p ∈ b ⁻¹' C := by
        rw [mem_preimage, hp]
        exact x.property
      rw [hC] at hp'
      refine ⟨(p.1, EuclideanHalfSpace.normalRay p.2), Subtype.ext ?_⟩
      rw [coe_collarPiece, EuclideanHalfSpace.normalRay_coe_apply, max_eq_left hp'.2, ← hp]
  rw [hrange]
  exact hb.isOpenEmbedding.isOpen_range.preimage continuous_subtypeVal

/-- At normal coordinate zero, a collar piece is the bicollared hypersurface. -/
theorem collarPiece_apply_zero (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (y : N) : (collarPiece hC (y, 0) : M) = f y := by
  rw [coe_collarPiece, EuclideanHalfSpace.val_zero_apply, hb.apply_zero]

/-- The chart of a side of a bicollar at a point `f y`: read the point through the bicollar, take
the chart of `N` at `y` on the first coordinate, and assemble the result with the normal
coordinate into a point of the half-space. -/
def collarChart (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hb : IsBicollar f b) (y : N) :
    OpenPartialHomeomorph C (EuclideanHalfSpace (n + 1)) :=
  haveI : Nonempty (N × EuclideanHalfSpace 1) := ⟨(y, 0)⟩
  ((isOpenEmbedding_collarPiece hb hC).toOpenPartialHomeomorph _).symm.trans
    (((chartAt (EuclideanSpace ℝ (Fin n)) y).prod (OpenPartialHomeomorph.refl _)).trans
      (EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).toHomeomorph.toOpenPartialHomeomorph)

/-- A collar chart contains its base point and sends it to the boundary hyperplane. -/
private theorem collarChart_spec (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y : N)
    {x : C} (hx : (x : M) = f y) :
    x ∈ (collarChart (n := n) hC hb y).source ∧ (collarChart (n := n) hC hb y x).val 0 = 0 := by
  have : Nonempty (N × EuclideanHalfSpace 1) := ⟨(y, 0)⟩
  have hxy : x = collarPiece hC (y, 0) := Subtype.ext (by rw [hx, collarPiece_apply_zero hb])
  have hsymm : ((isOpenEmbedding_collarPiece hb hC).toOpenPartialHomeomorph _).symm x = (y, 0) := by
    rw [hxy, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  refine ⟨?_, ?_⟩
  · simp only [collarChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target, OpenPartialHomeomorph.prod_source,
      OpenPartialHomeomorph.refl_source, Homeomorph.toOpenPartialHomeomorph_source, preimage_univ,
      inter_univ, mem_inter_iff, mem_preimage, hsymm, mem_prod, mem_univ, and_true]
    exact ⟨⟨_, hxy.symm⟩, mem_chart_source _ y⟩
  · simp only [collarChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsymm,
      OpenPartialHomeomorph.prod_apply, OpenPartialHomeomorph.refl_apply, id_eq,
      Homeomorph.toOpenPartialHomeomorph_apply, Diffeomorph.coe_toHomeomorph,
      EuclideanHalfSpace.collarDiffeomorph_apply_zero, EuclideanHalfSpace.val_zero_apply]

/-- A point of the bicollared hypersurface is in the source of the collar chart at the
corresponding base point. -/
theorem mem_collarChart_source_of_eq (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (y : N) {x : C} (hx : (x : M) = f y) :
    x ∈ (collarChart (n := n) hC hb y).source :=
  (collarChart_spec hb hC y hx).1

/-- A collar chart sends the bicollared hypersurface to the boundary hyperplane. -/
theorem collarChart_apply_zero_of_eq (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (y : N) {x : C} (hx : (x : M) = f y) :
    (collarChart (n := n) hC hb y x).val 0 = 0 :=
  (collarChart_spec hb hC y hx).2

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
private theorem isOpenEmbedding_inclusion_sdiff (hCo : IsOpen (C \ range f)) :
    IsOpenEmbedding (inclusion (sdiff_subset : C \ range f ⊆ C)) :=
  IsOpenEmbedding.inclusion sdiff_subset (hCo.preimage continuous_subtypeVal)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
private theorem inclusion_sdiff_symm_apply (hCo : IsOpen (C \ range f))
    [Nonempty ↥(C \ range f)] {c : C} (hc : (c : M) ∉ range f) :
    ((isOpenEmbedding_inclusion_sdiff hCo).toOpenPartialHomeomorph _).symm c =
      ⟨c, c.property, hc⟩ := by
  simpa only [inclusion_right] using
    (isOpenEmbedding_inclusion_sdiff hCo).toOpenPartialHomeomorph_left_inv
      (x := (⟨c, c.property, hc⟩ : ↥(C \ range f)))

/-- The chart at `x`, off the image of `f`, obtained from an open partial homeomorphism `e` of
the ambient space into the Euclidean half-space. -/
def offRangeChart (hCo : IsOpen (C \ range f)) (x : C) (hx : (x : M) ∉ range f)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))) :
    OpenPartialHomeomorph C (EuclideanHalfSpace (n + 1)) :=
  haveI : Nonempty ↥(C \ range f) := ⟨⟨x, x.property, hx⟩⟩
  ((isOpenEmbedding_inclusion_sdiff hCo).toOpenPartialHomeomorph _).symm.trans
    ((hCo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans e)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- A chart off the image of `f` applies its ambient partial homeomorphism away from that image. -/
theorem offRangeChart_apply (hCo : IsOpen (C \ range f)) (x : C) (hx : (x : M) ∉ range f)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1))) {c : C}
    (hc : (c : M) ∉ range f) : offRangeChart (n := n) hCo x hx e c = e c := by
  have : Nonempty ↥(C \ range f) := ⟨⟨x, x.property, hx⟩⟩
  have hsymm := inclusion_sdiff_symm_apply hCo hc
  simp only [offRangeChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsymm,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- A point is in the source of a chart off the image of `f` exactly when it is off that image
and in the ambient partial homeomorphism's source. -/
theorem mem_offRangeChart_source_iff (hCo : IsOpen (C \ range f)) (x : C)
    (hx : (x : M) ∉ range f) (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    {c : C} : c ∈ (offRangeChart (n := n) hCo x hx e).source ↔
      (c : M) ∉ range f ∧ (c : M) ∈ e.source := by
  have : Nonempty ↥(C \ range f) := ⟨⟨x, x.property, hx⟩⟩
  constructor
  · intro hc
    simp only [offRangeChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      mem_inter_iff, mem_preimage] at hc
    obtain ⟨⟨c', rfl⟩, hc'⟩ := hc
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hc'
    exact ⟨c'.property.2, hc'.2⟩
  · rintro ⟨hc, hce⟩
    have hsymm := inclusion_sdiff_symm_apply hCo hc
    simp only [offRangeChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_apply,
      mem_inter_iff, mem_preimage, hsymm]
    exact ⟨⟨⟨c, c.property, hc⟩, rfl⟩, mem_univ _, hce⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- A point in the target of a chart off the image of `f` lies in the ambient target, and the
inverse chart coerces to the inverse ambient partial homeomorphism. -/
private theorem mem_target_and_coe_symm_eq_of_mem_offRangeChart_target
    (hCo : IsOpen (C \ range f)) (x : C)
    (hx : (x : M) ∉ range f) (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    {z : EuclideanHalfSpace (n + 1)} (hz : z ∈ (offRangeChart (n := n) hCo x hx e).target) :
    z ∈ e.target ∧ ((offRangeChart (n := n) hCo x hx e).symm z : M) = e.symm z := by
  have : Nonempty ↥(C \ range f) := ⟨⟨x, x.property, hx⟩⟩
  simp only [offRangeChart, OpenPartialHomeomorph.trans_target,
    OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.coe_trans_symm,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage] at hz
  obtain ⟨⟨hzc, hval⟩, -⟩ := hz
  refine ⟨hzc, ?_⟩
  simp only [offRangeChart, OpenPartialHomeomorph.coe_trans_symm,
    OpenPartialHomeomorph.symm_symm, IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    Function.comp_apply, coe_inclusion]
  exact hCo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv _ hval

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- A point in the target of a chart off the image of `f` lies in the ambient partial
homeomorphism's target. -/
theorem mem_target_of_mem_offRangeChart_target (hCo : IsOpen (C \ range f)) (x : C)
    (hx : (x : M) ∉ range f) (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    {z : EuclideanHalfSpace (n + 1)} (hz : z ∈ (offRangeChart (n := n) hCo x hx e).target) :
    z ∈ e.target :=
  (mem_target_and_coe_symm_eq_of_mem_offRangeChart_target hCo x hx e hz).1

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The inverse of a chart off the image of `f` agrees with the inverse ambient partial
homeomorphism on its target. -/
theorem coe_offRangeChart_symm_apply_of_mem_target (hCo : IsOpen (C \ range f)) (x : C)
    (hx : (x : M) ∉ range f) (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    {z : EuclideanHalfSpace (n + 1)} (hz : z ∈ (offRangeChart (n := n) hCo x hx e).target) :
    ((offRangeChart (n := n) hCo x hx e).symm z : M) = e.symm z :=
  (mem_target_and_coe_symm_eq_of_mem_offRangeChart_target hCo x hx e hz).2

open Classical in
private def atlasChart (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f))
    (e : (x : C) → (x : M) ∉ range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (x : C) : OpenPartialHomeomorph C (EuclideanHalfSpace (n + 1)) :=
  if h : (x : M) ∈ range f then collarChart hC hb h.choose
  else offRangeChart hCo x h (e x h)

private theorem mem_atlasChart_source (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f))
    (e : (x : C) → (x : M) ∉ range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : ∀ x hx, (x : M) ∈ (e x hx).source) (x : C) :
    x ∈ (atlasChart (n := n) hb hC hCo e x).source := by
  by_cases h : (x : M) ∈ range f
  · rw [atlasChart, dite_eq_left h]
    exact mem_collarChart_source_of_eq hb hC _ h.choose_spec.symm
  · rw [atlasChart, dite_eq_right h]
    exact (mem_offRangeChart_source_iff hCo x h (e x h)).2 ⟨h, he x h⟩

private theorem atlasChart_spec (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) {D : Set M}
    (e : (x : C) → (x : M) ∉ range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : ∀ x hx, (x : M) ∈ (e x hx).source)
    (he0 : ∀ x hx, ((e x hx) x).val 0 = 0 ↔ (x : M) ∈ D) (x : C) :
    x ∈ (atlasChart (n := n) hb hC hCo e x).source ∧
      ((atlasChart (n := n) hb hC hCo e x x).val 0 = 0 ↔ (x : M) ∈ range f ∪ D) := by
  refine ⟨mem_atlasChart_source hb hC hCo e he x, ?_⟩
  by_cases h : (x : M) ∈ range f
  · rw [atlasChart, dite_eq_left h]
    exact iff_of_true (collarChart_apply_zero_of_eq hb hC _ h.choose_spec.symm) (mem_union_left _ h)
  · rw [atlasChart, dite_eq_right h, offRangeChart_apply hCo x h (e x h) h, he0]
    exact (or_iff_right h).symm

/-- The atlas assembled from collar charts on `range f` and charts off the image of `f`
elsewhere. -/
@[instance_reducible]
def sideChartedSpaceOfCharts (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f))
    (e : (x : C) → (x : M) ∉ range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : ∀ x hx, (x : M) ∈ (e x hx).source) :
    ChartedSpace (EuclideanHalfSpace (n + 1)) C where
  atlas := range (atlasChart hb hC hCo e)
  chartAt := atlasChart hb hC hCo e
  mem_chart_source := mem_atlasChart_source hb hC hCo e he
  chart_mem_atlas x := mem_range_self x

open Classical in
/-- The preferred chart of the generic atlas is a collar chart on the image of `f` and a chart
off that image elsewhere. -/
theorem sideChartedSpaceOfCharts_chartAt (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f))
    (e : (x : C) → (x : M) ∉ range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : ∀ x hx, (x : M) ∈ (e x hx).source) (x : C) :
    letI := sideChartedSpaceOfCharts (n := n) hb hC hCo e he
    chartAt (EuclideanHalfSpace (n + 1)) x =
      if h : (x : M) ∈ range f then collarChart hC hb h.choose
      else offRangeChart hCo x h (e x h) := (rfl)

/-- The manifold boundary of `C` for `sideChartedSpaceOfCharts` is the part of `range f ∪ D` in
`C`, where `D` is the set on which the normal coordinate of `e x` at `x` vanishes. -/
theorem boundary_sideChartedSpaceOfCharts (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) {D : Set M}
    (e : (x : C) → (x : M) ∉ range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : ∀ x hx, (x : M) ∈ (e x hx).source)
    (he0 : ∀ x hx, ((e x hx) x).val 0 = 0 ↔ (x : M) ∈ D) :
    letI := sideChartedSpaceOfCharts (n := n) hb hC hCo e he
    (𝓡∂ (n + 1)).boundary C = Subtype.val ⁻¹' (range f ∪ D) := by
  let := sideChartedSpaceOfCharts (n := n) hb hC hCo e he
  ext x
  simp only [mem_preimage]
  exact (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff
    (e := chartAt (EuclideanHalfSpace (n + 1)) x) (mem_chart_source _ _)).trans
      (atlasChart_spec hb hC hCo e he he0 x).2

/-- The manifold interior of `C` for `sideChartedSpaceOfCharts` is the complement in `C` of
`range f ∪ D`, where `D` is the set on which the normal coordinate of `e x` at `x` vanishes. -/
theorem interior_sideChartedSpaceOfCharts (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) {D : Set M}
    (e : (x : C) → (x : M) ∉ range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : ∀ x hx, (x : M) ∈ (e x hx).source)
    (he0 : ∀ x hx, ((e x hx) x).val 0 = 0 ↔ (x : M) ∈ D) :
    letI := sideChartedSpaceOfCharts (n := n) hb hC hCo e he
    (𝓡∂ (n + 1)).interior C = Subtype.val ⁻¹' (range f ∪ D)ᶜ := by
  let := sideChartedSpaceOfCharts (n := n) hb hC hCo e he
  rw [← ModelWithCorners.compl_boundary, boundary_sideChartedSpaceOfCharts hb hC hCo e he he0,
    preimage_compl]

section Side

variable [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]

private def sideOffRangeChart (x : C) : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)) :=
  (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x : M)).trans
    ((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph _)

private theorem mem_sideOffRangeChart_source (x : C) :
    (x : M) ∈ (sideOffRangeChart (n := n) x).source := by
  simp [sideOffRangeChart]

private theorem sideOffRangeChart_val_zero (x : C) :
    ((sideOffRangeChart (n := n) x) x).val 0 = 0 ↔ (x : M) ∈ (∅ : Set M) := by
  simp [sideOffRangeChart, EuclideanHalfSpace.interiorEmbedding_coe_apply_zero]

/-- A side `C` of a bicollar `b` of `f : N → M` — a set meeting the bicollar exactly in its
nonnegative half and open away from the image of `f` — is charted on the Euclidean half-space
`EuclideanHalfSpace (n + 1)`. The image of `f` is its manifold boundary
(`TauCeti.IsBicollar.boundary_sideChartedSpace`). -/
@[instance_reducible]
def sideChartedSpace (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) : ChartedSpace (EuclideanHalfSpace (n + 1)) C :=
  sideChartedSpaceOfCharts hb hC hCo (fun x _ ↦ sideOffRangeChart x)
    (fun x _ ↦ mem_sideOffRangeChart_source x)

/-- The manifold boundary of a side of a bicollar of `f` is the image of `f`. -/
theorem boundary_sideChartedSpace (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    (𝓡∂ (n + 1)).boundary C = Subtype.val ⁻¹' range f := by
  simpa only [sideChartedSpace, union_empty] using
    (boundary_sideChartedSpaceOfCharts (D := (∅ : Set M)) hb hC hCo
      (fun x _ ↦ sideOffRangeChart (n := n) x) (fun x _ ↦ mem_sideOffRangeChart_source x)
      (fun x _ ↦ sideOffRangeChart_val_zero x))

/-- The manifold interior of a side of a bicollar of `f` is the part of the side off the image
of `f`. -/
theorem interior_sideChartedSpace (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    (𝓡∂ (n + 1)).interior C = Subtype.val ⁻¹' (range f)ᶜ := by
  simpa only [sideChartedSpace, union_empty] using
    (interior_sideChartedSpaceOfCharts (D := (∅ : Set M)) hb hC hCo
      (fun x _ ↦ sideOffRangeChart (n := n) x) (fun x _ ↦ mem_sideOffRangeChart_source x)
      (fun x _ ↦ sideOffRangeChart_val_zero x))

end Side

/-! ### Smoothness of the side -/

section Smooth

/-- Applying a collar chart to a collar piece reads its two coordinates. -/
@[simp]
theorem collarChart_apply_collarPiece (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y : N) (q : N × EuclideanHalfSpace 1) :
    collarChart (n := n) hC hb y (collarPiece hC q) =
      EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n
        (chartAt (EuclideanSpace ℝ (Fin n)) y q.1, q.2) := by
  have : Nonempty (N × EuclideanHalfSpace 1) := ⟨(y, 0)⟩
  simp only [collarChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv, OpenPartialHomeomorph.prod_apply,
    OpenPartialHomeomorph.refl_apply, id_eq, Homeomorph.toOpenPartialHomeomorph_apply,
    Diffeomorph.coe_toHomeomorph]

/-- The inverse of a collar chart is computed by the inverse charts on the two coordinates. -/
theorem collarChart_symm_apply (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (y : N) (z : EuclideanHalfSpace (n + 1)) :
    (collarChart (n := n) hC hb y).symm z = collarPiece hC
      ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm
          ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1,
        ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).2) := by
  simp [collarChart]

/-- A point is in a collar chart's target exactly when the first coordinate of its inverse
image under `collarDiffeomorph` lies in the corresponding chart target. -/
theorem mem_collarChart_target_iff (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y : N) {z : EuclideanHalfSpace (n + 1)} :
    z ∈ (collarChart (n := n) hC hb y).target ↔
      ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1 ∈
        (chartAt (EuclideanSpace ℝ (Fin n)) y).target := by
  simp [collarChart]

/-- A collar piece is in a collar chart's source exactly when its first coordinate is in the
corresponding chart source. -/
@[simp]
theorem collarPiece_mem_collarChart_source_iff (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y : N) (q : N × EuclideanHalfSpace 1) :
    collarPiece hC q ∈ (collarChart (n := n) hC hb y).source ↔
      q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
  have : Nonempty (N × EuclideanHalfSpace 1) := ⟨(y, 0)⟩
  simp [collarChart, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

variable {k : WithTop ℕ∞}

/-- Read through the inverse of a collar chart, the point of `N × [0, ∞)` depends smoothly on
the chart coordinates. -/
private theorem contMDiffAt_collarChart_symm_pair [IsManifold (𝓡 n) k N] (y : N)
    {z : EuclideanHalfSpace (n + 1)}
    (hz : ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1 ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) y).target) :
    ContMDiffAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) k (fun z ↦
      ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm
          ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1,
        ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).2)) z := by
  have hcd : ContMDiff (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) k
      (EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm :=
    (EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm.contMDiff.of_le le_top
  exact ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hz).comp z
    (contMDiff_fst.comp hcd).contMDiffAt).prodMk (contMDiff_snd.comp hcd).contMDiffAt

/-- Read through the inverse of a collar chart, the point of `M` depends smoothly on the chart
coordinates, for any target model. -/
private theorem contMDiffAt_collarChart_symm_coe {F H : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [ChartedSpace H M]
    [IsManifold (𝓡 n) k N] (hbd : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) I k b) (y : N)
    {z : EuclideanHalfSpace (n + 1)}
    (hz : ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1 ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) y).target) :
    ContMDiffAt (𝓡∂ (n + 1)) I k (fun z ↦ b
      ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm
          ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1,
        ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).2.val 0)) z := by
  have hp := contMDiffAt_collarChart_symm_pair (k := k) y hz
  have hq : ContMDiff ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod 𝓘(ℝ)) k
      (fun p : N × EuclideanHalfSpace 1 ↦ (p.1, p.2.val 0)) :=
    contMDiff_fst.prodMk ((contDiff_piLp_apply 2).contMDiff.comp
      ((𝓡∂ 1).contMDiff.comp contMDiff_snd))
  -- Elaborated without the expected type, which would unify the pair map with `collarDiffeomorph`.
  have h := hbd.contMDiffAt.comp z (hq.contMDiffAt.comp z hp)
  exact h

/-- Reading a smooth family of points of `N × [0, ∞)` in a collar chart is smooth. -/
private theorem contMDiffAt_collarDiffeomorph_chartAt [IsManifold (𝓡 n) k N] (y : N)
    {g : EuclideanHalfSpace (n + 1) → N × EuclideanHalfSpace 1} {z : EuclideanHalfSpace (n + 1)}
    (hg : ContMDiffAt (𝓡∂ (n + 1)) ((𝓡 n).prod (𝓡∂ 1)) k g z)
    (hgz : (g z).1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source) :
    ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k (fun z ↦ EuclideanHalfSpace.collarDiffeomorph
      (k := ⊤) n (chartAt (EuclideanSpace ℝ (Fin n)) y (g z).1, (g z).2)) z :=
  ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).contMDiff.of_le le_top).contMDiffAt.comp z
    (((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hgz).comp z
      (contMDiffAt_fst.comp z hg)).prodMk (contMDiffAt_snd.comp z hg))

/-- If the inverse of one collar chart at `z` lies in a second collar chart's source, then the
first boundary coordinate of `z`, read in the first chart of `N`, lies in the second chart
source. -/
private theorem collarChart_symm_mem_collarChart_source (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y y' : N) {z : EuclideanHalfSpace (n + 1)}
    (hz : (collarChart (n := n) hC hb y).symm z ∈ (collarChart (n := n) hC hb y').source) :
    (chartAt (EuclideanSpace ℝ (Fin n)) y).symm
        ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1 ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) y').source := by
  rw [collarChart_symm_apply, collarPiece_mem_collarChart_source_iff] at hz
  exact hz

/-- Transitions between two collar charts are smooth. -/
theorem contMDiffOn_collarChart_symm_trans_collarChart [IsManifold (𝓡 n) k N]
    (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y y' : N) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((collarChart (n := n) hC hb y).symm ≫ₕ collarChart (n := n) hC hb y')
      ((collarChart (n := n) hC hb y).symm ≫ₕ collarChart (n := n) hC hb y').source := by
  intro z hz
  obtain ⟨hzt, hzs⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hz
  have hF : ⇑((collarChart (n := n) hC hb y).symm ≫ₕ collarChart (n := n) hC hb y') = fun w ↦
      EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n
        (chartAt (EuclideanSpace ℝ (Fin n)) y' ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm
          ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).1),
          ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).2) := by
    ext1 w
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, collarChart_symm_apply,
      collarChart_apply_collarPiece]
  rw [hF]
  exact (contMDiffAt_collarDiffeomorph_chartAt y'
    (contMDiffAt_collarChart_symm_pair y
      ((mem_collarChart_target_iff hb hC y).mp hzt))
    (collarChart_symm_mem_collarChart_source hb hC y y' hzs)).contMDiffWithinAt

section OffRangeSmooth

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [ChartedSpace H M]

/-- Transitions from a collar chart to a chart off the image of `f` are smooth when the bicollar
is a local diffeomorphism and the latter chart is smooth on its source. -/
theorem contMDiffOn_collarChart_symm_trans_offRangeChart [IsManifold (𝓡 n) k N]
    (hb : IsBicollar f b) (hbd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) I k b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) (y : N) (x : C)
    (hx : (x : M) ∉ range f) (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : ContMDiffOn I (𝓡∂ (n + 1)) k e e.source) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((collarChart (n := n) hC hb y).symm ≫ₕ offRangeChart (n := n) hCo x hx e)
      ((collarChart (n := n) hC hb y).symm ≫ₕ offRangeChart (n := n) hCo x hx e).source := by
  have hF : ∀ w ∈ ((collarChart (n := n) hC hb y).symm ≫ₕ
      offRangeChart (n := n) hCo x hx e).source,
      ((collarChart (n := n) hC hb y).symm ≫ₕ offRangeChart (n := n) hCo x hx e) w =
        e (b ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm
          ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).1,
          ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).2.val 0)) := by
    intro w hw
    -- Only membership in the target chart's source is needed for the transition formula.
    replace hw := (mem_target_and_mem_source_of_mem_symm_trans_source hw).2
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, offRangeChart_apply hCo x hx e
      ((mem_offRangeChart_source_iff hCo x hx e).1 hw).1, collarChart_symm_apply,
      coe_collarPiece]
  refine ContMDiffOn.congr ?_ hF
  intro z hz
  obtain ⟨hzt, hzs⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hz
  have hzs' := ((mem_offRangeChart_source_iff hCo x hx e).1 hzs).2
  rw [collarChart_symm_apply, coe_collarPiece] at hzs'
  exact ((he.contMDiffAt (e.open_source.mem_nhds hzs')).comp z
    (contMDiffAt_collarChart_symm_coe hbd.contMDiff y
      ((mem_collarChart_target_iff hb hC y).mp hzt))).contMDiffWithinAt

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- Transitions between charts off the image of `f` are smooth when the charts and their inverses
are smooth on their sources and targets. -/
theorem contMDiffOn_offRangeChart_symm_trans_offRangeChart
    (hCo : IsOpen (C \ range f)) (x : C) (hx : (x : M) ∉ range f)
    (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (hes : ContMDiffOn (𝓡∂ (n + 1)) I k e.symm e.target) (x' : C)
    (hx' : (x' : M) ∉ range f) (e' : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he' : ContMDiffOn I (𝓡∂ (n + 1)) k e' e'.source) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ offRangeChart (n := n) hCo x' hx' e')
      ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ
        offRangeChart (n := n) hCo x' hx' e').source := by
  have hF : ∀ w ∈ ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ
      offRangeChart (n := n) hCo x' hx' e').source,
      ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ offRangeChart (n := n) hCo x' hx' e') w =
        e' (e.symm w) := by
    intro w hw
    obtain ⟨hwt, hw⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hw
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, offRangeChart_apply hCo x' hx' e'
      ((mem_offRangeChart_source_iff hCo x' hx' e').1 hw).1,
      coe_offRangeChart_symm_apply_of_mem_target hCo x hx e hwt]
  refine ContMDiffOn.congr ?_ hF
  intro z hz
  obtain ⟨hzt, hzs⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hz
  have hzt' := mem_target_of_mem_offRangeChart_target hCo x hx e hzt
  have hzeq := coe_offRangeChart_symm_apply_of_mem_target hCo x hx e hzt
  have hzs' := ((mem_offRangeChart_source_iff hCo x' hx' e').1 hzs).2
  rw [hzeq] at hzs'
  exact ((he'.contMDiffAt (e'.open_source.mem_nhds hzs')).comp z
    (hes.contMDiffAt (e.open_target.mem_nhds hzt'))).contMDiffWithinAt

/-- A point in the source of a transition from a chart off the image of `f` to a collar chart is
a point of the collar at positive depth. -/
private theorem exists_collarPiece_eq_offRangeChart_symm (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) (x : C)
    (hx : (x : M) ∉ range f) (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (y : N) {w : EuclideanHalfSpace (n + 1)}
    (hw : w ∈ ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ
      collarChart (n := n) hC hb y).source) :
    ∃ q, collarPiece hC q = (offRangeChart (n := n) hCo x hx e).symm w ∧
      q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source ∧ 0 < q.2.val 0 ∧
      e.symm w = b (q.1, q.2.val 0) := by
  obtain ⟨hwt, hws⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hw
  let z := collarChart (n := n) hC hb y ((offRangeChart (n := n) hCo x hx e).symm w)
  let q : N × EuclideanHalfSpace 1 :=
    ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm
      ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1,
      ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).2)
  have hq : collarPiece hC q = (offRangeChart (n := n) hCo x hx e).symm w := by
    rw [← collarChart_symm_apply]
    exact (collarChart (n := n) hC hb y).left_inv hws
  have hq1 : q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
    rw [← collarPiece_mem_collarChart_source_iff hb hC y q, hq]
    exact hws
  refine ⟨q, hq, hq1, lt_of_le_of_ne q.2.property fun h ↦ ?_,
    (coe_offRangeChart_symm_apply_of_mem_target hCo x hx e hwt).symm.trans
      (by rw [← hq, coe_collarPiece])⟩
  refine ((mem_offRangeChart_source_iff hCo x hx e).1
    ((offRangeChart (n := n) hCo x hx e).map_target hwt)).1 ⟨q.1, ?_⟩
  rw [← hq, coe_collarPiece, ← h, hb.apply_zero]

open Function in
/-- Transitions from a chart off the image of `f` to a collar chart are smooth when the inverse
of the former chart is smooth and the bicollar is a local diffeomorphism. -/
theorem contMDiffOn_offRangeChart_symm_trans_collarChart [IsManifold (𝓡 n) k N]
    (hb : IsBicollar f b) (hbd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) I k b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) (x : C)
    (hx : (x : M) ∉ range f) (e : OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (hes : ContMDiffOn (𝓡∂ (n + 1)) I k e.symm e.target) (y : N) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ collarChart (n := n) hC hb y)
      ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ collarChart (n := n) hC hb y).source := by
  have : Nonempty (N × ℝ) := ⟨(y, 0)⟩
  have hbinv (q : N × ℝ) : invFunOn b univ (b q) = q :=
    hb.isOpenEmbedding.injective.injOn.leftInvOn_invFunOn (mem_univ q)
  have hF : ∀ w ∈ ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ
      collarChart (n := n) hC hb y).source,
      ((offRangeChart (n := n) hCo x hx e).symm ≫ₕ collarChart (n := n) hC hb y) w =
        EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n
          (chartAt (EuclideanSpace ℝ (Fin n)) y (invFunOn b univ (e.symm w)).1,
            EuclideanHalfSpace.normalRay (invFunOn b univ (e.symm w)).2) := by
    intro w hw
    obtain ⟨q, hq, -, -, hσ⟩ := exists_collarPiece_eq_offRangeChart_symm hb hC hCo x hx e y hw
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hq, collarChart_apply_collarPiece,
      hσ, hbinv, EuclideanHalfSpace.normalRay_normalCoord]
  refine ContMDiffOn.congr ?_ hF
  intro z hz
  obtain ⟨q, -, hq1, hq2, hσz⟩ := exists_collarPiece_eq_offRangeChart_symm hb hC hCo x hx e y hz
  obtain ⟨hzt, -⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hz
  have hzt' := mem_target_of_mem_offRangeChart_target hCo x hx e hzt
  have hB : ContMDiffAt (𝓡∂ (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) k
      (fun w ↦ invFunOn b univ (e.symm w)) z := by
    refine ContMDiffAt.comp z ((IsLocalDiffeomorphOn.contMDiffOn_invFunOn
      (hbd.isLocalDiffeomorphOn univ) isOpen_univ
      hb.isOpenEmbedding.injective.injOn).contMDiffAt ?_)
      (hes.contMDiffAt (e.open_target.mem_nhds hzt'))
    rw [image_univ]
    exact hb.isOpenEmbedding.isOpen_range.mem_nhds ⟨_, hσz.symm⟩
  refine (contMDiffAt_collarDiffeomorph_chartAt y (g := fun w ↦
    ((invFunOn b univ (e.symm w)).1, EuclideanHalfSpace.normalRay (invFunOn b univ (e.symm w)).2))
    ((contMDiffAt_fst.comp z hB).prodMk ?_) (by simpa [hσz, hbinv] using hq1)).contMDiffWithinAt
  refine (EuclideanHalfSpace.contMDiffOn_normalRay.contMDiffAt (Ici_mem_nhds ?_)).comp z
    (contMDiffAt_snd.comp z hB)
  simpa [hσz, hbinv] using hq2

/-- The generic atlas is `C^k` when the bicollar is a `C^k` local diffeomorphism and every chart
off the image of `f` and its inverse is `C^k` on its source or target. -/
theorem isManifold_sideChartedSpaceOfCharts [IsManifold (𝓡 n) k N]
    (hb : IsBicollar f b) (hbd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) I k b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f))
    (e : (x : C) → (x : M) ∉ range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : ∀ x hx, (x : M) ∈ (e x hx).source)
    (hed : ∀ x hx, ContMDiffOn I (𝓡∂ (n + 1)) k (e x hx) (e x hx).source)
    (hes : ∀ x hx, ContMDiffOn (𝓡∂ (n + 1)) I k (e x hx).symm (e x hx).target) :
    letI := sideChartedSpaceOfCharts (n := n) hb hC hCo e he
    IsManifold (𝓡∂ (n + 1)) k C := by
  let := sideChartedSpaceOfCharts (n := n) hb hC hCo e he
  have key (x x' : C) : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((atlasChart (n := n) hb hC hCo e x).symm ≫ₕ atlasChart (n := n) hb hC hCo e x')
      ((atlasChart (n := n) hb hC hCo e x).symm ≫ₕ atlasChart (n := n) hb hC hCo e x').source := by
    unfold atlasChart
    split_ifs
    · exact contMDiffOn_collarChart_symm_trans_collarChart hb hC _ _
    · exact contMDiffOn_collarChart_symm_trans_offRangeChart hb hbd hC hCo _ _ _ _ (hed _ _)
    · exact contMDiffOn_offRangeChart_symm_trans_collarChart hb hbd hC hCo _ _ _ (hes _ _) _
    · exact contMDiffOn_offRangeChart_symm_trans_offRangeChart hCo _ _ _ (hes _ _) _ _ _
        (hed _ _)
  refine { compatible := ?_ }
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  have hsymm : ((atlasChart (n := n) hb hC hCo e x).symm ≫ₕ
      atlasChart (n := n) hb hC hCo e x').symm =
      (atlasChart (n := n) hb hC hCo e x').symm ≫ₕ atlasChart hb hC hCo e x := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have hrefl : OpenPartialHomeomorph.refl (EuclideanHalfSpace (n + 1)) ∈
      IsManifold.maximalAtlas (𝓡∂ (n + 1)) k (EuclideanHalfSpace (n + 1)) :=
    (contDiffGroupoid k (𝓡∂ (n + 1))).id_mem_maximalAtlas
  simpa using symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn hrefl hrefl (key x x')
    (by rw [← OpenPartialHomeomorph.symm_source, hsymm]; exact key x' x)

/-- The inclusion into the ambient manifold is `C^k` for the generic atlas when the bicollar and
all inverse charts off the image of `f` are `C^k`. -/
theorem contMDiff_subtypeVal_sideChartedSpaceOfCharts [IsManifold (𝓡 n) k N]
    (hb : IsBicollar f b) (hbd : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) I k b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f))
    (e : (x : C) → (x : M) ∉ range f → OpenPartialHomeomorph M (EuclideanHalfSpace (n + 1)))
    (he : ∀ x hx, (x : M) ∈ (e x hx).source)
    (hes : ∀ x hx, ContMDiffOn (𝓡∂ (n + 1)) I k (e x hx).symm (e x hx).target) :
    letI := sideChartedSpaceOfCharts (n := n) hb hC hCo e he
    ContMDiff (𝓡∂ (n + 1)) I k (Subtype.val : C → M) := by
  let := sideChartedSpaceOfCharts (n := n) hb hC hCo e he
  intro c
  have hc := (atlasChart (n := n) hb hC hCo e c).map_source (mem_atlasChart_source hb hC hCo e he c)
  have key : ContMDiffAt (𝓡∂ (n + 1)) I k
      (fun z ↦ ((atlasChart (n := n) hb hC hCo e c).symm z : M))
      (atlasChart hb hC hCo e c c) := by
    revert hc
    unfold atlasChart
    split_ifs
    · intro hc
      refine (contMDiffAt_collarChart_symm_coe hbd _
        ((mem_collarChart_target_iff hb hC _).mp hc)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [collarChart_symm_apply, coe_collarPiece]
    · intro hc
      have hzt := mem_target_of_mem_offRangeChart_target hCo c _ (e c _) hc
      refine ((hes c _).contMDiffAt ((e c _).open_target.mem_nhds hzt)).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((OpenPartialHomeomorph.open_target _).mem_nhds hc)
          fun z hz ↦ ?_)
      exact coe_offRangeChart_symm_apply_of_mem_target hCo c _ (e c _) hz
  rw [contMDiffAt_iff_source]
  exact key.comp_contMDiffWithinAt_of_eq ((𝓡∂ (n + 1)).contMDiffOn_symm _ (mem_range_self _))
    ((𝓡∂ (n + 1)).left_inv _)

end OffRangeSmooth

section SideSmooth

variable [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]

private theorem contMDiffOn_sideOffRangeChart [IsManifold (𝓡 (n + 1)) k M] (x : C) :
    ContMDiffOn (𝓡 (n + 1)) (𝓡∂ (n + 1)) k (sideOffRangeChart (n := n) x)
      (sideOffRangeChart (n := n) x).source := by
  intro y hy
  simp only [sideOffRangeChart, OpenPartialHomeomorph.trans_source, mem_inter_iff,
    mem_preimage] at hy
  exact ((EuclideanHalfSpace.contMDiff_interiorEmbedding n).contMDiffAt.comp y
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (x : M))
      hy.1)).contMDiffWithinAt

private theorem contMDiffOn_sideOffRangeChart_symm [IsManifold (𝓡 (n + 1)) k M] (x : C) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (sideOffRangeChart (n := n) x).symm
      (sideOffRangeChart (n := n) x).target := by
  intro z hz
  simp only [sideOffRangeChart, OpenPartialHomeomorph.trans_target, mem_inter_iff,
    mem_preimage] at hz
  exact ((contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (x : M))
    hz.2).comp z ((EuclideanHalfSpace.contMDiffOn_interiorEmbedding_symm_target n).contMDiffAt
      (((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
        _).open_target.mem_nhds hz.1))).contMDiffWithinAt

/-- **The side of a smooth bicollar is a smooth manifold with boundary.** Let `M` be a `C^k`
`(n + 1)`-manifold and `N` a `C^k` `n`-manifold. If the bicollar `b : N × ℝ → M` of `f` is a `C^k`
local diffeomorphism, then the charts of `TauCeti.IsBicollar.sideChartedSpace` on a side `C` have
`C^k` transition maps, so `C` is a `C^k` manifold with boundary, its boundary being the image of
`f` (`TauCeti.IsBicollar.boundary_sideChartedSpace`). -/
theorem isManifold_sideChartedSpace [IsManifold (𝓡 (n + 1)) k M] [IsManifold (𝓡 n) k N]
    (hb : IsBicollar f b) (hbd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    IsManifold (𝓡∂ (n + 1)) k C := by
  simpa only [sideChartedSpace] using
    (isManifold_sideChartedSpaceOfCharts hb hbd hC hCo (fun x _ ↦ sideOffRangeChart (n := n) x)
      (fun x _ ↦ mem_sideOffRangeChart_source x) (fun x _ ↦ contMDiffOn_sideOffRangeChart x)
      (fun x _ ↦ contMDiffOn_sideOffRangeChart_symm x))

/-- The inclusion of a side of a smooth bicollar into the ambient manifold is `C^k`, for the
manifold structure of `TauCeti.IsBicollar.isManifold_sideChartedSpace`. -/
theorem contMDiff_subtypeVal_sideChartedSpace [IsManifold (𝓡 (n + 1)) k M]
    [IsManifold (𝓡 n) k N] (hb : IsBicollar f b)
    (hbd : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (Subtype.val : C → M) := by
  simpa only [sideChartedSpace] using
    (contMDiff_subtypeVal_sideChartedSpaceOfCharts hb hbd hC hCo
      (fun x _ ↦ sideOffRangeChart (n := n) x) (fun x _ ↦ mem_sideOffRangeChart_source x)
      (fun x _ ↦ contMDiffOn_sideOffRangeChart_symm x))

end SideSmooth

end Smooth

end IsBicollar

end TauCeti
