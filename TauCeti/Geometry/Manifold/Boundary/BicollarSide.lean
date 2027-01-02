/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
public import TauCeti.Geometry.Manifold.LocallyFlat.Bicollar
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Injective
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# The side of a bicollared hypersurface is a manifold with boundary

Let `M` be a topological `(n + 1)`-manifold and `f : N → M` an `n`-manifold with a bicollar
`b : N × ℝ → M` (`TauCeti.IsBicollar`). A *side* of the bicollar is a set `C ⊆ M` which meets the
bicollar exactly in its half `b (N × [0, ∞))`, and which is open in `M` away from the image of `f`.
Cutting `M` along the image of `f` and keeping `C` produces a topological manifold with boundary:
this file equips `C` with charts in the Euclidean half-space `EuclideanHalfSpace (n + 1)` and shows
that its manifold boundary is exactly the image of `f`.

The charts are of two kinds.

* At a point of the image of `f`, the chart reads the bicollar backwards: a point `b (y, t)` with
  `t ≥ 0` goes to the chart coordinates of `y` in `N` together with the normal coordinate `t`,
  assembled into a point of the half-space by `TauCeti.EuclideanHalfSpace.collarDiffeomorph`. The
  image of `f` is sent to the boundary hyperplane.
* At any other point of `C`, the chart is a chart of `M`, followed by a fixed homeomorphism of
  `ℝⁿ⁺¹` onto the open half-space `{x | 0 < x 0}` (exponentiating the zeroth coordinate). These
  points are therefore interior points.

This is how the manifolds with boundary of geometric topology arise from closed manifolds: the
exterior of a knot is the side of the boundary torus of a solid torus neighbourhood, and the
complement of an open ball, deleted for a connected sum, is a side of the boundary sphere.

When `M` and `N` are `C^k` manifolds and the bicollar is a `C^k` local diffeomorphism of `N × ℝ`
into `M`, these charts have `C^k` transition maps, so the side is a `C^k` manifold with boundary.
Between two collar charts the transition is a chart change of `N` times the identity of the
normal coordinate, and between two interior charts it is a chart change of `M`. Between a collar
chart and an interior chart it is the bicollar, or its inverse, read in charts: it is only defined
at positive normal coordinate, where the truncation of the normal coordinate at `0` plays no role.
This structure is the one induced from `M`: a map into the side is `C^k` exactly when it is `C^k` as
a map into `M`.

If `N` is a `C^k` manifold, the intrinsic boundary of the side is `C^k`-diffeomorphic to `N`, with
inverse `f`; neither smoothness of the bicollar nor a `C^k` structure on `M` is needed.

## Main definitions

* `TauCeti.IsBicollar.sideChartedSpace`: the charted-space structure on a side of a bicollar,
  modelled on `EuclideanHalfSpace (n + 1)`. Every charted space is a `C⁰` manifold, so this is a
  topological manifold with boundary, and it is a smooth one when the bicollar is a smooth local
  diffeomorphism.
* `TauCeti.IsBicollar.sideBoundaryDiffeomorph`: when `N` is a `C^k` manifold, the `C^k`
  diffeomorphism from the boundary of a side to `N`, with inverse `f`.

## Main results

* `TauCeti.IsBicollar.boundary_sideChartedSpace`: the manifold boundary of the side is the image
  of `f`.
* `TauCeti.IsBicollar.interior_sideChartedSpace`: its manifold interior is the rest of the side.
* `TauCeti.IsBicollar.isManifold_sideChartedSpace`: when the bicollar is a smooth local
  diffeomorphism, the side is a smooth manifold with boundary.
* `TauCeti.IsBicollar.contMDiff_subtypeVal_sideChartedSpace`: its inclusion into `M` is smooth.
* `TauCeti.IsBicollar.contMDiffAt_iff_comp_subtypeVal_sideChartedSpace` and
  `TauCeti.IsBicollar.contMDiff_iff_comp_subtypeVal_sideChartedSpace`: when the bicollar is a
  smooth local diffeomorphism, a map into the side is smooth exactly when its composite with the
  inclusion into `M` is.
* `TauCeti.IsBicollar.contMDiff_codRestrict_zero`: when `N` is a `C^k` manifold, `f` is `C^k` as a
  map into the side.
* `TauCeti.IsBicollar.apply_sideBoundaryDiffeomorph`: applying `f` to the forward boundary
  point recovers the original boundary point.

## Implementation notes

The charted-space structure depends on the chosen bicollar: a set `C` may be a side of several
bicollars, so `sideChartedSpace` is a definition rather than an instance.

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
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {f : N → M} {b : N × ℝ → M} {C : Set M}

namespace IsBicollar

/-- The nonnegative half of a bicollar, read in the half-space model of the normal direction and
viewed in the side `C`. -/
private def collarPiece (hC : b ⁻¹' C = univ ×ˢ Ici 0) : N × EuclideanHalfSpace 1 → C :=
  codRestrict (fun p => b (p.1, p.2.val 0)) C fun p => by
    have hp : (p.1, p.2.val 0) ∈ b ⁻¹' C := by
      rw [hC]
      exact ⟨mem_univ _, p.2.property⟩
    exact hp

omit [TopologicalSpace M] [TopologicalSpace N] in
private theorem coe_collarPiece (hC : b ⁻¹' C = univ ×ˢ Ici 0) (p : N × EuclideanHalfSpace 1) :
    (collarPiece hC p : M) = b (p.1, p.2.val 0) :=
  (rfl)

private theorem isOpenEmbedding_collarPiece (hb : IsBicollar f b)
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

private theorem collarPiece_apply_zero (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (y : N) : (collarPiece hC (y, 0) : M) = f y := by
  rw [coe_collarPiece, EuclideanHalfSpace.val_zero_apply, hb.apply_zero]

/-- The chart of a side of a bicollar at a point `f y`: read the point through the bicollar, take
the chart of `N` at `y` on the first coordinate, and assemble the result with the normal
coordinate into a point of the half-space. -/
private def collarChart (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hb : IsBicollar f b) (y : N) :
    OpenPartialHomeomorph C (EuclideanHalfSpace (n + 1)) :=
  haveI : Nonempty (N × EuclideanHalfSpace 1) := ⟨(y, 0)⟩
  ((isOpenEmbedding_collarPiece hb hC).toOpenPartialHomeomorph _).symm.trans
    (((chartAt (EuclideanSpace ℝ (Fin n)) y).prod (OpenPartialHomeomorph.refl _)).trans
      (EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).toHomeomorph.toOpenPartialHomeomorph)

omit [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] in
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

omit [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
private theorem isOpenEmbedding_inclusion_sdiff (hCo : IsOpen (C \ range f)) :
    IsOpenEmbedding (inclusion (sdiff_subset : C \ range f ⊆ C)) :=
  IsOpenEmbedding.inclusion sdiff_subset (hCo.preimage continuous_subtypeVal)

omit [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- The inverse of the inclusion `C \ range f → C` sends a point of `C` off `range f` to itself. -/
private theorem inclusion_sdiff_symm_apply (hCo : IsOpen (C \ range f)) [Nonempty ↥(C \ range f)]
    {c : C} (hc : (c : M) ∉ range f) :
    ((isOpenEmbedding_inclusion_sdiff hCo).toOpenPartialHomeomorph _).symm c =
      ⟨c, c.property, hc⟩ := by
  simpa only [inclusion_right] using
    (isOpenEmbedding_inclusion_sdiff hCo).toOpenPartialHomeomorph_left_inv
      (x := (⟨c, c.property, hc⟩ : ↥(C \ range f)))

/-- The chart of a side of a bicollar at a point `x` off the image of `f`: a chart of `M` at `x`,
followed by a homeomorphism of `ℝⁿ⁺¹` onto the open half-space. -/
private def interiorChart (hCo : IsOpen (C \ range f)) (x : C) (hx : (x : M) ∉ range f) :
    OpenPartialHomeomorph C (EuclideanHalfSpace (n + 1)) :=
  haveI : Nonempty ↥(C \ range f) := ⟨⟨x, x.property, hx⟩⟩
  ((isOpenEmbedding_inclusion_sdiff hCo).toOpenPartialHomeomorph _).symm.trans
    ((hCo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
      ((chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x : M)).trans
        ((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph _)))

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
private theorem interiorChart_spec (hCo : IsOpen (C \ range f)) (x : C)
    (hx : (x : M) ∉ range f) :
    x ∈ (interiorChart (n := n) hCo x hx).source ∧ 0 < (interiorChart (n := n) hCo x hx x).val 0
        := by
  have : Nonempty ↥(C \ range f) := ⟨⟨x, x.property, hx⟩⟩
  have hsymm := inclusion_sdiff_symm_apply hCo hx
  refine ⟨?_, ?_⟩
  · simp only [interiorChart, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source, IsOpenEmbedding.toOpenPartialHomeomorph_apply,
      preimage_univ, inter_univ, univ_inter, mem_inter_iff, mem_preimage, hsymm]
    refine ⟨⟨⟨x, x.property, hx⟩, rfl⟩, mem_chart_source _ _⟩
  · simp only [interiorChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsymm,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    rw [EuclideanHalfSpace.interiorEmbedding_coe_apply_zero]
    exact Real.exp_pos _

open Classical in
/-- The preferred chart of a side of a bicollar: a collar chart on the image of `f`, and an
interior chart elsewhere. -/
private def sideChart (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) (x : C) : OpenPartialHomeomorph C (EuclideanHalfSpace (n + 1)) :=
  if h : (x : M) ∈ range f then collarChart hC hb h.choose else interiorChart hCo x h

private theorem sideChart_spec (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) (x : C) :
    x ∈ (sideChart (n := n) hb hC hCo x).source ∧
      ((sideChart (n := n) hb hC hCo x x).val 0 = 0 ↔ (x : M) ∈ range f) := by
  by_cases h : (x : M) ∈ range f
  · rw [sideChart, dite_eq_left h]
    exact (collarChart_spec hb hC _ h.choose_spec.symm).imp_right fun h0 => iff_of_true h0 h
  · rw [sideChart, dite_eq_right h]
    exact (interiorChart_spec hCo x h).imp_right fun h0 => iff_of_false h0.ne' h

/-- A side `C` of a bicollar `b` of `f : N → M` — a set meeting the bicollar exactly in its
nonnegative half and open away from the image of `f` — is charted on the Euclidean half-space
`EuclideanHalfSpace (n + 1)`. The image of `f` is its manifold boundary
(`TauCeti.IsBicollar.boundary_sideChartedSpace`). -/
@[instance_reducible]
def sideChartedSpace (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) : ChartedSpace (EuclideanHalfSpace (n + 1)) C where
  atlas := range (sideChart hb hC hCo)
  chartAt := sideChart hb hC hCo
  mem_chart_source x := (sideChart_spec hb hC hCo x).1
  chart_mem_atlas x := mem_range_self x

/-- The manifold boundary of a side of a bicollar of `f` is the image of `f`. -/
theorem boundary_sideChartedSpace (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    (𝓡∂ (n + 1)).boundary C = Subtype.val ⁻¹' range f := by
  let := hb.sideChartedSpace (n := n) hC hCo
  ext x
  simp only [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint, extChartAt_coe,
    Function.comp_apply, frontier_range_modelWithCornersEuclideanHalfSpace,
    modelWithCornersEuclideanHalfSpace_apply, mem_ofPred_eq, mem_preimage, eq_comm (a := (0 : ℝ))]
  exact (sideChart_spec hb hC hCo x).2

/-- The manifold interior of a side of a bicollar of `f` is the part of the side off the image
of `f`. -/
theorem interior_sideChartedSpace (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    (𝓡∂ (n + 1)).interior C = Subtype.val ⁻¹' (range f)ᶜ := by
  let := hb.sideChartedSpace (n := n) hC hCo
  rw [← ModelWithCorners.compl_boundary, hb.boundary_sideChartedSpace hC hCo, preimage_compl]

/-! ### Smoothness of the side -/

section Smooth

omit [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] in
private theorem collarChart_apply_collarPiece (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y : N) (q : N × EuclideanHalfSpace 1) :
    collarChart (n := n) hC hb y (collarPiece hC q) =
      EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n
        (chartAt (EuclideanSpace ℝ (Fin n)) y q.1, q.2) := by
  have : Nonempty (N × EuclideanHalfSpace 1) := ⟨(y, 0)⟩
  simp only [collarChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply,
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv, OpenPartialHomeomorph.prod_apply,
    OpenPartialHomeomorph.refl_apply, id_eq, Homeomorph.toOpenPartialHomeomorph_apply,
    Diffeomorph.coe_toHomeomorph]

omit [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] in
private theorem collarChart_symm_apply (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (y : N) (z : EuclideanHalfSpace (n + 1)) :
    (collarChart (n := n) hC hb y).symm z = collarPiece hC
      ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm
          ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1,
        ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).2) := by
  simp [collarChart]

omit [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] in
private theorem mem_collarChart_target (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    (y : N) {z : EuclideanHalfSpace (n + 1)} (hz : z ∈ (collarChart (n := n) hC hb y).target) :
    ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1 ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) y).target := by
  simpa [collarChart] using hz

omit [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] in
private theorem exists_of_mem_collarChart_source (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y : N) {c : C}
    (hc : c ∈ (collarChart (n := n) hC hb y).source) :
    ∃ q, collarPiece hC q = c ∧ q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source := by
  simp only [collarChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target, mem_inter_iff, mem_preimage,
    OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source, mem_prod] at hc
  obtain ⟨⟨q, rfl⟩, ⟨hq, -⟩, -⟩ := hc
  have : Nonempty (N × EuclideanHalfSpace 1) := ⟨q⟩
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hq
  exact ⟨q, rfl, hq⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
private theorem interiorChart_apply (hCo : IsOpen (C \ range f)) (x : C) (hx : (x : M) ∉ range f)
    {c : C} (hc : (c : M) ∉ range f) :
    interiorChart (n := n) hCo x hx c = EuclideanHalfSpace.interiorEmbedding n
      (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x : M) c) := by
  have : Nonempty ↥(C \ range f) := ⟨⟨x, x.property, hx⟩⟩
  have hsymm := inclusion_sdiff_symm_apply hCo hc
  simp only [interiorChart, OpenPartialHomeomorph.coe_trans, Function.comp_apply, hsymm,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
private theorem mem_interiorChart_source (hCo : IsOpen (C \ range f)) (x : C)
    (hx : (x : M) ∉ range f) {c : C} (hc : c ∈ (interiorChart (n := n) hCo x hx).source) :
    (c : M) ∉ range f ∧ (c : M) ∈ (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x : M)).source := by
  have : Nonempty ↥(C \ range f) := ⟨⟨x, x.property, hx⟩⟩
  simp only [interiorChart, OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    mem_inter_iff, mem_preimage] at hc
  obtain ⟨⟨c', rfl⟩, hc'⟩ := hc
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] at hc'
  exact ⟨c'.property.2, hc'.2.1⟩

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
private theorem mem_interiorChart_target (hCo : IsOpen (C \ range f)) (x : C)
    (hx : (x : M) ∉ range f) {z : EuclideanHalfSpace (n + 1)}
    (hz : z ∈ (interiorChart (n := n) hCo x hx).target) :
    0 < z.val 0 ∧
      ((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph _).symm z ∈
        (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x : M)).target ∧
      ((interiorChart (n := n) hCo x hx).symm z : M) =
        (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x : M)).symm
          (((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
            _).symm z) := by
  have : Nonempty ↥(C \ range f) := ⟨⟨x, x.property, hx⟩⟩
  simp only [interiorChart, OpenPartialHomeomorph.trans_target, OpenPartialHomeomorph.symm_target,
    OpenPartialHomeomorph.coe_trans_symm, IsOpenEmbedding.toOpenPartialHomeomorph_target,
    mem_inter_iff, mem_preimage] at hz
  obtain ⟨⟨⟨⟨v, rfl⟩, hv⟩, hm⟩, -⟩ := hz
  refine ⟨by rw [EuclideanHalfSpace.interiorEmbedding_coe_apply_zero]; exact Real.exp_pos _, hv,
    ?_⟩
  -- The inclusion `C \ range f → C` followed by the coercion to `M` is the coercion.
  simp only [interiorChart, OpenPartialHomeomorph.coe_trans_symm,
    OpenPartialHomeomorph.symm_symm, IsOpenEmbedding.toOpenPartialHomeomorph_apply,
    Function.comp_apply, coe_inclusion]
  exact hCo.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph_right_inv _ hm

variable {k : WithTop ℕ∞} {E' H' P : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P]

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
coordinates. -/
private theorem contMDiffAt_collarChart_symm_coe [IsManifold (𝓡 n) k N]
    (hbd : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k b) (y : N)
    {z : EuclideanHalfSpace (n + 1)}
    (hz : ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1 ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) y).target) :
    ContMDiffAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (fun z ↦ b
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

/-- In an interior chart, the point of `M` depends smoothly on the chart coordinates. -/
private theorem contMDiffAt_interiorChart_symm_coe [IsManifold (𝓡 (n + 1)) k M] (x : M)
    {z : EuclideanHalfSpace (n + 1)}
    (hz : 0 < z.val 0)
    (hz' : ((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
      _).symm z ∈ (chartAt (EuclideanSpace ℝ (Fin (n + 1))) x).target) :
    ContMDiffAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (fun z ↦
      (chartAt (EuclideanSpace ℝ (Fin (n + 1))) x).symm
        (((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
          _).symm z)) z :=
  (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hz').comp z
    ((EuclideanHalfSpace.contMDiffOn_interiorEmbedding_symm n).contMDiffAt
      ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hz))

/-- Reading a smooth family of points of `N × [0, ∞)` in a collar chart is smooth. -/
private theorem contMDiffAt_collarDiffeomorph_chartAt [IsManifold (𝓡 n) k N] (y : N)
    {g : P → N × EuclideanHalfSpace 1} {z : P}
    (hg : ContMDiffAt I' ((𝓡 n).prod (𝓡∂ 1)) k g z)
    (hgz : (g z).1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source) :
    ContMDiffAt I' (𝓡∂ (n + 1)) k (fun z ↦ EuclideanHalfSpace.collarDiffeomorph
      (k := ⊤) n (chartAt (EuclideanSpace ℝ (Fin n)) y (g z).1, (g z).2)) z :=
  ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).contMDiff.of_le le_top).contMDiffAt.comp z
    (((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y) hgz).comp z
      (contMDiffAt_fst.comp z hg)).prodMk (contMDiffAt_snd.comp z hg))

/-- Reading a smooth family of points of `M` in an interior chart is smooth. -/
private theorem contMDiffAt_interiorEmbedding_chartAt [IsManifold (𝓡 (n + 1)) k M] (x : M)
    {σ : P → M} {z : P} (hσ : ContMDiffAt I' (𝓡 (n + 1)) k σ z)
    (hσz : σ z ∈ (chartAt (EuclideanSpace ℝ (Fin (n + 1))) x).source) :
    ContMDiffAt I' (𝓡∂ (n + 1)) k (fun z ↦ EuclideanHalfSpace.interiorEmbedding n
      (chartAt (EuclideanSpace ℝ (Fin (n + 1))) x (σ z))) z :=
  (EuclideanHalfSpace.contMDiff_interiorEmbedding n).contMDiffAt.comp z
    ((contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas x) hσz).comp z hσ)

omit [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] in
/-- A point of a collar chart's target read in a second collar chart. -/
private theorem collarChart_symm_mem_collarChart_source (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (y y' : N) {z : EuclideanHalfSpace (n + 1)}
    (hz : (collarChart (n := n) hC hb y).symm z ∈ (collarChart (n := n) hC hb y').source) :
    (chartAt (EuclideanSpace ℝ (Fin n)) y).symm
        ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm z).1 ∈
      (chartAt (EuclideanSpace ℝ (Fin n)) y').source := by
  obtain ⟨q, hq, hq'⟩ := exists_of_mem_collarChart_source (n := n) hb hC y' hz
  rw [collarChart_symm_apply] at hq
  rwa [(isOpenEmbedding_collarPiece hb hC).injective hq] at hq'

omit [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] in
/-- Transitions between two collar charts are smooth. -/
private theorem contMDiffOn_collarChart_symm_trans_collarChart [IsManifold (𝓡 n) k N]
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
    (contMDiffAt_collarChart_symm_pair y (mem_collarChart_target hb hC y hzt))
    (collarChart_symm_mem_collarChart_source hb hC y y' hzs)).contMDiffWithinAt

/-- Transitions from a collar chart to an interior chart are smooth. -/
private theorem contMDiffOn_collarChart_symm_trans_interiorChart [IsManifold (𝓡 (n + 1)) k M]
    [IsManifold (𝓡 n) k N] (hb : IsBicollar f b)
    (hbd : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) (y : N) (x : C)
    (hx : (x : M) ∉ range f) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((collarChart (n := n) hC hb y).symm ≫ₕ interiorChart (n := n) hCo x hx)
      ((collarChart (n := n) hC hb y).symm ≫ₕ interiorChart (n := n) hCo x hx).source := by
  have hF : ∀ w ∈ ((collarChart (n := n) hC hb y).symm ≫ₕ interiorChart (n := n) hCo x hx).source,
      ((collarChart (n := n) hC hb y).symm ≫ₕ interiorChart (n := n) hCo x hx) w =
        EuclideanHalfSpace.interiorEmbedding n (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x : M)
          (b ((chartAt (EuclideanSpace ℝ (Fin n)) y).symm
            ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).1,
            ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).symm w).2.val 0))) := by
    intro w hw
    replace hw := (mem_target_and_mem_source_of_mem_symm_trans_source hw).2
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      interiorChart_apply hCo x hx (mem_interiorChart_source hCo x hx hw).1,
      collarChart_symm_apply, coe_collarPiece]
  refine ContMDiffOn.congr ?_ hF
  intro z hz
  obtain ⟨hzt, hzs⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hz
  have hzs' := (mem_interiorChart_source hCo x hx hzs).2
  rw [collarChart_symm_apply, coe_collarPiece] at hzs'
  exact (contMDiffAt_interiorEmbedding_chartAt (x : M)
    (contMDiffAt_collarChart_symm_coe hbd y (mem_collarChart_target hb hC y hzt))
    hzs').contMDiffWithinAt

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] in
/-- Transitions between two interior charts are smooth. -/
private theorem contMDiffOn_interiorChart_symm_trans_interiorChart [IsManifold (𝓡 (n + 1)) k M]
    (hCo : IsOpen (C \ range f)) (x : C) (hx : (x : M) ∉ range f) (x' : C)
    (hx' : (x' : M) ∉ range f) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((interiorChart (n := n) hCo x hx).symm ≫ₕ interiorChart (n := n) hCo x' hx')
      ((interiorChart (n := n) hCo x hx).symm ≫ₕ interiorChart (n := n) hCo x' hx').source := by
  have hF : ∀ w ∈ ((interiorChart (n := n) hCo x hx).symm ≫ₕ
      interiorChart (n := n) hCo x' hx').source,
      ((interiorChart (n := n) hCo x hx).symm ≫ₕ interiorChart (n := n) hCo x' hx') w =
        EuclideanHalfSpace.interiorEmbedding n (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x' : M)
          ((chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x : M)).symm
            (((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
              _).symm w))) := by
    intro w hw
    obtain ⟨hwt, hw⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hw
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      interiorChart_apply hCo x' hx' (mem_interiorChart_source hCo x' hx' hw).1,
      (mem_interiorChart_target hCo x hx hwt).2.2]
  refine ContMDiffOn.congr ?_ hF
  intro z hz
  obtain ⟨hzt, hzs⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hz
  obtain ⟨hz0, hzt', hzeq⟩ := mem_interiorChart_target hCo x hx hzt
  have hzs' := (mem_interiorChart_source hCo x' hx' hzs).2
  rw [hzeq] at hzs'
  exact (contMDiffAt_interiorEmbedding_chartAt (x' : M)
    (contMDiffAt_interiorChart_symm_coe (x : M) hz0 hzt') hzs').contMDiffWithinAt

/-- A point in the source of a transition from an interior chart to a collar chart is a point of
the collar at positive depth. -/
private theorem exists_collarPiece_eq_interiorChart_symm (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) (x : C)
    (hx : (x : M) ∉ range f) (y : N) {w : EuclideanHalfSpace (n + 1)}
    (hw : w ∈ ((interiorChart (n := n) hCo x hx).symm ≫ₕ collarChart (n := n) hC hb y).source) :
    ∃ q, collarPiece hC q = (interiorChart (n := n) hCo x hx).symm w ∧
      q.1 ∈ (chartAt (EuclideanSpace ℝ (Fin n)) y).source ∧ 0 < q.2.val 0 ∧
      (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x : M)).symm
          (((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
            _).symm w) = b (q.1, q.2.val 0) := by
  obtain ⟨hwt, hws⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hw
  obtain ⟨q, hq, hq1⟩ := exists_of_mem_collarChart_source (n := n) hb hC y hws
  refine ⟨q, hq, hq1, lt_of_le_of_ne q.2.property fun h ↦ ?_,
    (mem_interiorChart_target hCo x hx hwt).2.2.symm.trans (by rw [← hq, coe_collarPiece])⟩
  -- Interior charts avoid the image of `f`, which is the collar at depth zero.
  refine (mem_interiorChart_source hCo x hx
    ((interiorChart (n := n) hCo x hx).map_target hwt)).1 ⟨q.1, ?_⟩
  rw [← hq, coe_collarPiece, ← h, hb.apply_zero]

open Function in
/-- Transitions from an interior chart to a collar chart are smooth. -/
private theorem contMDiffOn_interiorChart_symm_trans_collarChart [IsManifold (𝓡 (n + 1)) k M]
    [IsManifold (𝓡 n) k N] (hb : IsBicollar f b)
    (hbd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) (x : C)
    (hx : (x : M) ∉ range f) (y : N) :
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((interiorChart (n := n) hCo x hx).symm ≫ₕ collarChart (n := n) hC hb y)
      ((interiorChart (n := n) hCo x hx).symm ≫ₕ collarChart (n := n) hC hb y).source := by
  have : Nonempty (N × ℝ) := ⟨(y, 0)⟩
  have hbinv (q : N × ℝ) : invFunOn b univ (b q) = q :=
    hb.isOpenEmbedding.injective.injOn.leftInvOn_invFunOn (mem_univ q)
  -- The point of `M` with interior-chart coordinates `w`.
  let σ : EuclideanHalfSpace (n + 1) → M := fun w ↦
    (chartAt (EuclideanSpace ℝ (Fin (n + 1))) (x : M)).symm
      (((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph _).symm w)
  have hF : ∀ w ∈ ((interiorChart (n := n) hCo x hx).symm ≫ₕ
      collarChart (n := n) hC hb y).source,
      ((interiorChart (n := n) hCo x hx).symm ≫ₕ collarChart (n := n) hC hb y) w =
        EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n
          (chartAt (EuclideanSpace ℝ (Fin n)) y (invFunOn b univ (σ w)).1,
            EuclideanHalfSpace.normalRay (invFunOn b univ (σ w)).2) := by
    intro w hw
    obtain ⟨q, hq, -, -, hσ⟩ := exists_collarPiece_eq_interiorChart_symm hb hC hCo x hx y hw
    -- Only folds the local `let σ`: the hypothesis is `σ _ = _` with `σ` unfolded.
    replace hσ : σ w = b (q.1, q.2.val 0) := hσ
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hq, collarChart_apply_collarPiece,
      hσ, hbinv, EuclideanHalfSpace.normalRay_normalCoord]
  refine ContMDiffOn.congr ?_ hF
  intro z hz
  obtain ⟨q, -, hq1, hq2, hσz⟩ := exists_collarPiece_eq_interiorChart_symm hb hC hCo x hx y hz
  -- Only folds the local `let σ`: the hypothesis is `σ _ = _` with `σ` unfolded.
  replace hσz : σ z = b (q.1, q.2.val 0) := hσz
  obtain ⟨hzt, -⟩ := mem_target_and_mem_source_of_mem_symm_trans_source hz
  obtain ⟨hz0, hzt', -⟩ := mem_interiorChart_target hCo x hx hzt
  have hB : ContMDiffAt (𝓡∂ (n + 1)) ((𝓡 n).prod 𝓘(ℝ)) k (fun w ↦ invFunOn b univ (σ w)) z := by
    refine ContMDiffAt.comp z ((IsLocalDiffeomorphOn.contMDiffOn_invFunOn
      (hbd.isLocalDiffeomorphOn univ) isOpen_univ
      hb.isOpenEmbedding.injective.injOn).contMDiffAt ?_)
      (contMDiffAt_interiorChart_symm_coe (x : M) hz0 hzt')
    rw [image_univ]
    exact hb.isOpenEmbedding.isOpen_range.mem_nhds ⟨_, hσz.symm⟩
  refine (contMDiffAt_collarDiffeomorph_chartAt y (g := fun w ↦
    ((invFunOn b univ (σ w)).1, EuclideanHalfSpace.normalRay (invFunOn b univ (σ w)).2))
    ((contMDiffAt_fst.comp z hB).prodMk ?_) (by simpa [hσz, hbinv] using hq1)).contMDiffWithinAt
  refine (EuclideanHalfSpace.contMDiffOn_normalRay.contMDiffAt (Ici_mem_nhds ?_)).comp z
    (contMDiffAt_snd.comp z hB)
  simpa [hσz, hbinv] using hq2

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
  let := hb.sideChartedSpace (n := n) hC hCo
  have key (x x' : C) : ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      ((sideChart (n := n) hb hC hCo x).symm ≫ₕ sideChart (n := n) hb hC hCo x')
      ((sideChart (n := n) hb hC hCo x).symm ≫ₕ sideChart (n := n) hb hC hCo x').source := by
    unfold sideChart
    split_ifs
    · exact contMDiffOn_collarChart_symm_trans_collarChart hb hC _ _
    · exact contMDiffOn_collarChart_symm_trans_interiorChart hb hbd.contMDiff hC hCo _ _ _
    · exact contMDiffOn_interiorChart_symm_trans_collarChart hb hbd hC hCo _ _ _
    · exact contMDiffOn_interiorChart_symm_trans_interiorChart hCo _ _ _ _
  refine { compatible := ?_ }
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  have hsymm : ((sideChart (n := n) hb hC hCo x).symm ≫ₕ sideChart (n := n) hb hC hCo x').symm =
      (sideChart (n := n) hb hC hCo x').symm ≫ₕ sideChart hb hC hCo x := by
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
  have hrefl : OpenPartialHomeomorph.refl (EuclideanHalfSpace (n + 1)) ∈
      IsManifold.maximalAtlas (𝓡∂ (n + 1)) k (EuclideanHalfSpace (n + 1)) :=
    (contDiffGroupoid k (𝓡∂ (n + 1))).id_mem_maximalAtlas
  simpa using symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn hrefl hrefl (key x x')
    (by rw [← OpenPartialHomeomorph.symm_source, hsymm]; exact key x' x)

/-- The inclusion of a side of a smooth bicollar into the ambient manifold is `C^k`, for the
manifold structure of `TauCeti.IsBicollar.isManifold_sideChartedSpace`. -/
theorem contMDiff_subtypeVal_sideChartedSpace [IsManifold (𝓡 (n + 1)) k M]
    [IsManifold (𝓡 n) k N] (hb : IsBicollar f b)
    (hbd : ContMDiff ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (Subtype.val : C → M) := by
  let := hb.sideChartedSpace (n := n) hC hCo
  intro c
  have hc := (sideChart (n := n) hb hC hCo c).map_source (sideChart_spec hb hC hCo c).1
  have key : ContMDiffAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      (fun z ↦ ((sideChart (n := n) hb hC hCo c).symm z : M)) (sideChart hb hC hCo c c) := by
    revert hc
    unfold sideChart
    split_ifs
    · intro hc
      refine (contMDiffAt_collarChart_symm_coe hbd _
        (mem_collarChart_target hb hC _ hc)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ ?_)
      simp only [collarChart_symm_apply, coe_collarPiece]
    · intro hc
      obtain ⟨hz0, hzt, -⟩ := mem_interiorChart_target hCo c _ hc
      refine (contMDiffAt_interiorChart_symm_coe (c : M) hz0 hzt).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((OpenPartialHomeomorph.open_target _).mem_nhds hc)
          fun z hz ↦ ?_)
      exact (mem_interiorChart_target hCo c _ hz).2.2
  rw [contMDiffAt_iff_source]
  exact key.comp_contMDiffWithinAt_of_eq ((𝓡∂ (n + 1)).contMDiffOn_symm _ (mem_range_self _))
    ((𝓡∂ (n + 1)).left_inv _)

open Function in
/-- A map into the side that is smooth as a map into `M` is smooth in a collar chart about a point
of the image of `f`. -/
private theorem contMDiffAt_collarChart_comp [IsManifold (𝓡 n) k N] (hb : IsBicollar f b)
    (hbd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k b) (hC : b ⁻¹' C = univ ×ˢ Ici 0)
    {g : P → C} {p : P} (hg : ContinuousAt g p)
    (hgM : ContMDiffAt I' (𝓡 (n + 1)) k (Subtype.val ∘ g) p) {y : N} (hy : f y = g p) :
    ContMDiffAt I' (𝓡∂ (n + 1)) k (fun q ↦ collarChart (n := n) hC hb y (g q)) p := by
  have : Nonempty (N × ℝ) := ⟨(y, 0)⟩
  have hbinv (q : N × ℝ) : invFunOn b univ (b q) = q :=
    hb.isOpenEmbedding.injective.injOn.leftInvOn_invFunOn (mem_univ q)
  have hyb : b (y, 0) = (g p : M) := (hb.apply_zero y).trans hy
  -- Near `p`, the map `g` takes values in the collar piece.
  have hev : ∀ᶠ q in 𝓝 p, ∃ r, collarPiece hC r = g q :=
    hg.preimage_mem_nhds ((isOpenEmbedding_collarPiece hb hC).isOpen_range.mem_nhds
      ⟨(y, 0), Subtype.ext (by
        rw [coe_collarPiece, EuclideanHalfSpace.val_zero_apply, hyb])⟩)
  have hB : ContMDiffAt I' ((𝓡 n).prod 𝓘(ℝ)) k (fun q ↦ invFunOn b univ (g q : M)) p := by
    refine ContMDiffAt.comp p ((IsLocalDiffeomorphOn.contMDiffOn_invFunOn
      (hbd.isLocalDiffeomorphOn univ) isOpen_univ
      hb.isOpenEmbedding.injective.injOn).contMDiffAt ?_) hgM
    rw [image_univ]
    exact hb.isOpenEmbedding.isOpen_range.mem_nhds ⟨_, hyb⟩
  have hray : ContMDiffAt I' (𝓡∂ 1) k
      (fun q ↦ EuclideanHalfSpace.normalRay (invFunOn b univ (g q : M)).2) p := by
    refine (ContMDiffWithinAt.comp p (EuclideanHalfSpace.contMDiffOn_normalRay _ ?_)
      (contMDiffAt_snd.comp p hB).contMDiffWithinAt fun q hq ↦ ?_).contMDiffAt hev
    · simp [← hyb, hbinv]
    · obtain ⟨r, hr⟩ := hq
      simpa [← hr, coe_collarPiece, hbinv] using r.2.property
  refine (contMDiffAt_collarDiffeomorph_chartAt y
    ((contMDiffAt_fst.comp p hB).prodMk hray) ?_).congr_of_eventuallyEq (hev.mono ?_)
  · simp [← hyb, hbinv]
  · rintro q ⟨r, hr⟩
    simp only [← hr, collarChart_apply_collarPiece, coe_collarPiece, hbinv, Function.comp_apply,
      EuclideanHalfSpace.normalRay_normalCoord]

/-- **Smoothness into a side is smoothness into the ambient manifold, at a point.** If the bicollar
is a `C^k` local diffeomorphism of `C^k` manifolds, a map `g` into the side, from any manifold, is
`C^k` at a point if and only if its composite with the inclusion into `M` is. -/
theorem contMDiffAt_iff_comp_subtypeVal_sideChartedSpace [IsManifold (𝓡 (n + 1)) k M]
    [IsManifold (𝓡 n) k N] (hb : IsBicollar f b)
    (hbd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) {g : P → C} {p : P} :
    letI := hb.sideChartedSpace (n := n) hC hCo
    ContMDiffAt I' (𝓡∂ (n + 1)) k g p ↔ ContMDiffAt I' (𝓡 (n + 1)) k (Subtype.val ∘ g) p := by
  let := hb.sideChartedSpace (n := n) hC hCo
  refine ⟨fun h ↦ (hb.contMDiff_subtypeVal_sideChartedSpace hbd.contMDiff hC hCo).contMDiffAt.comp
    p h, fun h ↦ ?_⟩
  have hg : ContinuousAt g p := IsInducing.subtypeVal.continuousAt_iff.2 h.continuousAt
  rw [contMDiffAt_iff_target]
  refine ⟨hg, ?_⟩
  -- By definition, the extended preferred side chart postcomposes `sideChart` with the model.
  change ContMDiffAt I' 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) k
    (fun q ↦ (𝓡∂ (n + 1)) (sideChart hb hC hCo (g p) (g q))) p
  refine (𝓡∂ (n + 1)).contMDiff.contMDiffAt.comp p ?_
  unfold sideChart
  split_ifs with hp
  · exact contMDiffAt_collarChart_comp hb hbd hC hg h hp.choose_spec
  · have hev : ∀ᶠ q in 𝓝 p, (g q : M) ∉ range f := by
      filter_upwards [hg.preimage_mem_nhds ((hCo.preimage continuous_subtypeVal).mem_nhds
        ⟨(g p).property, hp⟩)] with q hq using hq.2
    exact (contMDiffAt_interiorEmbedding_chartAt (g p : M) h (mem_chart_source _ _)
      ).congr_of_eventuallyEq (hev.mono fun q hq ↦ interiorChart_apply hCo _ hp hq)

/-- **Smoothness into a side is smoothness into the ambient manifold.** If the bicollar is a `C^k`
local diffeomorphism of `C^k` manifolds, a map `g` into the side, from any manifold, is `C^k` if
and only if its composite with the inclusion into `M` is. -/
theorem contMDiff_iff_comp_subtypeVal_sideChartedSpace [IsManifold (𝓡 (n + 1)) k M]
    [IsManifold (𝓡 n) k N] (hb : IsBicollar f b)
    (hbd : IsLocalDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) k b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) {g : P → C} :
    letI := hb.sideChartedSpace (n := n) hC hCo
    ContMDiff I' (𝓡∂ (n + 1)) k g ↔ ContMDiff I' (𝓡 (n + 1)) k (Subtype.val ∘ g) :=
  forall_congr' fun _ ↦ hb.contMDiffAt_iff_comp_subtypeVal_sideChartedSpace hbd hC hCo

/-- If `N` is a `C^k` manifold, then `f` is `C^k` as a map into a side with its side
charts. -/
theorem contMDiff_codRestrict_zero [IsManifold (𝓡 n) k N] (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    ContMDiff (𝓡 n) (𝓡∂ (n + 1)) k (Set.codRestrict f C fun y => by
      have hy : (y, 0) ∈ b ⁻¹' C := by rw [hC]; exact ⟨mem_univ _, le_rfl⟩
      rwa [mem_preimage, hb.apply_zero] at hy) := by
  let := hb.sideChartedSpace (n := n) hC hCo
  let zero : N → C := Set.codRestrict f C fun y => by
    have hy : (y, 0) ∈ b ⁻¹' C := by rw [hC]; exact ⟨mem_univ _, le_rfl⟩
    rwa [mem_preimage, hb.apply_zero] at hy
  intro y
  -- The local `zero` is definitionally the codomain restriction in the theorem statement.
  change ContMDiffAt (𝓡 n) (𝓡∂ (n + 1)) k zero y
  rw [contMDiffAt_iff_target]
  refine ⟨(hb.continuous.subtype_mk _).continuousAt, ?_⟩
  have hzero (z : N) : zero z = collarPiece hC (z, 0) := by
    apply Subtype.ext
    -- On ambient points, both sides are the bicollar at zero normal coordinate.
    change f z = b (z, (0 : EuclideanHalfSpace 1).val 0)
    rw [EuclideanHalfSpace.val_zero_apply, hb.apply_zero]
  -- By definition, the extended preferred side chart postcomposes `sideChart` with the model.
  change ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) k
    (fun z => (𝓡∂ (n + 1)) (sideChart hb hC hCo (zero y) (zero z))) y
  unfold sideChart
  split_ifs with h
  · have hy : h.choose = y := hb.injective h.choose_spec
    rw [hy]
    simp_rw [hzero, collarChart_apply_collarPiece]
    have hchart : ContMDiffAt (𝓡 n) (𝓡 n) k
        (chartAt (EuclideanSpace ℝ (Fin n)) y) y :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas y)
        (mem_chart_source _ _)
    exact (((𝓡∂ (n + 1)).contMDiff.comp
      ((EuclideanHalfSpace.collarDiffeomorph (k := ⊤) n).contMDiff.of_le le_top)).contMDiffAt.comp
      y (hchart.prodMk contMDiffAt_const))
  · exact (h ⟨y, rfl⟩).elim

/-- A point of the intrinsic boundary of the side lies in the image of `f`. -/
private theorem coe_mem_range_of_boundary (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    ∀ x : (𝓡∂ (n + 1)).boundary C, (x : M) ∈ range f := by
  let := hb.sideChartedSpace (n := n) hC hCo
  exact fun x ↦ (hb.boundary_sideChartedSpace hC hCo).subset x.property

/-- The inverse of the embedding `f` on its image, as a map on the boundary of the side. -/
private def sideBoundaryInv (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    (𝓡∂ (n + 1)).boundary C → N :=
  letI := hb.sideChartedSpace (n := n) hC hCo
  fun x ↦ hb.isEmbedding.toHomeomorph.symm ⟨(x : M), coe_mem_range_of_boundary hb hC hCo x⟩

private theorem apply_sideBoundaryInv (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    ∀ x : (𝓡∂ (n + 1)).boundary C, f (sideBoundaryInv hb hC hCo x) = (x : M) := by
  let := hb.sideChartedSpace (n := n) hC hCo
  exact fun x ↦ congrArg Subtype.val (hb.isEmbedding.toHomeomorph.apply_symm_apply
    ⟨(x : M), coe_mem_range_of_boundary hb hC hCo x⟩)

/-- In the preferred boundary chart, the forward side-boundary map is the identity on `N`
chart coordinates. -/
private theorem extChartAt_sideBoundaryInv_eq
    (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    ∀ (x : (𝓡∂ (n + 1)).boundary C) {y : N}, f y = (x : M) →
      (extChartAt (𝓡 n) y ∘ sideBoundaryInv hb hC hCo) =ᶠ[𝓝 x] extChartAt (𝓡 n) x := by
  let := hb.sideChartedSpace (n := n) hC hCo
  intro x y hy
  have hn : (chartAt (EuclideanSpace ℝ (Fin n)) x).source ∈ 𝓝 x :=
    (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ _)
  filter_upwards [hn] with z hz
  have hside : sideChart (n := n) hb hC hCo (x : C) = collarChart hC hb y := by
    rw [sideChart, dite_eq_left ⟨y, hy⟩,
      show (⟨y, hy⟩ : ∃ y, f y = (x : M)).choose = y from
        hb.injective ((⟨y, hy⟩ : ∃ y, f y = (x : M)).choose_spec.trans hy.symm)]
  rw [TauCeti.boundaryChartedSpace_chartAt_source] at hz
  -- The preferred side chart is `sideChart` by definition.
  change (z : C) ∈ (sideChart (n := n) hb hC hCo (x : C)).source at hz
  rw [hside] at hz
  obtain ⟨q, hq, -⟩ := exists_of_mem_collarChart_source hb hC y hz
  have hq0 : q.2.val 0 = 0 := by
    have hbnd := (ModelWithCorners.mem_boundary_euclideanHalfSpace_iff hz).mp z.property
    rwa [← hq, collarChart_apply_collarPiece,
      EuclideanHalfSpace.collarDiffeomorph_apply_zero] at hbnd
  have hqp : q = (q.1, 0) :=
    Prod.ext rfl (by
      rw [← EuclideanHalfSpace.normalRay_normalCoord q.2, hq0, EuclideanHalfSpace.normalRay_zero])
  rw [hqp] at hq
  have hfq : f q.1 = (z : M) := by
    rw [← collarPiece_apply_zero hb hC q.1]
    exact congrArg Subtype.val hq
  have hinv : sideBoundaryInv hb hC hCo z = q.1 :=
    hb.injective ((apply_sideBoundaryInv hb hC hCo z).trans hfq.symm)
  simp only [Function.comp_apply, hinv,
    extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans,
    ModelWithCorners.toPartialEquiv_coe, OpenPartialHomeomorph.coe_toPartialEquiv,
    modelWithCornersSelf_coe, Function.id_comp, TauCeti.boundaryChartedSpace_chartAt_apply]
  -- The preferred side chart is `sideChart` by definition.
  change (chartAt (EuclideanSpace ℝ (Fin n)) y) q.1 =
    id (EuclideanHalfSpace.boundaryProj n ((sideChart (n := n) hb hC hCo (x : C)) z))
  rw [hside, ← hq, collarChart_apply_collarPiece]
  ext i
  simp

/-- The inverse of `f` on the boundary of the side is smooth. -/
private theorem contMDiff_sideBoundaryInv
    (hb : IsBicollar f b) (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    ContMDiff (𝓡 n) (𝓡 n) k (sideBoundaryInv (n := n) hb hC hCo) := by
  let := hb.sideChartedSpace (n := n) hC hCo
  intro x
  rw [contMDiffAt_iff_target]
  refine ⟨(hb.isEmbedding.toHomeomorph.symm.continuous.comp
    ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)).continuousAt, ?_⟩
  exact (contMDiffAt_extChartAt (I := 𝓡 n) (n := k) (x := x)).congr_of_eventuallyEq
    (extChartAt_sideBoundaryInv_eq hb hC hCo x (apply_sideBoundaryInv hb hC hCo x))

/-- **The boundary of a side of a bicollar is `C^k`-diffeomorphic to a `C^k` manifold `N`.**
The forward map is the inverse of the embedding `f` on its image; the inverse is `f`. -/
def sideBoundaryDiffeomorph
    [IsManifold (𝓡 n) k N]
    (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    (𝓡∂ (n + 1)).boundary C ≃ₘ^k⟮𝓡 n, 𝓡 n⟯ N := by
  let := hb.sideChartedSpace (n := n) hC hCo
  let hbnd : (𝓡∂ (n + 1)).boundary C = Subtype.val ⁻¹' range f :=
    hb.boundary_sideChartedSpace hC hCo
  let zeroSlice : N → C := Set.codRestrict f C fun y => by
    have hy : (y, 0) ∈ b ⁻¹' C := by rw [hC]; exact ⟨mem_univ _, le_rfl⟩
    rwa [mem_preimage, hb.apply_zero] at hy
  let zeroSliceBoundary (y : N) : (𝓡∂ (n + 1)).boundary C := ⟨zeroSlice y, by
    rw [hbnd]
    exact ⟨y, rfl⟩⟩
  exact
    { toFun := sideBoundaryInv hb hC hCo
      invFun := zeroSliceBoundary
      left_inv := fun x => Subtype.ext (Subtype.ext (apply_sideBoundaryInv hb hC hCo x))
      right_inv := fun y => hb.injective (apply_sideBoundaryInv hb hC hCo (zeroSliceBoundary y))
      contMDiff_toFun := contMDiff_sideBoundaryInv hb hC hCo
      contMDiff_invFun := TauCeti.contMDiff_iff_comp_subtypeVal_boundary.2
        (hb.contMDiff_codRestrict_zero hC hCo) }

/-- The inverse of the side-boundary diffeomorphism is `f`. -/
@[simp]
theorem coe_sideBoundaryDiffeomorph_symm_apply
    [IsManifold (𝓡 n) k N]
    (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) (y : N) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    ((hb.sideBoundaryDiffeomorph (n := n) (k := k) hC hCo).symm y : M) = f y := by
  let := hb.sideChartedSpace (n := n) hC hCo
  -- Both subtype coercions of the zero-slice inverse reduce to its underlying point `f y`.
  rfl

/-- Applying `f` to the forward image of a boundary point gives that point. -/
theorem apply_sideBoundaryDiffeomorph
    [IsManifold (𝓡 n) k N]
    (hb : IsBicollar f b)
    (hC : b ⁻¹' C = univ ×ˢ Ici 0) (hCo : IsOpen (C \ range f)) :
    letI := hb.sideChartedSpace (n := n) hC hCo
    ∀ x : (𝓡∂ (n + 1)).boundary C,
      f (hb.sideBoundaryDiffeomorph (n := n) (k := k) hC hCo x) = (x : M) := by
  let := hb.sideChartedSpace (n := n) hC hCo
  intro x
  rw [← hb.coe_sideBoundaryDiffeomorph_symm_apply (n := n) (k := k) hC hCo]
  exact congrArg (fun y : (𝓡∂ (n + 1)).boundary C => (y : M))
    ((hb.sideBoundaryDiffeomorph (n := n) (k := k) hC hCo).symm_apply_apply x)

end Smooth

end IsBicollar

end TauCeti
