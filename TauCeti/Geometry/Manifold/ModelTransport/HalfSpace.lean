/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Local
import TauCeti.Topology.OpenPartialHomeomorph.Composition

/-!
# Half-space charts for a manifold without boundary

A manifold `M` modelled on `ℝⁿ⁺¹` (`EuclideanSpace ℝ (Fin (n + 1))`, with the model `𝓡 (n + 1)`)
can also be read as a manifold modelled on the closed half-space `EuclideanHalfSpace (n + 1)`,
with the model with corners `𝓡∂ (n + 1)`, all of whose points are interior points. Following each
chart of `M` by `TauCeti.EuclideanHalfSpace.interiorEmbedding n`, the diffeomorphism of `ℝⁿ⁺¹`
onto the open half-space `{x | 0 < x 0}` that exponentiates the zeroth coordinate, gives a
half-space atlas whose transition maps are those of `M` conjugated by `interiorEmbedding n`.

This lets statements made for manifolds with boundary, which are modelled on the half-space, be
applied to boundaryless manifolds given with charts in `ℝⁿ⁺¹`, and back: closed surfaces are
usually given with charts in the plane, while the theory of compact surfaces, possibly with
boundary, is stated on the half-plane model. The converse construction, from a half-space
manifold with empty boundary to a vector-space atlas, is
`TauCeti.BoundarylessModel.interiorChartedSpace`.

To avoid a second charted-space instance on `M` itself, the half-space atlas lives on the type
synonym `TauCeti.HalfSpaceModel n M`, which carries the topology of `M`; the identity map
`TauCeti.HalfSpaceModel.homeomorph n M` compares the two.

## Main definitions

* `TauCeti.HalfSpaceModel n M`: a copy of `M`, with the topology of `M` and the half-space atlas.
* `TauCeti.HalfSpaceModel.chart`: a chart of `M` followed by `interiorEmbedding n`.
* `TauCeti.HalfSpaceModel.diffeomorph n M k`: the identity of `M` as a `C^k` diffeomorphism
  from the `ℝⁿ⁺¹` atlas to the half-space atlas.

## Main results

* `TauCeti.HalfSpaceModel.instIsManifold`: the half-space atlas of a `C^k` manifold is `C^k`.
* `TauCeti.HalfSpaceModel.instBoundarylessManifold`: every point of the half-space model is an
  interior point, so its boundary `(𝓡∂ (n + 1)).boundary (HalfSpaceModel n M)` is empty
  (`ModelWithCorners.Boundaryless.boundary_eq_empty`).
* `TauCeti.HalfSpaceModel.contMDiff_homeomorph_comp_comp_homeomorph_symm_iff`: a map between two
  such manifolds is `C^k` for the half-space atlases exactly when it is `C^k` for the original
  ones.

Through `Diffeomorph.diffCongr`, the diffeomorphism `TauCeti.HalfSpaceModel.diffeomorph n M k`
identifies the self-diffeomorphism groups `TauCeti.Diff (𝓡 (n + 1)) M k` and
`TauCeti.Diff (𝓡∂ (n + 1)) (HalfSpaceModel n M) k`, compatibly with the underlying homeomorphisms
(`Diffeomorph.toHomeomorph_diffCongr`); for compact `M`, `Diffeomorph.diffCongrContinuousMulEquiv`
makes this identification a homeomorphism for the weak Whitney topologies.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, second edition, Springer GTM 218 (2013),
  Chapter 1, section Manifolds with Boundary.
-/

public noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Topology

namespace TauCeti

/-- A copy of a manifold `M` modelled on `ℝⁿ⁺¹`, carrying the topology of `M` and the atlas modelled
on the closed half-space `EuclideanHalfSpace (n + 1)` obtained by following each chart of `M` by
`TauCeti.EuclideanHalfSpace.interiorEmbedding n`. -/
-- The exported carrier and chart equalities require this body under Lean's module system.
@[expose] def HalfSpaceModel (_n : ℕ) (M : Type*) := M

namespace HalfSpaceModel

instance {n : ℕ} {M : Type*} [Nonempty M] : Nonempty (HalfSpaceModel n M) :=
  inferInstanceAs (Nonempty M)

variable (n : ℕ) (M : Type*) [TopologicalSpace M]

/-- The half-space model inherits the topology of the original manifold. -/
instance : TopologicalSpace (HalfSpaceModel n M) := inferInstanceAs (TopologicalSpace M)

instance [T2Space M] : T2Space (HalfSpaceModel n M) := inferInstanceAs (T2Space M)

instance [CompactSpace M] : CompactSpace (HalfSpaceModel n M) := inferInstanceAs (CompactSpace M)

instance [SecondCountableTopology M] : SecondCountableTopology (HalfSpaceModel n M) :=
  inferInstanceAs (SecondCountableTopology M)

instance [PreconnectedSpace M] : PreconnectedSpace (HalfSpaceModel n M) :=
  inferInstanceAs (PreconnectedSpace M)

instance [ConnectedSpace M] : ConnectedSpace (HalfSpaceModel n M) :=
  inferInstanceAs (ConnectedSpace M)

/-- The identity homeomorphism from `M` to its half-space model. -/
def homeomorph : M ≃ₜ HalfSpaceModel n M :=
  Homeomorph.refl M

/-- The identity homeomorphism sends each point to the same point of the half-space model. -/
@[simp]
theorem homeomorph_apply (x : M) : homeomorph n M x = x :=
  (rfl)

/-- The inverse identity homeomorphism sends each point back to the same point of `M`. -/
@[simp]
theorem homeomorph_symm_apply (x : HalfSpaceModel n M) : (homeomorph n M).symm x = x :=
  (rfl)

variable {n M}

/-- A chart of `M` with values in `ℝⁿ⁺¹`, followed by `TauCeti.EuclideanHalfSpace.interiorEmbedding`
to take values in the open half-space. -/
def chart (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))) :
    OpenPartialHomeomorph (HalfSpaceModel n M) (EuclideanHalfSpace (n + 1)) :=
  (homeomorph n M).symm.transOpenPartialHomeomorph
    (c ≫ₕ (EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph _)

/-- `chart c` applies the chart `c` and then `interiorEmbedding n`. -/
@[simp]
theorem chart_apply (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
    (x : HalfSpaceModel n M) :
    chart c x = EuclideanHalfSpace.interiorEmbedding n (c ((homeomorph n M).symm x)) :=
  (rfl)

/-- The inverse of `chart c` undoes `interiorEmbedding n` and then the chart `c`. -/
@[simp]
theorem chart_symm_apply_interiorEmbedding
    (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))))
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    (chart c).symm (EuclideanHalfSpace.interiorEmbedding n v) = homeomorph n M (c.symm v) := by
  rw [chart, Homeomorph.transOpenPartialHomeomorph_symm_apply, comp_apply, Homeomorph.symm_symm,
    OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
    comp_apply, IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

/-- `chart c` has the source of the chart `c`. -/
@[simp]
theorem chart_source (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))) :
    (chart c).source = (homeomorph n M).symm ⁻¹' c.source := by
  simp [chart]

/-- The target of `chart c` is the image of the target of `c` under `interiorEmbedding n`; in
particular it lies in the open half-space. -/
@[simp]
theorem chart_target (c : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))) :
    (chart c).target = EuclideanHalfSpace.interiorEmbedding n '' c.target := by
  rw [chart, Homeomorph.transOpenPartialHomeomorph_target, OpenPartialHomeomorph.trans_target'',
    IsOpenEmbedding.toOpenPartialHomeomorph_source, univ_inter,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply]

variable [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]

/-- The half-space atlas: the charts of `M` followed by `interiorEmbedding n`. -/
instance : ChartedSpace (EuclideanHalfSpace (n + 1)) (HalfSpaceModel n M) where
  atlas := chart '' atlas (EuclideanSpace ℝ (Fin (n + 1))) M
  chartAt x := chart (chartAt (EuclideanSpace ℝ (Fin (n + 1))) ((homeomorph n M).symm x))
  mem_chart_source x := by
    rw [chart_source]
    exact mem_chart_source _ ((homeomorph n M).symm x)
  chart_mem_atlas x := mem_image_of_mem _ (chart_mem_atlas _ _)

/-- The half-space atlas consists of the charts `chart c` for `c` in the atlas of `M`. -/
theorem atlas_eq :
    atlas (EuclideanHalfSpace (n + 1)) (HalfSpaceModel n M) =
      chart '' atlas (EuclideanSpace ℝ (Fin (n + 1))) M :=
  (rfl)

/-- The preferred half-space chart at `x` is `chart` of the preferred chart of `M` at `x`. -/
theorem chartAt_eq (x : HalfSpaceModel n M) :
    chartAt (EuclideanHalfSpace (n + 1)) x =
      chart (chartAt (EuclideanSpace ℝ (Fin (n + 1))) ((homeomorph n M).symm x)) :=
  (rfl)

variable {k : ℕ∞ω}

/-- On its image, the open half-space, the inverse of `interiorEmbedding n` is `C^k`. -/
private theorem contMDiffAt_interiorEmbedding_symm {z : EuclideanHalfSpace (n + 1)}
    (hz : z ∈ range (EuclideanHalfSpace.interiorEmbedding n)) :
    ContMDiffAt (𝓡∂ (n + 1)) (𝓡 (n + 1)) k
      ((EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph _).symm
      z := by
  rw [EuclideanHalfSpace.range_interiorEmbedding] at hz
  exact (EuclideanHalfSpace.contMDiffOn_interiorEmbedding_symm n).contMDiffAt
    ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hz)

/-- Conjugating a transition map of `M` by `interiorEmbedding n` gives a map that is `C^k` on its
source. -/
private theorem contMDiffOn_trans_interiorEmbedding_symm_trans [IsManifold (𝓡 (n + 1)) k M]
    {c d : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))}
    (hc : c ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) M)
    (hd : d ∈ atlas (EuclideanSpace ℝ (Fin (n + 1))) M) :
    letI j := (EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
      (EuclideanHalfSpace.interiorEmbedding n)
    ContMDiffOn (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k ((c ≫ₕ j).symm ≫ₕ (d ≫ₕ j))
      ((c ≫ₕ j).symm ≫ₕ (d ≫ₕ j)).source := by
  set j := (EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
    (EuclideanHalfSpace.interiorEmbedding n)
  intro z hz
  -- The map is `j ∘ (d ∘ c⁻¹) ∘ j⁻¹`, with `j = interiorEmbedding n`.
  have hcd := contMDiffOn_of_mem_contDiffGroupoid
    ((contDiffGroupoid k (𝓡 (n + 1))).compatible hc hd)
  have heq (w : EuclideanHalfSpace (n + 1)) :
      ((c ≫ₕ j).symm ≫ₕ (d ≫ₕ j)) w =
        EuclideanHalfSpace.interiorEmbedding n ((c.symm ≫ₕ d) (j.symm w)) := by
    simp [j, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
  obtain ⟨hzt, hzs⟩ := OpenPartialHomeomorph.mem_target_and_mem_source_of_mem_symm_trans_source hz
  rw [OpenPartialHomeomorph.trans_target'', IsOpenEmbedding.toOpenPartialHomeomorph_source,
    univ_inter, IsOpenEmbedding.toOpenPartialHomeomorph_apply] at hzt
  obtain ⟨v, hvc, rfl⟩ := hzt
  have hjv : j.symm (EuclideanHalfSpace.interiorEmbedding n v) = v :=
    IsOpenEmbedding.toOpenPartialHomeomorph_left_inv _ _
  have hv : v ∈ (c.symm ≫ₕ d).source := by
    refine ⟨hvc, ?_⟩
    simpa [j, OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv] using hzs
  have hsmooth : ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) k
      (fun w ↦ EuclideanHalfSpace.interiorEmbedding n ((c.symm ≫ₕ d) (j.symm w)))
      (EuclideanHalfSpace.interiorEmbedding n v) := by
    refine (EuclideanHalfSpace.contMDiff_interiorEmbedding n).contMDiffAt.comp _ ?_
    refine ContMDiffAt.comp _ ?_ (contMDiffAt_interiorEmbedding_symm (mem_range_self v))
    rw [hjv]
    exact hcd.contMDiffAt ((c.symm ≫ₕ d).open_source.mem_nhds hv)
  exact hsmooth.contMDiffWithinAt.congr_of_mem (fun w _ ↦ heq w) hz

/-- The half-space atlas of a `C^k` manifold is a `C^k` atlas. -/
instance instIsManifold [IsManifold (𝓡 (n + 1)) k M] :
    IsManifold (𝓡∂ (n + 1)) k (HalfSpaceModel n M) where
  compatible := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    rw [chart, chart, Homeomorph.transOpenPartialHomeomorph_symm_trans]
    have hrefl : OpenPartialHomeomorph.refl (EuclideanHalfSpace (n + 1)) ∈
        IsManifold.maximalAtlas (𝓡∂ (n + 1)) k (EuclideanHalfSpace (n + 1)) :=
      (contDiffGroupoid k (𝓡∂ (n + 1))).id_mem_maximalAtlas
    simpa using symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn hrefl hrefl
      (contMDiffOn_trans_interiorEmbedding_symm_trans hc hd)
      (by rw [← OpenPartialHomeomorph.symm_source,
            OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.symm_symm]
          exact contMDiffOn_trans_interiorEmbedding_symm_trans hd hc)

/-- Every point of the half-space model is an interior point: the zeroth coordinate of its image
in its preferred chart is an exponential, hence positive. -/
instance instBoundarylessManifold :
    BoundarylessManifold (𝓡∂ (n + 1)) (HalfSpaceModel n M) where
  isInteriorPoint' x := by
    rw [ModelWithCorners.IsInteriorPoint, interior_range_modelWithCornersEuclideanHalfSpace,
      extChartAt_coe, comp_apply, modelWithCornersEuclideanHalfSpace_apply, mem_ofPred_eq,
      chartAt_eq, chart_apply, EuclideanHalfSpace.interiorEmbedding_coe_apply_zero]
    exact Real.exp_pos _

/-- The identity map from `M` to its half-space model is `C^k`: read in charts, it is
`interiorEmbedding n`. -/
theorem contMDiff_homeomorph : ContMDiff (𝓡 (n + 1)) (𝓡∂ (n + 1)) k (homeomorph n M) := by
  intro x
  set c := chartAt (EuclideanSpace ℝ (Fin (n + 1))) x with hc
  have h := (contMDiffAt_iff.1
    ((EuclideanHalfSpace.contMDiff_interiorEmbedding n (k := k)) (c x))).2
  refine contMDiffAt_iff.2 ⟨(homeomorph n M).continuous.continuousAt, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, PartialEquiv.refl_symm,
    extChartAt_self_eq, modelWithCornersSelf_coe, range_id, id_eq, comp_id] at h
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, range_id, comp_id]
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards
      [nhdsWithin_le_nhds (c.open_target.mem_nhds (c.map_source (mem_chart_source _ x)))] with v hv
    simp only [comp_apply, chartAt_eq, chart_apply, Homeomorph.symm_apply_apply, ← hc,
      c.right_inv hv]
  · simp only [comp_apply, chartAt_eq, chart_apply, Homeomorph.symm_apply_apply, ← hc,
      c.left_inv (mem_chart_source _ x)]

/-- The identity map from the half-space model back to `M` is `C^k`: read in charts, it is the
inverse of `interiorEmbedding n`. -/
theorem contMDiff_homeomorph_symm :
    ContMDiff (𝓡∂ (n + 1)) (𝓡 (n + 1)) k (homeomorph n M).symm := by
  intro x
  have h := (contMDiffAt_iff.1 (contMDiffAt_interiorEmbedding_symm (k := k)
    (mem_range_self (chartAt (EuclideanSpace ℝ (Fin (n + 1))) ((homeomorph n M).symm x)
      ((homeomorph n M).symm x))))).2
  refine contMDiffAt_iff.2 ⟨(homeomorph n M).symm.continuous.continuousAt, ?_⟩
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, extChartAt_coe_symm,
    chartAt_self_eq, OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_apply, id_comp,
    extChartAt_self_apply] at h
  simp only [extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe, id_comp]
  -- Near the chart value, the identity read in charts is the inverse of `interiorEmbedding n`.
  refine h.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓡∂ (n + 1)) x] with w hw
    rw [extChartAt_target, chartAt_eq, chart_target] at hw
    obtain ⟨v, hv, hvw⟩ := hw.1
    simp only [comp_apply, chartAt_eq, ← hvw, chart_symm_apply_interiorEmbedding,
      Homeomorph.symm_apply_apply, OpenPartialHomeomorph.right_inv _ hv,
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  · simp only [comp_apply, chartAt_eq, ModelWithCorners.left_inv,
      chart_symm_apply_interiorEmbedding, Homeomorph.symm_apply_apply,
      OpenPartialHomeomorph.left_inv _ (mem_chart_source _ _),
      IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]

variable (n M k) in
/-- The identity of `M` as a `C^k` diffeomorphism from the original atlas, modelled on `ℝⁿ⁺¹`,
to the half-space atlas. -/
def diffeomorph :
    M ≃ₘ^k⟮𝓡 (n + 1), 𝓡∂ (n + 1)⟯ HalfSpaceModel n M where
  toEquiv := (homeomorph n M).toEquiv
  contMDiff_toFun := contMDiff_homeomorph
  contMDiff_invFun := contMDiff_homeomorph_symm

/-- The diffeomorphism `diffeomorph n M k` is the identity homeomorphism. -/
@[simp]
theorem coe_diffeomorph :
    ⇑(diffeomorph n M k) = homeomorph n M :=
  (rfl)

/-- The inverse of `diffeomorph n M k` is the inverse identity homeomorphism. -/
@[simp]
theorem coe_diffeomorph_symm :
    ⇑(diffeomorph n M k).symm = (homeomorph n M).symm :=
  (rfl)

/-- The homeomorphism underlying `diffeomorph n M k` is `homeomorph n M`. -/
@[simp]
theorem toHomeomorph_diffeomorph :
    (diffeomorph n M k).toHomeomorph = homeomorph n M :=
  (rfl)

/-- A map between two manifolds modelled on Euclidean spaces is `C^k` for their half-space atlases
exactly when it is `C^k` for their original atlases. -/
theorem contMDiff_homeomorph_comp_comp_homeomorph_symm_iff
    {m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
    {f : M → N} :
    ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (m + 1)) k (homeomorph m N ∘ f ∘ (homeomorph n M).symm) ↔
      ContMDiff (𝓡 (n + 1)) (𝓡 (m + 1)) k f := by
  rw [← coe_diffeomorph (n := m) (M := N) (k := k),
    ← coe_diffeomorph_symm (n := n) (M := M) (k := k),
    Diffeomorph.contMDiff_diffeomorph_comp_iff _ le_rfl,
    Diffeomorph.contMDiff_comp_diffeomorph_iff _ le_rfl]

end HalfSpaceModel

end TauCeti
