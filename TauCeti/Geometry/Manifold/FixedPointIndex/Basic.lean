/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Retract
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import TauCeti.AlgebraicTopology.Singular.LocalHomology.FixedPointIndex.Commutativity
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendTrans
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# The local fixed-point index of a self-map of a manifold

Let `M` be a manifold without boundary modelled on a finite-dimensional real normed space `E`,
and let `f : M → M` be continuous. In a chart `c` of `M`, extended to `E` by the model with
corners, `f` reads as the continuous map `z ↦ c (f (c⁻¹ z))` on the open set of coordinates `z`
whose image under `f` stays in the chart (`TauCeti.chartFixedPointMap`). The fixed points of
`f` in the chart are the fixed points of this map, so a fixed point `x` of `f` has a local
fixed-point index in the chart (`TauCeti.chartLocalFixedPointIndex`): the local fixed-point index
of the coordinate expression at the coordinate of `x`
(`ContinuousMap.localFixedPointIndex`), the local degree of the displacement `z ↦ z - g z`. The
**local fixed-point index** of `f` at `x` (`TauCeti.localFixedPointIndex`) is the index read in
the preferred chart at `x`.

The local index of a map of open subsets of `E` is invariant under every change of coordinates
by a homeomorphism of open sets, differentiable or not and orientation-preserving or not
(`ContinuousMap.localFixedPointIndex_eq_of_openPartialHomeomorph`). This makes the local index
on the manifold intrinsic, and no smooth structure is used:

* **Chart independence.** The index can be read in any chart whose source contains `x`
  (`TauCeti.chartLocalFixedPointIndex_eq_localFixedPointIndex`), since the transition maps are
  homeomorphisms of open sets. The chart need not belong to a smooth atlas: the piecewise linear
  charts of a triangulation, in which a simplicial approximation of `f` is read, are allowed. No
  orientation of `M` is used, so the index is defined on nonorientable manifolds as well.
* **Conjugation invariance.** A homeomorphism `Φ` from an open neighbourhood of a fixed point `x`
  of `f` onto an open subset of `N`, which conjugates `f` near `x` to a self-map `g` of `N`,
  `Φ ∘ f = g ∘ Φ` near `x`, carries the index of `f` at `x` to that of `g` at `Φ x`
  (`OpenPartialHomeomorph.localFixedPointIndex_eq_of_eventually_semiconj`). In particular so do a
  homeomorphism `M ≃ₜ N` (`Homeomorph.localFixedPointIndex_eq_of_semiconj`) and a local
  diffeomorphism at `x` (`IsLocalDiffeomorphAt.localFixedPointIndex_eq_of_eventually_semiconj`).
* **Locality.** The index depends only on the germ of `f` at `x`
  (`TauCeti.localFixedPointIndex_congr`); it vanishes at points which are not fixed
  (`TauCeti.localFixedPointIndex_of_ne`) and at fixed points which are not isolated
  (`TauCeti.localFixedPointIndex_of_frequently_eq`).
* **Normalization.** At a fixed point where `f` is differentiable and `det (1 - df_x) ≠ 0`, the
  index is the Lefschetz sign `sgn det (1 - df_x)`
  (`TauCeti.localFixedPointIndex_eq_fixedPointSign`),
  in particular at every nondegenerate fixed point
  (`TauCeti.IsNondegenerateFixedPt.localFixedPointIndex_eq_fixedPointSign`). In dimension zero
  every fixed point has index `1` (`TauCeti.localFixedPointIndex_of_subsingleton`).
* **The model space.** On `E` itself, with its trivial chart, the index is the local fixed-point
  index of `f` on any open set containing `x` (`TauCeti.localFixedPointIndex_modelSpace`).
* **The index of a finite fixed set.** If `M` is a Euclidean neighbourhood retract, as every
  compact Hausdorff smooth manifold is (`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`), the
  restriction of `f` to an open set `U` has Dold's fixed-point index
  `ContinuousMap.retractFixedPointIndex`. When `f` has finitely many fixed points in `U`, this
  index is the sum of the local indices at them
  (`TauCeti.retractFixedPointIndex_eq_sum_localFixedPointIndex`); in particular the local index
  at a fixed point `x` is the index of the restriction of `f` to any open neighbourhood of `x`
  containing no other fixed point (`TauCeti.retractFixedPointIndex_eq_localFixedPointIndex`). The
  global index brings the commutativity and homotopy invariance of Dold's index to the local
  indices. When all the fixed points of `f` are nondegenerate, the index of `f` on all of `M`
  (`ContinuousMap.globalFixedPointIndex`) is therefore the count of its fixed points with their
  signs `sgn det (1 - df_x)` (`TauCeti.globalFixedPointIndex_eq_sum_fixedPointSign`).

These local indices are the terms of the Lefschetz fixed-point formula
`∑ₓ i(f, x) = ∑ₙ (-1) ^ n tr (f_* | Hₙ(M; k))`, over a field `k` in the universe of `M` (so over
`ℚ` when `M : Type`), for a self-map with finitely many fixed points of a boundaryless manifold `M`
which is a compact Euclidean neighbourhood retract, such as a compact Hausdorff smooth manifold
(`TauCeti.intCast_finsum_localFixedPointIndex_eq_lefschetzNumber`). Applied to the
iterates of a surface map, that formula identifies the Lefschetz numbers of the iterates with counts
of periodic points weighted by these indices.

## Main definitions

* `TauCeti.chartFixedPointMap I c f`: the coordinate expression of `f` in the chart `c`, on the
  open set `TauCeti.chartFixedPointDomain I c f`.
* `TauCeti.chartLocalFixedPointIndex I c f x`: the local fixed-point index of `f` at `x` read in
  the chart `c`.
* `TauCeti.localFixedPointIndex I f x`: the local fixed-point index of `f` at `x`.

## Main results

* `TauCeti.chartLocalFixedPointIndex_eq_of_openPartialHomeomorph`: the indices of two maps
  conjugate near a fixed point by a homeomorphism of open sets agree, read in any charts.
* `TauCeti.chartLocalFixedPointIndex_eq_localFixedPointIndex`: chart independence, for every
  chart.
* `OpenPartialHomeomorph.localFixedPointIndex_eq_of_eventually_semiconj`,
  `Homeomorph.localFixedPointIndex_eq_of_semiconj`,
  `IsLocalDiffeomorphAt.localFixedPointIndex_eq_of_eventually_semiconj`: invariance under
  conjugation.
* `TauCeti.localFixedPointIndex_eq_fixedPointSign`: the index at a fixed point with
  `det (1 - df_x) ≠ 0` is `sgn det (1 - df_x)`.
* `TauCeti.retractFixedPointIndex_eq_sum_localFixedPointIndex`: on a Euclidean neighbourhood
  retract, the fixed-point index of a map with finitely many fixed points is the sum of their
  local indices.
* `TauCeti.globalFixedPointIndex_eq_sum_fixedPointSign`: the fixed-point index of a self-map whose
  fixed points are finitely many and nondegenerate is their signed count.
* `TauCeti.globalFixedPointIndex_eq_finsum_sign_det`: on a compact manifold, the fixed-point index
  of a self-map whose fixed points are nondegenerate is their signed count.

## References

* A. Dold, *Lectures on Algebraic Topology*, Springer, 1972, Chapter VII, §5 (the fixed-point
  index and its invariance under commutation and conjugation).
* R. F. Brown, *The Lefschetz Fixed Point Theorem*, Scott, Foresman and Co., 1971, Chapter IV.
-/

public section

noncomputable section

open Filter Function Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M]

/-! ### The coordinate expression in a chart -/

section Chart

variable (I) in
/-- The domain of the coordinate expression of a continuous map `f : M → M` in the chart `c`: the
open set of coordinates `z` of points of the chart whose image under `f` lies in the chart. -/
def chartFixedPointDomain (c : OpenPartialHomeomorph M H) (f : C(M, M)) : Opens E where
  carrier := (c.extend I).target ∩ (c.extend I).symm ⁻¹' (f ⁻¹' c.source)
  is_open' := c.isOpen_extend_target_inter_preimage (c.open_source.preimage f.continuous)

@[simp]
theorem mem_chartFixedPointDomain {c : OpenPartialHomeomorph M H} {f : C(M, M)} {z : E} :
    z ∈ chartFixedPointDomain I c f ↔
      z ∈ (c.extend I).target ∧ f ((c.extend I).symm z) ∈ c.source :=
  (Iff.rfl)

/-- The coordinate of a point `x` of the chart `c` whose image `f x` lies in the chart belongs to
the domain of the coordinate expression of `f`. -/
theorem extend_mem_chartFixedPointDomain {c : OpenPartialHomeomorph M H} {f : C(M, M)} {x : M}
    (hx : x ∈ c.source) (hfx : f x ∈ c.source) : c.extend I x ∈ chartFixedPointDomain I c f :=
  ⟨(c.extend I).map_source (by rwa [c.extend_source]), by
    rwa [mem_preimage, mem_preimage, c.extend_left_inv hx]⟩

variable (I) in
/-- The **coordinate expression** `z ↦ c (f (c⁻¹ z))` of a continuous map `f : M → M` in the chart
`c`, extended to the model space `E`, on the open set `TauCeti.chartFixedPointDomain I c f` where it
is defined. Its fixed points are the coordinates of the fixed points of `f` in the chart. -/
def chartFixedPointMap (c : OpenPartialHomeomorph M H) (f : C(M, M)) :
    C(chartFixedPointDomain I c f, E) where
  toFun z := c.extend I (f ((c.extend I).symm z))
  continuous_toFun := continuousOn_iff_continuous_domRestrict.1 <|
    (f.continuous.continuousOn.extend_comp_extend_symm (I := I) (J := I) (s := univ) c c).mono
      (t := (chartFixedPointDomain I c f : Set E)) fun _ hz ↦ ⟨hz.1, trivial, hz.2⟩

@[simp]
theorem chartFixedPointMap_apply (c : OpenPartialHomeomorph M H) (f : C(M, M))
    (z : chartFixedPointDomain I c f) :
    chartFixedPointMap I c f z = c.extend I (f ((c.extend I).symm z)) :=
  (rfl)

/-- The fixed points of the coordinate expression of `f` in the chart `c` are the coordinates of
the fixed points of `f` in the chart. -/
theorem chartFixedPointMap_apply_eq_self_iff {c : OpenPartialHomeomorph M H} {f : C(M, M)}
    {z : chartFixedPointDomain I c f} :
    chartFixedPointMap I c f z = z ↔ f ((c.extend I).symm z) = (c.extend I).symm z := by
  rw [chartFixedPointMap_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, (c.extend I).right_inv z.property.1]⟩
  rw [← c.extend_left_inv (I := I) z.property.2, h]

variable [FiniteDimensional ℝ E]

variable (I) in
open scoped Classical in
/-- The **local fixed-point index of `f` at `x` read in the chart `c`**: the local fixed-point
index of the coordinate expression `TauCeti.chartFixedPointMap I c f` at the coordinate of `x`,
when `x` and `f x` lie in the chart, and `0` otherwise. It does not depend on the chart
containing `x` (`TauCeti.chartLocalFixedPointIndex_eq_localFixedPointIndex`). -/
def chartLocalFixedPointIndex (c : OpenPartialHomeomorph M H) (f : C(M, M)) (x : M) : ℤ :=
  if h : x ∈ c.source ∧ f x ∈ c.source then
    (chartFixedPointMap I c f).localFixedPointIndex
      ⟨c.extend I x, extend_mem_chartFixedPointDomain h.1 h.2⟩
  else 0

/-- When `x` and `f x` lie in the chart `c`, the index read in `c` is the local fixed-point index of
the coordinate expression of `f` at the coordinate of `x`. -/
theorem chartLocalFixedPointIndex_of_mem {c : OpenPartialHomeomorph M H} {f : C(M, M)} {x : M}
    (hx : x ∈ c.source) (hfx : f x ∈ c.source) :
    chartLocalFixedPointIndex I c f x =
      (chartFixedPointMap I c f).localFixedPointIndex
        ⟨c.extend I x, extend_mem_chartFixedPointDomain hx hfx⟩ := by
  simp only [chartLocalFixedPointIndex, hx, hfx, and_self, ↓reduceDIte]

/-- The index read in the chart `c` is `0` unless `x` and `f x` lie in the chart. -/
@[simp]
theorem chartLocalFixedPointIndex_of_notMem {c : OpenPartialHomeomorph M H} {f : C(M, M)} {x : M}
    (h : ¬(x ∈ c.source ∧ f x ∈ c.source)) : chartLocalFixedPointIndex I c f x = 0 := by
  simp only [chartLocalFixedPointIndex, h, ↓reduceDIte]

/-- The local fixed-point index read in a chart vanishes at a point which is not fixed. -/
@[simp]
theorem chartLocalFixedPointIndex_of_ne (c : OpenPartialHomeomorph M H) {f : C(M, M)} {x : M}
    (hfx : f x ≠ x) : chartLocalFixedPointIndex I c f x = 0 := by
  by_cases h : x ∈ c.source ∧ f x ∈ c.source
  · rw [chartLocalFixedPointIndex_of_mem h.1 h.2]
    refine ContinuousMap.localFixedPointIndex_of_ne _ fun heq ↦ hfx ?_
    rwa [chartFixedPointMap_apply_eq_self_iff, c.extend_left_inv h.1] at heq
  · exact chartLocalFixedPointIndex_of_notMem h

/-- **Comparison of local indices read in charts.** Let `x` be a fixed point of `f : M → M`, and
let a homeomorphism `Φ` from an open neighbourhood `Φ.source` of `x` onto an open subset of `N`
conjugate `f` near `x` to `g : N → N`. Then the index of `g` at `Φ x` read in a chart `c'` at `Φ x`
is the index of `f` at `x` read in a chart `c` at `x`. Neither `Φ` nor the charts need to be
smooth, and `Φ` need not preserve orientation. -/
theorem chartLocalFixedPointIndex_eq_of_openPartialHomeomorph {E' : Type}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' N : Type*}
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] [TopologicalSpace N]
    {c : OpenPartialHomeomorph M H} {c' : OpenPartialHomeomorph N H'} {f : C(M, M)}
    {g : C(N, N)} {Φ : OpenPartialHomeomorph M N} {x : M} (hfx : f x = x) (hx : x ∈ c.source)
    (hΦ : x ∈ Φ.source) (hΦx : Φ x ∈ c'.source) (hconj : ∀ᶠ z in 𝓝 x, Φ (f z) = g (Φ z)) :
    chartLocalFixedPointIndex J c' g (Φ x) = chartLocalFixedPointIndex I c f x := by
  have hgx : g (Φ x) = Φ x := by rw [← hconj.self_of_nhds, hfx]
  have hfx' : f x ∈ c.source := by rwa [hfx]
  have hgx' : g (Φ x) ∈ c'.source := by rwa [hgx]
  rw [chartLocalFixedPointIndex_of_mem hx hfx', chartLocalFixedPointIndex_of_mem hΦx hgx']
  -- The change of coordinates `c' ∘ Φ ∘ c⁻¹`, a homeomorphism of open subsets of `E` and `E'`.
  set e : OpenPartialHomeomorph E E' := ((c.extendTrans I (Homeomorph.refl E)).symm.trans Φ).trans
    (c'.extendTrans J (Homeomorph.refl E'))
  have he (z : E) : e z = c'.extend J (Φ ((c.extend I).symm z)) := by
    simp [e]
  have hxe : c.extend I x ∈ e.source := by
    simp [e, c.map_source hx, c.left_inv hx, hΦ, hΦx]
  have hx₀ : chartFixedPointMap I c f ⟨c.extend I x, extend_mem_chartFixedPointDomain hx hfx'⟩ =
      c.extend I x := by
    simp only [chartFixedPointMap_apply, c.extend_left_inv hx, hfx]
  have hex : e (c.extend I x) = c'.extend J (Φ x) := by rw [he, c.extend_left_inv hx]
  have hmem : e (c.extend I x) ∈ chartFixedPointDomain J c' g :=
    hex ▸ extend_mem_chartFixedPointDomain hΦx hgx'
  convert ContinuousMap.localFixedPointIndex_eq_of_openPartialHomeomorph hx₀ hxe hmem ?_ using 2
  · exact Subtype.ext hex.symm
  -- Near the coordinate of `x`, the points `c⁻¹ z` lie near `x`, where `Φ` maps into `c'` and
  -- conjugates `f` to `g`.
  have hsymm : Tendsto (fun z : chartFixedPointDomain I c f ↦ (c.extend I).symm z)
      (𝓝 ⟨c.extend I x, extend_mem_chartFixedPointDomain hx hfx'⟩) (𝓝 x) := by
    simpa only [comp_def, c.extend_left_inv hx] using
      (c.continuousAt_extend_symm (I := I) hx).tendsto.comp (continuous_subtypeVal.tendsto
        (⟨c.extend I x, extend_mem_chartFixedPointDomain hx hfx'⟩ : chartFixedPointDomain I c f))
  have hΦc : ∀ᶠ z in 𝓝 x, Φ z ∈ c'.source :=
    (Φ.continuousAt hΦ).preimage_mem_nhds (c'.open_source.mem_nhds hΦx)
  filter_upwards [hsymm.eventually hΦc, hsymm.eventually hconj] with z hzc hzconj hz
  have hfz : f ((c.extend I).symm z) ∈ c.source := z.property.2
  simp only [chartFixedPointMap_apply, he, c'.extend_left_inv hzc, c.extend_left_inv hfz, hzconj]

end Chart

/-! ### The local fixed-point index -/

variable [FiniteDimensional ℝ E] [ChartedSpace H M]

variable (I) in
/-- The **local fixed-point index** of a continuous self-map `f` of a manifold without boundary at a
point `x`: the local fixed-point index of the coordinate expression of `f` in the preferred chart
at `x`. It vanishes when `x` is not a fixed point or not an isolated one, and it can be read in
any chart containing `x` (`TauCeti.chartLocalFixedPointIndex_eq_localFixedPointIndex`). -/
def localFixedPointIndex (f : C(M, M)) (x : M) : ℤ :=
  chartLocalFixedPointIndex I (chartAt H x) f x

theorem localFixedPointIndex_def (f : C(M, M)) (x : M) :
    localFixedPointIndex I f x = chartLocalFixedPointIndex I (chartAt H x) f x :=
  (rfl)

/-- The local fixed-point index vanishes at a point which is not fixed. -/
@[simp]
theorem localFixedPointIndex_of_ne {f : C(M, M)} {x : M} (hfx : f x ≠ x) :
    localFixedPointIndex I f x = 0 :=
  chartLocalFixedPointIndex_of_ne _ hfx

/-- At a fixed point, the local fixed-point index is the local fixed-point index of the coordinate
expression of `f` in the preferred chart at `x`, at the coordinate of `x`. -/
theorem localFixedPointIndex_eq_localFixedPointIndex_chartFixedPointMap {f : C(M, M)} {x : M}
    (hfx : f x = x) :
    localFixedPointIndex I f x =
      (chartFixedPointMap I (chartAt H x) f).localFixedPointIndex
        ⟨extChartAt I x x, extend_mem_chartFixedPointDomain (mem_chart_source H x)
          (by rw [hfx]; exact mem_chart_source H x)⟩ :=
  chartLocalFixedPointIndex_of_mem (mem_chart_source H x) (by rw [hfx]; exact mem_chart_source H x)

/-- **The local fixed-point index only depends on the germ of the map**: maps agreeing near `x`
have the same local fixed-point index at `x`. -/
theorem localFixedPointIndex_congr {f g : C(M, M)} {x : M} (hfg : ⇑f =ᶠ[𝓝 x] g) :
    localFixedPointIndex I f x = localFixedPointIndex I g x := by
  by_cases hfx : f x = x
  · have hgx : g x = x := by rw [← hfg.self_of_nhds]; exact hfx
    exact chartLocalFixedPointIndex_eq_of_openPartialHomeomorph (f := g) (g := f)
      (Φ := OpenPartialHomeomorph.refl M) hgx (mem_chart_source H x) (mem_univ x)
      (mem_chart_source H x) (hfg.mono fun z hz ↦ hz.symm)
  · rw [localFixedPointIndex_of_ne hfx, localFixedPointIndex_of_ne (hfg.self_of_nhds ▸ hfx)]

/-- The local fixed-point index vanishes at a fixed point which is not isolated. -/
theorem localFixedPointIndex_of_frequently_eq {f : C(M, M)} {x : M}
    (h : ∃ᶠ z in 𝓝[≠] x, f z = z) : localFixedPointIndex I f x = 0 := by
  by_cases hfx : f x = x
  · rw [localFixedPointIndex_eq_localFixedPointIndex_chartFixedPointMap hfx]
    refine ContinuousMap.localFixedPointIndex_of_frequently_eq _ ?_
    set c := chartAt H x
    have hfx' : f x ∈ c.source := by rw [hfx]; exact mem_chart_source H x
    set x₀ : chartFixedPointDomain I c f :=
      ⟨extChartAt I x x, extend_mem_chartFixedPointDomain (mem_chart_source H x) hfx'⟩
    -- Near `x`, the points of the chart whose image stays in the chart.
    have hsrc : ∀ᶠ z in 𝓝 x, z ∈ c.source := c.open_source.mem_nhds (mem_chart_source H x)
    have hV : ∀ᶠ z in 𝓝 x, z ∈ c.source ∧ f z ∈ c.source :=
      hsrc.and (f.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hfx'))
    -- The coordinates of these points, and `x₀` elsewhere.
    classical
    let ψ : M → chartFixedPointDomain I c f := fun z ↦
      if hz : z ∈ c.source ∧ f z ∈ c.source then
        ⟨c.extend I z, extend_mem_chartFixedPointDomain hz.1 hz.2⟩
      else x₀
    have hψ : ∀ᶠ z in 𝓝 x, (ψ z : E) = c.extend I z :=
      hV.mono fun z hz ↦ by simp only [ψ, hz, and_self, ↓reduceDIte]
    have hψt : Tendsto ψ (𝓝[≠] x) (𝓝[≠] x₀) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · refine tendsto_subtype_rng.2 (tendsto_nhdsWithin_of_tendsto_nhds ?_)
        refine ((c.continuousAt_extend (I := I) (mem_chart_source H x)).congr
          (hψ.mono fun z hz ↦ hz.symm)).tendsto.trans_eq ?_
        -- `extChartAt I x` is by definition the extension `c.extend I` of the chart `c` at `x`.
        rw [hψ.self_of_nhds]
        rfl
      · filter_upwards [(I.tendsto_extChartAt_nhdsNE x).eventually self_mem_nhdsWithin,
          nhdsWithin_le_nhds hψ] with z hz hzψ heq
        -- `extChartAt I x` is by definition `c.extend I`, and `x₀` is `extChartAt I x x`.
        exact hz (hzψ.symm.trans (congrArg Subtype.val heq))
    refine hψt.frequently ((h.and_eventually (nhdsWithin_le_nhds (hψ.and hV))).mono ?_)
    rintro z ⟨hfz, hzψ, hzV⟩
    rwa [chartFixedPointMap_apply_eq_self_iff, hzψ, c.extend_left_inv hzV.1]
  · exact localFixedPointIndex_of_ne hfx

/-- **The local fixed-point index at a fixed point with `det (1 - df_x) ≠ 0`** is the Lefschetz sign
`sgn det (1 - df_x)`: if `f` is differentiable at the fixed point `x` and
`fixedPointDet I f x = det (1 - df_x)` does not vanish, the local fixed-point index of `f` at `x`
is `fixedPointSign I f x`. -/
theorem localFixedPointIndex_eq_fixedPointSign {f : C(M, M)} {x : M} (hfx : f x = x)
    (hf : MDifferentiableAt I I f x) (hdet : fixedPointDet I f x ≠ 0) :
    localFixedPointIndex I f x = fixedPointSign I f x := by
  rw [localFixedPointIndex_eq_localFixedPointIndex_chartFixedPointMap hfx,
    fixedPointSign_eq_sign hdet]
  -- In the chart at `x`, the coordinate expression of `f` has derivative `df_x` at `x`.
  have hdiff := hf.differentiableAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, hfx] at hdiff
  -- The tangent spaces at `x` and `f x` are the model space `E`.
  let D : E →L[ℝ] E := mfderiv I I f x
  have hd : HasFDerivAt (extChartAt I x ∘ f ∘ (extChartAt I x).symm) D (extChartAt I x x) := by
    have hD : D = fderiv ℝ (extChartAt I x ∘ f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
      hf.mfderiv_eq_fderiv_extChartAt_conj hfx
    rw [hD]
    exact hdiff.hasFDerivAt
  have hdet' : (1 - D).det = fixedPointDet I f x :=
    (hf.hasMFDerivAt.fixedPointDet_eq_det_one_sub (D := D)).symm
  rw [← hdet']
  -- `extChartAt I x` is by definition `(chartAt H x).extend I`, so the coordinate expression of
  -- `f` is the function `extChartAt I x ∘ f ∘ (extChartAt I x).symm`.
  refine ContinuousMap.localFixedPointIndex_eq_sign_det ?_ (.of_forall fun z ↦ rfl) hd
    (hdet' ▸ hdet)
  simp only [chartFixedPointMap_apply, extChartAt, (chartAt H x).extend_left_inv
    (mem_chart_source H x), hfx]

/-- **The local fixed-point index at a nondegenerate fixed point** is the Lefschetz sign
`sgn det (1 - df_x)`. -/
theorem IsNondegenerateFixedPt.localFixedPointIndex_eq_fixedPointSign {f : C(M, M)} {x : M}
    (h : IsNondegenerateFixedPt I f x) : localFixedPointIndex I f x = fixedPointSign I f x :=
  TauCeti.localFixedPointIndex_eq_fixedPointSign h.isFixedPt h.mdifferentiableAt
    h.fixedPointDet_ne_zero

/-- On a manifold modelled on a zero-dimensional space every fixed point has local fixed-point
index `1`. -/
theorem localFixedPointIndex_of_subsingleton [Subsingleton E] {f : C(M, M)} {x : M}
    (hfx : f x = x) : localFixedPointIndex I f x = 1 := by
  rw [localFixedPointIndex_eq_localFixedPointIndex_chartFixedPointMap hfx]
  exact ContinuousMap.localFixedPointIndex_of_subsingleton _ _

/-- **The local fixed-point index on the model space**: for a continuous self-map `f` of `E`, with
its trivial chart, the local fixed-point index at `x` is the local fixed-point index at `x` of the
restriction of `f` to any open set containing `x`. -/
theorem localFixedPointIndex_modelSpace (f : C(E, E)) {U : Opens E} {x : E} (hx : x ∈ U) :
    localFixedPointIndex 𝓘(ℝ, E) f x = ContinuousMap.localFixedPointIndex (U := U)
      (f.restrict U) ⟨x, hx⟩ := by
  by_cases hfx : f x = x
  · rw [localFixedPointIndex_eq_localFixedPointIndex_chartFixedPointMap hfx]
    refine (ContinuousMap.localFixedPointIndex_eq_of_hasStrictFDerivAt (h := id)
      (A := ContinuousLinearEquiv.refl ℝ E) ?_ (hasStrictFDerivAt_id _) hx
      (.of_forall fun z hz ↦ ?_)).symm
    · simp [chartFixedPointMap_apply, hfx]
    · simpa [chartFixedPointMap_apply] using f.restrict_apply U ⟨_, hz⟩
  · rw [localFixedPointIndex_of_ne hfx, ContinuousMap.localFixedPointIndex_of_ne _ hfx]

/-- **Chart independence of the local fixed-point index.** The local fixed-point index of `f` at
`x` can be read in any chart whose source contains `x`, smooth or not. -/
theorem chartLocalFixedPointIndex_eq_localFixedPointIndex {c : OpenPartialHomeomorph M H}
    {f : C(M, M)} {x : M} (hx : x ∈ c.source) :
    chartLocalFixedPointIndex I c f x = localFixedPointIndex I f x := by
  by_cases hfx : f x = x
  · exact (chartLocalFixedPointIndex_eq_of_openPartialHomeomorph (Φ := OpenPartialHomeomorph.refl M)
      hfx hx (mem_univ x) (mem_chart_source H x) (.of_forall fun _ ↦ rfl)).symm
  · rw [chartLocalFixedPointIndex_of_ne _ hfx, localFixedPointIndex_of_ne hfx]

/-! ### The fixed-point index of a finite fixed set -/

section Retract

variable [IsEuclideanNeighborhoodRetract M]

variable (I) in
/-- **The fixed-point index at an isolated fixed point is the local index.** Let `M` be a Euclidean
neighbourhood retract, such as a compact Hausdorff smooth manifold
(`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`), and let `f : U → M` be the restriction of
a continuous self-map `F` of `M` to an open set `U ∋ x`. If `x` is the only possible fixed point of
`f`, the fixed-point index `ContinuousMap.retractFixedPointIndex` of `f` is the local fixed-point
index of `F` at `x`. -/
theorem retractFixedPointIndex_eq_localFixedPointIndex {U : Opens M} {f : C(U, M)} {F : C(M, M)}
    (hf : ∀ y : U, f y = F y) {x : M} (hxU : x ∈ U) (hfix : ∀ y : U, f y = y → (y : M) = x) :
    f.retractFixedPointIndex = localFixedPointIndex I F x := by
  by_cases hFx : F x = x
  swap
  · rw [localFixedPointIndex_of_ne hFx]
    refine f.retractFixedPointIndex_eq_zero_of_forall_ne fun y hy ↦ hFx ?_
    rw [← hfix y hy, ← hf y, hy]
  -- The chart `c` at `x`, as a homeomorphism `e` of open subsets of `M` and `E`.
  set c := chartAt H x
  set e : OpenPartialHomeomorph M E := c.extendTrans I (Homeomorph.refl E)
  have he : ⇑e = c.extend I := c.coe_extendTrans_refl I
  have he' : ⇑e.symm = (c.extend I).symm := c.coe_extendTrans_refl_symm I
  have hsrc : e.source = c.source := c.extendTrans_source I _
  have htgt : e.target = (c.extend I).target := c.extendTrans_target' I (Homeomorph.refl E)
  have hxc : x ∈ c.source := mem_chart_source H x
  -- The coordinate expression `g` of `F` in `c`, at the coordinates of the points of `U`.
  set V : Opens E := ⟨e.target ∩ e.symm ⁻¹' ((U : Set M) ∩ F ⁻¹' e.source),
    e.isOpen_inter_preimage_symm (U.isOpen.inter (e.open_source.preimage F.continuous))⟩
  have hVD : V ≤ chartFixedPointDomain I c F := fun z hz ↦
    ⟨htgt ▸ hz.1, by rw [← he', ← hsrc]; exact hz.2.2⟩
  set g := (chartFixedPointMap I c F).comp (ContinuousMap.inclusion hVD)
  have hincl (z : V) : ((ContinuousMap.inclusion hVD z : chartFixedPointDomain I c F) : E) = z :=
    ContinuousMap.inclusion_apply_coe hVD z
  have hxV : c.extend I x ∈ V := by
    refine ⟨htgt ▸ (c.extend I).map_source (by rwa [c.extend_source]), ?_, ?_⟩ <;>
      simp only [mem_preimage, he', c.extend_left_inv hxc, hFx, hsrc, hxc, SetLike.mem_coe, hxU]
  -- The only fixed point of `g` is the coordinate of `x`.
  have hgfix : {z : V | g z = z} = {⟨c.extend I x, hxV⟩} := by
    ext z
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have hzU : (c.extend I).symm z ∈ U := by rw [← he']; exact z.property.2.1
      have hFz := chartFixedPointMap_apply_eq_self_iff.1 hz
      have hzx : (c.extend I).symm z = x := hfix ⟨_, hzU⟩ (by rw [hf]; exact hFz)
      refine Subtype.ext ?_
      calc (z : E) = c.extend I ((c.extend I).symm z) :=
            ((c.extend I).right_inv (htgt ▸ z.property.1)).symm
        _ = c.extend I x := by rw [hzx]
    · rw [mem_singleton_iff.1 hz, mem_ofPred_eq]
      simp [g, hincl, c.left_inv hxc, hFx]
  rw [← ContinuousMap.retractFixedPointIndex_eq_of_openPartialHomeomorph hf (e := e)
      (fun y hy ↦ hsrc ▸ hfix y hy ▸ hxc) rfl (g := g) fun z ↦ by
      simp [g, hincl, he, he'],
    ContinuousMap.retractFixedPointIndex_eq_fixedPointIndex,
    g.fixedPointIndex_eq_localFixedPointIndex hgfix,
    ContinuousMap.localFixedPointIndex_comp_inclusion,
    localFixedPointIndex_eq_localFixedPointIndex_chartFixedPointMap hFx]
  -- `extChartAt I x` is by definition the extension `c.extend I` of the chart `c` at `x`.
  simp only [extChartAt]
  exact congrArg _ (Subtype.ext (hincl _))

variable (I) in
/-- **The fixed-point index of a finite fixed set is the sum of the local indices.** Let `M` be a
Euclidean neighbourhood retract, such as a compact Hausdorff smooth manifold
(`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`), and let `f : U → M` be the restriction of
a continuous self-map `F` of `M` to an open set `U`. If the fixed points of `F` in `U` are the
points of a finite set `s`, the fixed-point index `ContinuousMap.retractFixedPointIndex` of `f` is
the sum over `s` of the local fixed-point indices of `F`. -/
theorem retractFixedPointIndex_eq_sum_localFixedPointIndex {U : Opens M} {f : C(U, M)}
    {F : C(M, M)} (hf : ∀ y : U, f y = F y) {s : Finset M}
    (hs : ∀ x, x ∈ s ↔ x ∈ U ∧ F x = x) :
    f.retractFixedPointIndex = ∑ x ∈ s, localFixedPointIndex I F x := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    refine f.retractFixedPointIndex_eq_zero_of_forall_ne fun y hy ↦ ?_
    simpa using (hs y).2 ⟨y.property, by rw [← hf, hy]⟩
  | insert a s ha ih =>
    -- Split `U` into a neighbourhood `V` of `a` free of `s` and a neighbourhood `W` of `s` free of
    -- `a`.
    obtain ⟨V, hV⟩ : ∃ V : Opens M, (V : Set M) = (U : Set M) ∩ (s : Set M)ᶜ :=
      ⟨⟨_, U.isOpen.inter s.finite_toSet.isClosed.isOpen_compl⟩, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W : Opens M, (W : Set M) = (U : Set M) ∩ {a}ᶜ :=
      ⟨⟨_, U.isOpen.inter isClosed_singleton.isOpen_compl⟩, rfl⟩
    have hVU : V ≤ U := fun y hy ↦ (hV.subset hy).1
    have hWU : W ≤ U := fun y hy ↦ (hW.subset hy).1
    have hmem (y : U) (hy : f y = y) : (y : M) ∈ insert a s :=
      (hs y).2 ⟨y.property, by rw [← hf, hy]⟩
    have hfin : {y : U | f y = y}.Finite := ((insert a s).finite_toSet.preimage
      Subtype.val_injective.injOn).subset fun y hy ↦ hmem y hy
    have haV : a ∈ V := hV.superset ⟨((hs a).1 (Finset.mem_insert_self a s)).1, ha⟩
    rw [f.retractFixedPointIndex_eq_add hVU hWU hfin.isCompact (fun y hy ↦ ?_) (fun y hy hyV ↦ ?_),
      Finset.sum_insert ha]
    · congr 1
      · refine retractFixedPointIndex_eq_localFixedPointIndex I (U := V) (fun y ↦ hf _) haV
          fun y hy ↦ ?_
        exact (Finset.mem_insert.1 (hmem _ hy)).resolve_right (hV.subset y.property).2
      · refine ih (fun y ↦ hf _) fun x ↦ ⟨fun hx ↦ ?_, fun ⟨hxW, hFx⟩ ↦ ?_⟩
        · obtain ⟨hxU, hFx⟩ := (hs x).1 (Finset.mem_insert_of_mem hx)
          exact ⟨hW.superset ⟨hxU, fun h ↦ ha (mem_singleton_iff.1 h ▸ hx)⟩, hFx⟩
        · have hxW' := hW.subset hxW
          exact (Finset.mem_insert.1 ((hs x).2 ⟨hxW'.1, hFx⟩)).resolve_left hxW'.2
    · rcases Finset.mem_insert.1 (hmem y hy) with h | h
      · exact .inl (hV.superset ⟨y.property, h ▸ ha⟩)
      · exact .inr (hW.superset ⟨y.property, fun h' ↦ ha (mem_singleton_iff.1 h' ▸ h)⟩)
    · intro hyW
      exact (hV.subset hyV).2 ((Finset.mem_insert.1 (hmem y hy)).resolve_left (hW.subset hyW).2)

variable (I) in
/-- **The fixed-point index of a self-map with nondegenerate fixed points** is the signed count of
its fixed points. Let `M` be a Euclidean neighbourhood retract, such as a compact Hausdorff smooth
manifold (`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`), and let `f` be a continuous
self-map of `M` whose fixed points are the points of a finite set `s`, all of them nondegenerate.
Then the fixed-point index `ContinuousMap.globalFixedPointIndex` of `f` is
`∑_{x ∈ s} sgn det (1 - df_x)`. -/
theorem globalFixedPointIndex_eq_sum_fixedPointSign {f : C(M, M)} {s : Finset M}
    (hs : ∀ x, x ∈ s ↔ f x = x) (h : ∀ x ∈ s, IsNondegenerateFixedPt I f x) :
    f.globalFixedPointIndex = ∑ x ∈ s, fixedPointSign I f x := by
  rw [ContinuousMap.globalFixedPointIndex_def,
    retractFixedPointIndex_eq_sum_localFixedPointIndex I (U := ⊤) (F := f) (s := s) (fun _ ↦ rfl)
      fun x ↦ by simp [hs]]
  exact Finset.sum_congr rfl fun x hx ↦ (h x hx).localFixedPointIndex_eq_fixedPointSign

variable (I) in
/-- **The fixed-point index of a self-map of a compact manifold with nondegenerate fixed points.**
Let `M` be a compact Euclidean neighbourhood retract, such as a compact Hausdorff smooth manifold
(`TauCeti.IsEuclideanNeighborhoodRetract.of_isManifold`), and let `f` be a continuous self-map of
`M` all of whose fixed points are nondegenerate. They are then finitely many, and the fixed-point
index `ContinuousMap.globalFixedPointIndex` of `f` is the count of its fixed points `x` with their
signs `sgn det (1 - df_x)`, for the differential read as an endomorphism of `T_x M`. -/
theorem globalFixedPointIndex_eq_finsum_sign_det [CompactSpace M] {f : C(M, M)}
    (h : ∀ x, f x = x → IsNondegenerateFixedPt I f x) :
    f.globalFixedPointIndex = ∑ᶠ x : {x : M // f x = x},
      (SignType.sign (LinearMap.det (LinearMap.id - fixedPointDerivative I f x)) : ℤ) := by
  have hfin : (fixedPoints f).Finite :=
    finite_fixedPoints_of_isNondegenerateFixedPt f.continuous fun x hx ↦ h x hx
  have hmem (x : M) : x ∈ hfin.toFinset ↔ f x = x := by simp [IsFixedPt]
  have : Finite {x : M // f x = x} := hfin.to_subtype
  have := Fintype.ofFinite {x : M // f x = x}
  rw [globalFixedPointIndex_eq_sum_fixedPointSign I hmem fun x hx ↦ h x ((hmem x).1 hx),
    finsum_eq_sum_of_fintype, Finset.sum_subtype _ hmem]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [(h x x.property).fixedPointSign_eq_sign,
    fixedPointDet_eq_det_id_sub_fixedPointDerivative x.property]

end Retract

/-! ### Invariance under conjugation -/

section Conjugation

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' N : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}

/-- **Invariance of the local fixed-point index under conjugation by a local homeomorphism.** If a
homeomorphism `Φ` from an open neighbourhood `Φ.source` of a fixed point `x` of `f` onto an open
subset of `N` conjugates `f` near `x` to `g`, that is `Φ (f z) = g (Φ z)` for `z` near `x`, then the
local fixed-point index of `g` at `Φ x` is that of `f` at `x`. Neither `Φ` nor the manifolds need to
be smooth, and `Φ` need not preserve orientation. -/
theorem _root_.OpenPartialHomeomorph.localFixedPointIndex_eq_of_eventually_semiconj
    (Φ : OpenPartialHomeomorph M N) {x : M} (hx : x ∈ Φ.source) {f : C(M, M)} {g : C(N, N)}
    (hfx : f x = x) (h : ∀ᶠ z in 𝓝 x, Φ (f z) = g (Φ z)) :
    localFixedPointIndex J g (Φ x) = localFixedPointIndex I f x :=
  chartLocalFixedPointIndex_eq_of_openPartialHomeomorph hfx (mem_chart_source H x) hx
    (mem_chart_source H' (Φ x)) h

/-- **Invariance of the local fixed-point index under conjugation by a homeomorphism.** If a
homeomorphism `Φ : M ≃ₜ N` conjugates `f` to `g`, then the local fixed-point index of `g` at `Φ x`
is that of `f` at `x`, for every `x`. -/
theorem _root_.Homeomorph.localFixedPointIndex_eq_of_semiconj (Φ : M ≃ₜ N) {f : C(M, M)}
    {g : C(N, N)} (h : Semiconj Φ f g) (x : M) :
    localFixedPointIndex J g (Φ x) = localFixedPointIndex I f x := by
  by_cases hfx : f x = x
  · exact Φ.toOpenPartialHomeomorph.localFixedPointIndex_eq_of_eventually_semiconj (mem_univ x) hfx
      (.of_forall h)
  · rw [localFixedPointIndex_of_ne hfx, localFixedPointIndex_of_ne]
    rw [← h x]
    exact Φ.injective.ne hfx

/-- **Invariance of the local fixed-point index under conjugation by a local diffeomorphism.** If a
`C^n` local diffeomorphism `Φ : M → N` at a fixed point `x` of `f` conjugates `f` near `x` to `g`,
that is `Φ (f z) = g (Φ z)` for `z` near `x`, then the local fixed-point index of `g` at `Φ x` is
that of `f` at `x`. This holds whether or not `Φ` preserves orientation. -/
theorem _root_.IsLocalDiffeomorphAt.localFixedPointIndex_eq_of_eventually_semiconj {Φ : M → N}
    {x : M} (hΦ : IsLocalDiffeomorphAt I J n Φ x) {f : C(M, M)} {g : C(N, N)} (hfx : f x = x)
    (h : ∀ᶠ z in 𝓝 x, Φ (f z) = g (Φ z)) :
    localFixedPointIndex J g (Φ x) = localFixedPointIndex I f x := by
  -- On the target of its local inverse `L`, `Φ` is the homeomorphism `L⁻¹`.
  set L := hΦ.localInverse.toOpenPartialHomeomorph
  have hxL : x ∈ L.symm.source := hΦ.localInverse_mem_target
  have hΦL {z : M} (hz : z ∈ L.symm.source) : Φ z = L.symm z := by
    have hLz : hΦ.localInverse (L.symm z) = z := L.right_inv hz
    have h' := hΦ.localInverse_right_inv (L.map_target hz)
    rwa [hLz] at h'
  rw [hΦL hxL]
  refine L.symm.localFixedPointIndex_eq_of_eventually_semiconj hxL hfx ?_
  filter_upwards [h, L.symm.open_source.mem_nhds hxL, f.continuous.continuousAt.preimage_mem_nhds
    (L.symm.open_source.mem_nhds (by rwa [hfx]))] with z hz hzs hfzs
  rwa [← hΦL hzs, ← hΦL hfzs]

end Conjugation

end TauCeti
