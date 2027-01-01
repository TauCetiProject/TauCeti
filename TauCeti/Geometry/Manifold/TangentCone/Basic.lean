/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Analysis.Calculus.TangentCone.TransverseDisc
public import TauCeti.Analysis.Calculus.TransverseIntersection
public import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import Mathlib.Analysis.Calculus.TangentCone.ProperSpace
import TauCeti.Geometry.Manifold.ContMDiff.Groupoid
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Tangent cones of subsets of a manifold, and transverse intersections

The tangent cone `TauCeti.mtangentConeAt I s y` of a subset `s` of a manifold `M` at a point `y` is
Mathlib's `tangentConeAt` of the image of `s` in the preferred extended chart at `y`, taken at the
image of `y`. It lives in the model vector space, which is `TangentSpace I y`. The image of `s` is
intersected with the range of the model, as in `UniqueMDiffWithinAt`. For a normed space modelled
on itself it is the tangent cone of `s` (`TauCeti.mtangentConeAt_eq_tangentConeAt`); for a manifold
with charts in its model space it is read in the preferred chart itself
(`TauCeti.mtangentConeAt_eq_tangentConeAt_chartAt`); read in any other chart around `y`, it is
carried onto the tangent cone in that chart by the derivative of the transition map
(`TauCeti.image_mtangentConeAt_eq_tangentConeAt`). It only depends on `s` near `y`
(`TauCeti.mtangentConeAt_inter_nhds`). The velocity of an integral curve that stays
in `s` lies in it (`IsMIntegralCurveAt.mem_mtangentConeAt`). At an accumulation point of `s` it
contains a nonzero vector when the model space is proper
(`TauCeti.mtangentConeAt_nonempty_of_properSpace`), and at a point that is not an accumulation
point of `s` it is contained in `{0}` (`TauCeti.mtangentConeAt_subset_zero`). On a manifold
without boundary, the tangent cone of a neighbourhood of `y` is the whole model space
(`TauCeti.mtangentConeAt_eq_univ_of_mem_nhds`). The derivative of a map within `s` carries it
into the tangent cone of the image of `s` (`HasMFDerivWithinAt.mapsTo_mtangentConeAt`), so a map
with surjective derivative carries transverse sets to transverse sets
(`HasMFDerivAt.span_mtangentConeAt_image_sup_eq_top`), and when the dimensions agree the tangent
space of the preimage of a set is the preimage of its tangent space
(`HasMFDerivAt.span_mtangentConeAt_preimage_eq_comap`).

For a manifold modelled on a vector space `E` with charts in `E`, a chart of the `C^n` maximal atlas
(`n ≠ 0`) that flattens `s` onto a closed linear subspace `L` near a point `y` of `s` makes the span
of the tangent cone the tangent space of `s` at `y`: it has the dimension of `L`
(`TauCeti.IsSliceChart.finrank_span_mtangentConeAt`). Two such sets `s₁` and `s₂` meet
**transversally** at a common point `y` when their tangent spaces at `y` span `E`. If `E` is a real
or complex Banach space, then the tangent cone of `s₁ ∩ s₂` at `y` equals the intersection of the
tangent spaces; when that intersection is complemented, a chart of the maximal atlas flattens
`s₁ ∩ s₂` near `y` onto it. The same holds for the cut of a flattened set `s` by the level
`g⁻¹ {g y}` of a map `g` into a Banach space that is `C^n` at `y` with surjective differential
there, when the tangent space of `s` and the kernel of that differential span `E`: its tangent cone
equals the intersection of the tangent space of `s` with the kernel, and when `g` is `C^n` on an
open neighbourhood of `y` and that intersection is complemented, the cut is flattened onto it. In
finite dimensions every subspace is closed and complemented.

Transversality can be read in any chart of the maximal atlas
(`TauCeti.span_tangentConeAt_sup_eq_top_of_span_mtangentConeAt_sup_eq_top`); when `s₂` is, near
`y`, the kernel of `π ∘ p` for a chart `p` and a continuous linear map `π`, this says that the
tangent space of the image of `s₁` and the kernel of `π` span the model space
(`TauCeti.span_tangentConeAt_sup_ker_eq_top_of_span_mtangentConeAt_sup_eq_top`). When moreover
`π` is a surjection onto a finite-dimensional space, a flattened set `s₁`
transverse to `s₂` contains a disc through `y` on which `π ∘ p` restricts to a chart: its
derivative at the centre is a section of `π`. When the dimensions are complementary, `s₁` is near
`y` a Lipschitz graph over the target of `π`: its points are determined by their images under
`π ∘ p`.

These are the manifold forms of the transverse-intersection results in
`TauCeti.Analysis.Calculus.TransverseIntersection` and
`TauCeti.Analysis.Calculus.TangentCone.TransverseDisc`, obtained by reading everything in a chart
at `y`.

## Main declarations

* `TauCeti.mtangentConeAt`: the tangent cone of a subset of a manifold, read in the preferred
  chart.
* `TauCeti.mtangentConeAt_inter_nhds`: the tangent cone only depends on the set near the point.
* `TauCeti.mtangentConeAt_congr`: so sets which agree near the point have the same tangent cone.
* `TauCeti.mtangentConeAt_nonempty_of_properSpace`: at an accumulation point of the set, the
  tangent cone contains a nonzero vector.
* `TauCeti.mtangentConeAt_subset_zero`: at a point that is not an accumulation point of the set,
  the tangent cone is contained in `{0}`.
* `TauCeti.mtangentConeAt_eq_univ_of_mem_nhds`, `TauCeti.span_mtangentConeAt_eq_top_of_mem_nhds`:
  the tangent cone of a neighbourhood is the whole model space.
* `IsMIntegralCurveAt.mem_mtangentConeAt`: the velocity of an integral curve lies in the tangent
  cone of every set the curve stays in.
* `HasMFDerivWithinAt.mapsTo_mtangentConeAt`: the derivative of a map within a set maps the
  tangent cone of the set into the tangent cone of its image, and so its span into the span
  (`HasMFDerivWithinAt.map_span_mtangentConeAt_le`).
* `HasMFDerivAt.range_le_span_mtangentConeAt`: on a manifold without boundary, the range of the
  derivative of a map into a set is tangent to that set. For `mfderiv` this needs no
  differentiability (`TauCeti.range_mfderiv_le_span_mtangentConeAt`).
* `HasMFDerivAt.range_le_span_mtangentConeAt_range`: on a manifold without boundary, the range of
  the derivative of a map lies in the tangent space of its range.
* `HasMFDerivAt.span_mtangentConeAt_image_sup_eq_top`: a map with surjective derivative carries
  transverse sets to transverse sets.
* `HasMFDerivAt.span_mtangentConeAt_preimage_eq_comap`: for a map with surjective derivative, the
  tangent space of a preimage is the preimage of the tangent space when the dimensions agree.
* `TauCeti.image_mtangentConeAt_eq_tangentConeAt`: read in another chart, the tangent cone is
  carried onto the tangent cone in that chart by the derivative of the transition map.
* `TauCeti.tangentConeAt_preimage_symm_eq`: read in a chart that flattens a set onto a closed
  subspace `L`, the tangent cone of the set at each of its points is `L`.
* `TauCeti.map_mtangentConeAt_eq_zero`: a linear map that vanishes on a set read in a chart kills
  its tangent cone carried into that chart.
* `TauCeti.IsSliceChart.span_mtangentConeAt_eq_comap`: the tangent space of a flattened set is the
  preimage of the model subspace under the differential of the slice chart, which therefore carries
  it into the model subspace (`TauCeti.IsSliceChart.mfderiv_mem_of_mem_span`).
* `TauCeti.IsSliceChart.finrank_span_mtangentConeAt`: the tangent space of a flattened set has the
  dimension of the model subspace.
* `TauCeti.exists_isSliceChart_inter_of_span_mtangentConeAt_sup_eq_top`: a transverse intersection
  of flattened sets is flattened onto the intersection of their tangent spaces, when that
  intersection is complemented.
* `TauCeti.mtangentConeAt_inter_of_span_mtangentConeAt_sup_eq_top` and its span form
  `TauCeti.span_mtangentConeAt_inter_of_span_mtangentConeAt_sup_eq_top`: the tangent cone of a
  transverse intersection is the intersection of the tangent spaces.
* `TauCeti.exists_isSliceChart_inter_and_span_mtangentConeAt_inter_eq`: both, in a
  finite-dimensional model, where no complement needs to be supplied.
* `TauCeti.span_tangentConeAt_sup_eq_top_of_span_mtangentConeAt_sup_eq_top`: transversality read
  in a chart of the maximal atlas.
* `TauCeti.exists_hasStrictFDerivAt_comp_eq_id_of_span_mtangentConeAt_sup_eq_top`: a flattened set
  transverse to the kernel of a linear surjection read in a chart contains a disc whose derivative
  is a section of the surjection.
* `TauCeti.exists_forall_norm_sub_le_mul_norm_sub_of_span_mtangentConeAt_sup_eq_top`: in
  complementary dimensions, such a flattened set is near the point a Lipschitz graph over the
  target of the surjection.
* `TauCeti.exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top`,
  `TauCeti.mtangentConeAt_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top` and
  `TauCeti.span_mtangentConeAt_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top`: the same
  statements for the cut of a flattened set by a transverse regular level set.
* `TauCeti.exists_isSliceChart_chart_inter_preimage_zero`: the regular zero set of a map read in
  the extended chart at a point is flattened onto the kernel of its derivative, when that kernel is
  complemented.

## References

* V. Guillemin and A. Pollack, *Differential Topology*, Prentice-Hall, 1974, Chapter 1, §5.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

section Defs

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners 𝕜 E H)

/-- The **tangent cone** of a subset `s` of a manifold at a point `y`, read in the preferred
extended chart at `y`: the tangent cone, at the image of `y`, of the image of `s` in that chart,
intersected with the range of the model. It is a subset of the model space `E`, which is the
tangent space `TangentSpace I y`. -/
def mtangentConeAt (s : Set M) (y : M) : Set E :=
  tangentConeAt 𝕜 ((extChartAt I y).symm ⁻¹' s ∩ range I) (extChartAt I y y)

/-- The defining formula of `TauCeti.mtangentConeAt`. -/
theorem mtangentConeAt_def (s : Set M) (y : M) :
    mtangentConeAt I s y =
      tangentConeAt 𝕜 ((extChartAt I y).symm ⁻¹' s ∩ range I) (extChartAt I y y) :=
  (rfl)

variable {I}

/-- The tangent cone is monotone in the set. -/
theorem mtangentConeAt_mono {s t : Set M} (hst : s ⊆ t) (y : M) :
    mtangentConeAt I s y ⊆ mtangentConeAt I t y :=
  tangentConeAt_mono (inter_subset_inter_left _ (preimage_mono hst))

/-- The tangent cone of a set at `y` only depends on the set near `y`: intersecting it with a
neighbourhood of `y` does not change it. This is the manifold form of
`tangentConeAt_inter_nhds`. -/
theorem mtangentConeAt_inter_nhds {s t : Set M} {y : M} (ht : t ∈ 𝓝 y) :
    mtangentConeAt I (s ∩ t) y = mtangentConeAt I s y := by
  have h := nhdsWithin_inter_of_mem'
    (extChartAt_preimage_mem_nhdsWithin (I := I) (s := s) (mem_nhdsWithin_of_mem_nhds ht))
  rw [mtangentConeAt_def, mtangentConeAt_def, ← tangentConeAt_congr h, preimage_inter,
    inter_right_comm]

/-- Two sets which agree near `y` have the same tangent cone at `y`. -/
theorem mtangentConeAt_congr {s t : Set M} {y : M} (h : s =ᶠ[𝓝 y] t) :
    mtangentConeAt I s y = mtangentConeAt I t y := by
  obtain ⟨u, hu, hst⟩ := (eventuallyEqSet_iff.1 h).exists_mem
  rw [← mtangentConeAt_inter_nhds hu, ← mtangentConeAt_inter_nhds (s := t) hu]
  congr 1
  ext z
  exact and_congr_left (hst z)

/-- For a normed space modelled on itself, the tangent cone of a subset is its tangent cone in the
usual sense. -/
@[simp]
theorem mtangentConeAt_eq_tangentConeAt (s : Set E) (y : E) :
    mtangentConeAt 𝓘(𝕜, E) s y = tangentConeAt 𝕜 s y := by
  simp [mtangentConeAt_def]

/-- **At a non-isolated point the tangent cone is nontrivial.** If the model space is proper and
`y` is an accumulation point of `s`, then the tangent cone of `s` at `y` contains a nonzero vector.
This is the manifold form of `tangentConeAt_nonempty_of_properSpace`. -/
theorem mtangentConeAt_nonempty_of_properSpace [ProperSpace E] {s : Set M} {y : M}
    (hy : AccPt y (𝓟 s)) : (mtangentConeAt I s y ∩ {0}ᶜ).Nonempty := by
  rw [mtangentConeAt_def]
  refine tangentConeAt_nonempty_of_properSpace (accPt_iff_frequently.2 ?_)
  -- The points of `s` near `y`, other than `y`, are read in the chart at `y` as distinct points.
  refine (continuousAt_extChartAt (I := I) y).tendsto.frequently_map _ (fun w hw ↦ ?_)
    ((accPt_iff_frequently.1 hy).and_eventually (extChartAt_source_mem_nhds (I := I) y))
  obtain ⟨⟨hwy, hws⟩, hwsrc⟩ := hw
  exact ⟨fun h ↦ hwy ((extChartAt I y).injOn hwsrc (mem_extChartAt_source y) h),
    by rw [mem_preimage, (extChartAt I y).left_inv hwsrc]; exact hws,
    extChartAt_target_subset_range y ((extChartAt I y).map_source hwsrc)⟩

/-- **At an isolated point the tangent cone contains no nonzero vector.** If `y` is not an
accumulation point of `s`, then the tangent cone of `s` at `y` is contained in `{0}`, and it may
be empty. This is the manifold form of `tangentConeAt_subset_zero`. For `s = {y}` the cone is
exactly `{0}`: see `TauCeti.mtangentConeAt_singleton` in
`TauCeti.Geometry.Manifold.TangentCone.Singleton`. -/
theorem mtangentConeAt_subset_zero {s : Set M} {y : M} (hy : ¬AccPt y (𝓟 s)) :
    mtangentConeAt I s y ⊆ {0} := by
  rw [mtangentConeAt_def]
  refine tangentConeAt_subset_zero fun hacc ↦ hy (accPt_iff_frequently.2 ?_)
  -- Near the image of `y`, a point of the model range is in the target of the chart, where the
  -- inverse chart is injective, so a point of the chart image of `s` other than the image of `y`
  -- is sent to a point of `s` other than `y`.
  have ht := (continuousAt_extChartAt_symm (I := I) y).tendsto
  rw [extChartAt_to_inv] at ht
  refine ht.frequently_map _ (fun w hw ↦ ?_) ((accPt_iff_frequently.1 hacc).and_eventually
    (mem_nhdsWithin_iff_eventually.1 (extChartAt_target_mem_nhdsWithin (I := I) y)))
  obtain ⟨⟨hwy, hws, hwI⟩, hwt⟩ := hw
  refine ⟨fun hw ↦ hwy ?_, hws⟩
  rw [← (extChartAt I y).right_inv (hwt hwI), hw]

end Defs

section Nhds

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners 𝕜 E H}
  [I.Boundaryless] {s : Set M} {y : M}

/-- **The tangent cone of a neighbourhood is everything.** On a manifold without boundary, the
tangent cone of a neighbourhood of `y` at `y` is the whole model space. -/
theorem mtangentConeAt_eq_univ_of_mem_nhds (hs : s ∈ 𝓝 y) :
    mtangentConeAt I s y = univ := by
  rw [mtangentConeAt_def, I.range_eq_univ, inter_univ]
  exact tangentConeAt_of_mem_nhds (extChartAt_preimage_mem_nhds hs)

/-- The tangent cone of a neighbourhood of `y` spans the whole tangent space at `y`. -/
theorem span_mtangentConeAt_eq_top_of_mem_nhds (hs : s ∈ 𝓝 y) :
    Submodule.span 𝕜 (mtangentConeAt I s y) = ⊤ := by
  rw [mtangentConeAt_eq_univ_of_mem_nhds hs, Submodule.span_univ]

end Nhds

end TauCeti

/-- **The velocity of an integral curve is tangent to the sets it stays in.** If `γ` is an integral
curve of `v` near `t₀` and `γ t ∈ s` for all `t` near `t₀`, then `v (γ t₀)` lies in the tangent cone
of `s` at `γ t₀`. -/
theorem IsMIntegralCurveAt.mem_mtangentConeAt {E H M : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {t₀ : ℝ}
    {s : Set M}
    (hγ : IsMIntegralCurveAt γ v t₀) (hs : ∀ᶠ t in 𝓝 t₀, γ t ∈ s) :
    v (γ t₀) ∈ TauCeti.mtangentConeAt I s (γ t₀) := by
  have hd := hγ.eventually_hasDerivAt.self_of_nhds.congr_deriv
    (tangentCoordChange_self (I := I) (mem_extChartAt_source (γ t₀)))
  have hsrc : ∀ᶠ t in 𝓝 t₀, γ t ∈ (extChartAt I (γ t₀)).source :=
    hγ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
  have := hd.mem_tangentConeAt (S := (extChartAt I (γ t₀)).symm ⁻¹' s ∩ range I) <|
    (hs.and hsrc).mono fun t ht ↦
      ⟨by rw [mem_preimage, Function.comp_apply, (extChartAt I (γ t₀)).left_inv ht.2]; exact ht.1,
        by simp⟩
  rw [TauCeti.mtangentConeAt_def]
  exact this

/-- **The differential maps tangent cones into tangent cones.** If `f` has derivative `f'` at `x`
within `s`, then `f'` maps the tangent cone of `s` at `x` into the tangent cone of `f '' s` at
`f x`. This is the manifold form of `HasFDerivWithinAt.mapsTo_tangent_cone`. -/
theorem HasMFDerivWithinAt.mapsTo_mtangentConeAt {𝕜 E H M E' H' M' : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {f : M → M'} {s : Set M} {x : M}
    {f' : TangentSpace I x →L[𝕜] TangentSpace I' (f x)} (h : HasMFDerivWithinAt I I' f s x f') :
    MapsTo f' (TauCeti.mtangentConeAt I s x : Set E)
      (TauCeti.mtangentConeAt I' (f '' s) (f x) : Set E') := by
  let φ := extChartAt I x
  let ψ := extChartAt I' (f x)
  let S := φ.symm ⁻¹' s ∩ range I
  -- Near `φ x`, the points of `S` are sent by `f ∘ φ.symm` into the source of `ψ`.
  let T := φ.symm ⁻¹' (f ⁻¹' ψ.source)
  have hT : 𝓝[S] (φ x) = 𝓝[S ∩ T] (φ x) :=
    nhdsWithin_restrict'' S <| extChartAt_preimage_mem_nhdsWithin <|
      h.1.preimage_mem_nhdsWithin (extChartAt_source_mem_nhds (f x))
  have himage : writtenInExtChartAt I I' x f '' (S ∩ T) ⊆ ψ.symm ⁻¹' (f '' s) ∩ range I' := by
    rintro _ ⟨w, ⟨⟨hws, -⟩, hwT⟩, rfl⟩
    exact ⟨⟨φ.symm w, hws, (ψ.left_inv hwT).symm⟩,
      extChartAt_target_subset_range (f x) (ψ.map_source hwT)⟩
  have hx : writtenInExtChartAt I I' x f (φ x) = ψ (f x) := by
    simp only [writtenInExtChartAt, Function.comp_apply, φ, ψ, extChartAt_to_inv]
  intro v hv
  rw [TauCeti.mtangentConeAt_def, tangentConeAt_congr hT] at hv
  rw [TauCeti.mtangentConeAt_def, ← hx]
  have hmaps := (h.2.mono inter_subset_left).mapsTo_tangent_cone hv
  -- The chart derivative in `h.2` is `f'` conjugated by the casts `tangentSpaceCastModel`,
  -- which are the identity map, so it sends `v` to `f' v`.
  have hcast : ((tangentSpaceCastModel I' (f x) : TangentSpace I' (f x) →L[𝕜] E') ∘L f' ∘L
      ((tangentSpaceCastModel I x).symm : E →L[𝕜] TangentSpace I x)) v = f' v := rfl
  rw [hcast] at hmaps
  exact tangentConeAt_mono himage hmaps

/-- **The differential maps tangent spaces into tangent spaces.** If `f` has derivative `f'` at `x`
within `s`, then `f'` maps the span of the tangent cone of `s` at `x` into the span of the tangent
cone of `f '' s` at `f x`. -/
theorem HasMFDerivWithinAt.map_span_mtangentConeAt_le {𝕜 E H M E' H' M' : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {f : M → M'} {s : Set M} {x : M}
    {f' : TangentSpace I x →L[𝕜] TangentSpace I' (f x)} (h : HasMFDerivWithinAt I I' f s x f') :
    (Submodule.span 𝕜 (TauCeti.mtangentConeAt I s x)).map (f'.toLinearMap : E →ₗ[𝕜] E') ≤
      Submodule.span 𝕜 (TauCeti.mtangentConeAt I' (f '' s) (f x)) := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun v hv ↦ ?_)
  exact Submodule.subset_span (R := 𝕜) (M := E') (h.mapsTo_mtangentConeAt hv)

/-- **The differential of a map into a set is tangent to it.** If `f` sends the points near `x`,
a point of a manifold without boundary, into `s`, then the range of its derivative `f'` at `x` lies
in the tangent space of `s` at `f x`, the span of the tangent cone. -/
theorem HasMFDerivAt.range_le_span_mtangentConeAt {𝕜 E H M E' H' M' : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'}
    {x : M} {s : Set M'} {f' : TangentSpace I x →L[𝕜] TangentSpace I' (f x)}
    (h : HasMFDerivAt I I' f x f') (hs : ∀ᶠ z in 𝓝 x, f z ∈ s) :
    LinearMap.range (f'.toLinearMap : E →ₗ[𝕜] E') ≤
      Submodule.span 𝕜 (TauCeti.mtangentConeAt I' s (f x)) := by
  rintro _ ⟨v, rfl⟩
  replace hs : f ⁻¹' s ∈ 𝓝 x := hs
  -- Every vector is tangent to the neighbourhood `f ⁻¹' s` of `x`.
  have hv : v ∈ TauCeti.mtangentConeAt I (f ⁻¹' s) x := by
    rw [TauCeti.mtangentConeAt_eq_univ_of_mem_nhds hs]
    exact mem_univ v
  exact Submodule.subset_span (R := 𝕜) (M := E') <|
    TauCeti.mtangentConeAt_mono (image_preimage_subset f s) (f x)
      (h.hasMFDerivWithinAt.mapsTo_mtangentConeAt hv)

/-- **The range of `mfderiv` of a map into a set is tangent to it.** If `f` sends the points near
`x`, a point of a manifold without boundary, into `s`, then the range of `mfderiv I I' f x` lies in
the tangent space of `s` at `f x`. This holds also where `f` is not differentiable, since `mfderiv`
is zero there. -/
theorem TauCeti.range_mfderiv_le_span_mtangentConeAt {𝕜 E H M E' H' M' : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'}
    {x : M} {s : Set M'} (hs : ∀ᶠ z in 𝓝 x, f z ∈ s) :
    LinearMap.range ((mfderiv I I' f x).toLinearMap : E →ₗ[𝕜] E') ≤
      Submodule.span 𝕜 (TauCeti.mtangentConeAt I' s (f x)) := by
  by_cases hf : MDifferentiableAt I I' f x
  · exact hf.hasMFDerivAt.range_le_span_mtangentConeAt hs
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf]
    exact (LinearMap.range_zero (R := 𝕜) (M := E) (M₂ := E')).le.trans
      (bot_le (α := Submodule 𝕜 E'))

/-- **The differential is tangent to the range.** If `f` has derivative `f'` at a point `x` of a
manifold without boundary, then the range of `f'` lies in the span of the tangent cone of the
range of `f` at `f x`. -/
theorem HasMFDerivAt.range_le_span_mtangentConeAt_range {𝕜 E H M E' H' M' : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'}
    {x : M} {f' : TangentSpace I x →L[𝕜] TangentSpace I' (f x)} (h : HasMFDerivAt I I' f x f') :
    LinearMap.range (f'.toLinearMap : E →ₗ[𝕜] E') ≤
      Submodule.span 𝕜 (TauCeti.mtangentConeAt I' (range f) (f x)) :=
  h.range_le_span_mtangentConeAt (.of_forall mem_range_self)

/-- **Surjective differentials carry transverse sets to transverse sets.** If `f` has a surjective
derivative `f'` at `x`, and the tangent cones of `s` and `t` at `x` span the tangent space, then
the tangent cones of `f '' s` and `f '' t` at `f x` span the tangent space. For instance, a
diffeomorphism carries a transverse intersection to a transverse intersection. -/
theorem HasMFDerivAt.span_mtangentConeAt_image_sup_eq_top {𝕜 E H M E' H' M' : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] {f : M → M'} {x : M}
    {f' : TangentSpace I x →L[𝕜] TangentSpace I' (f x)} (hf : HasMFDerivAt I I' f x f')
    (hf' : Function.Surjective f') {s t : Set M}
    (h : Submodule.span 𝕜 (TauCeti.mtangentConeAt I s x) ⊔
      Submodule.span 𝕜 (TauCeti.mtangentConeAt I t x) = ⊤) :
    Submodule.span 𝕜 (TauCeti.mtangentConeAt I' (f '' s) (f x)) ⊔
      Submodule.span 𝕜 (TauCeti.mtangentConeAt I' (f '' t) (f x)) = ⊤ := by
  -- The tangent spaces are the model spaces, so `f'` is a linear map `E → E'`.
  let F : E →ₗ[𝕜] E' := f'.toLinearMap
  have hF : (⊤ : Submodule 𝕜 E).map F = ⊤ := by
    rw [Submodule.map_top]
    exact LinearMap.range_eq_top.2 hf'
  refine eq_top_iff.2 (hF.symm.le.trans ?_)
  rw [← h, Submodule.map_sup]
  exact sup_le_sup (hf.hasMFDerivWithinAt.map_span_mtangentConeAt_le (s := s))
    (hf.hasMFDerivWithinAt.map_span_mtangentConeAt_le (s := t))

/-- **The tangent space of a preimage under a submersion.** If `f` has a surjective derivative `f'`
at `x`, then `f'` maps the tangent space of `f ⁻¹' s` at `x` into the tangent space of `s` at
`f x`. When the dimensions are right, so that the codimensions of the two tangent spaces agree, the
first is the preimage of the second under `f'`. -/
theorem HasMFDerivAt.span_mtangentConeAt_preimage_eq_comap {𝕜 E H M E' H' M' : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E'] [TopologicalSpace H']
    {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M'] {f : M → M'}
    {x : M} {f' : TangentSpace I x →L[𝕜] TangentSpace I' (f x)} (hf : HasMFDerivAt I I' f x f')
    (hf' : Function.Surjective f') {s : Set M'}
    (hdim : Module.finrank 𝕜 (Submodule.span 𝕜 (TauCeti.mtangentConeAt I (f ⁻¹' s) x)) +
        Module.finrank 𝕜 E' =
      Module.finrank 𝕜 (Submodule.span 𝕜 (TauCeti.mtangentConeAt I' s (f x))) +
        Module.finrank 𝕜 E) :
    Submodule.span 𝕜 (TauCeti.mtangentConeAt I (f ⁻¹' s) x) =
      (Submodule.span 𝕜 (TauCeti.mtangentConeAt I' s (f x))).comap f'.toLinearMap := by
  -- Read `f'` as a linear map between the model spaces, so that both sides are subspaces of `E`.
  let g : E →ₗ[𝕜] E' := f'.toLinearMap
  have hg : Function.Surjective g := hf'
  change _ = Submodule.comap g _
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 fun v hv ↦ ?_) ?_
  · -- `f'` maps the tangent cone of `f ⁻¹' s` into the tangent cone of `f '' (f ⁻¹' s) ⊆ s`.
    exact Submodule.subset_span (TauCeti.mtangentConeAt_mono (image_preimage_subset f s) _
      (hf.hasMFDerivWithinAt.mapsTo_mtangentConeAt hv))
  · -- The kernel of `f'` has dimension `dim E - dim E'`.
    have hker := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hg, finrank_top] at hker
    rw [LinearMap.finrank_comap_of_surjective hg]
    omega

namespace TauCeti

section ModelSpace

variable {𝕜 E M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace M] [ChartedSpace E M] {s : Set M} {y : M}

/-- For a manifold modelled on a vector space `E` with charts in `E`, the tangent cone of `s` at `y`
is the tangent cone of the image of `s` under the preferred chart at `y`. -/
theorem mtangentConeAt_eq_tangentConeAt_chartAt (s : Set M) (y : M) :
    mtangentConeAt 𝓘(𝕜, E) s y = tangentConeAt 𝕜 ((chartAt E y).symm ⁻¹' s) (chartAt E y y) := by
  have hs : (extChartAt 𝓘(𝕜, E) y).symm ⁻¹' s ∩ range 𝓘(𝕜, E) = (chartAt E y).symm ⁻¹' s := by
    ext z
    simp
  rw [mtangentConeAt_def, hs]
  simp

/-- The preferred chart at `y` sends a point `y` of `s` into the chart image of `s`. -/
private theorem chartAt_self_mem_preimage (hys : y ∈ s) :
    chartAt E y y ∈ (chartAt E y).symm ⁻¹' s := by
  rwa [mem_preimage, (chartAt E y).left_inv (mem_chart_source E y)]

end ModelSpace

section SliceChart

variable {𝕜 E M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace M] [ChartedSpace E M] {n : ℕ∞ω}
  {q : OpenPartialHomeomorph M E} {L : Submodule 𝕜 E} {s : Set M} {y : M}

/-- **Chart invariance of the tangent cone.** Let `q` be a chart around `y` and `A` the derivative
at the image of `y` of the transition map from the preferred chart at `y` to `q`. Then `A` maps the
tangent cone of `s` at `y` onto the tangent cone of `s` read in `q`. When `q` is in the maximal
atlas, such an `A` exists by `TauCeti.contDiffAt_symm_trans_of_mem_maximalAtlas` and
`OpenPartialHomeomorph.exists_hasFDerivAt_of_chart`. -/
theorem image_mtangentConeAt_eq_tangentConeAt (hy : y ∈ q.source) {A : E ≃L[𝕜] E}
    (hA : HasFDerivAt ((chartAt E y).symm.trans q) (A : E →L[𝕜] E) (chartAt E y y)) :
    A '' mtangentConeAt 𝓘(𝕜, E) s y = tangentConeAt 𝕜 (q.symm ⁻¹' s) (q y) := by
  set e := (chartAt E y).symm.trans q
  have hy' : chartAt E y y ∈ e.source := by simp [e, hy, mem_chart_source]
  have hey : e (chartAt E y y) = q y := by simp [e, mem_chart_source]
  have ht : e.target ∈ 𝓝 (q y) := hey ▸ e.open_target.mem_nhds (e.map_source hy')
  have hs : e.symm ⁻¹' ((chartAt E y).symm ⁻¹' s) ∩ e.target = q.symm ⁻¹' s ∩ e.target := by
    ext w
    simp only [mem_inter_iff, mem_preimage, e, OpenPartialHomeomorph.trans_target,
      OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_target, Function.comp_apply]
    constructor
    · rintro ⟨hw, hwt, hwc⟩
      exact ⟨by rwa [(chartAt E y).left_inv hwc] at hw, hwt, hwc⟩
    · rintro ⟨hw, hwt, hwc⟩
      exact ⟨by rwa [(chartAt E y).left_inv hwc], hwt, hwc⟩
  rw [mtangentConeAt_eq_tangentConeAt_chartAt,
    image_tangentConeAt_eq_tangentConeAt_preimage_symm hy' hA, hey, ← tangentConeAt_inter_nhds ht,
    hs, tangentConeAt_inter_nhds ht]

omit [ChartedSpace E M] in
/-- If a chart `q` flattens `s` onto a subspace `L`, the tangent cone of `s` read in `q` at a point
`y` of `s` contains `L`. -/
private theorem subset_tangentConeAt_preimage_symm (hs : IsSliceChart q (L : Set E) s)
    (hy : y ∈ q.source) (hys : y ∈ s) : (L : Set E) ⊆ tangentConeAt 𝕜 (q.symm ⁻¹' s) (q y) := by
  intro v hv
  have hc : Tendsto (fun c : 𝕜 ↦ q y + c • v) (𝓝[≠] 0) (𝓝 (q y)) := by
    have h : ContinuousAt (fun c : 𝕜 ↦ q y + c • v) 0 := by fun_prop
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[≠] (0 : 𝕜)) (c := id) tendsto_id ?_
  filter_upwards [hc (q.open_target.mem_nhds (q.map_source hy))] with c hct
  rw [mem_preimage] at hct ⊢
  rw [id, isSliceChart_iff.1 hs _ (q.map_target hct), q.right_inv hct]
  exact L.add_mem ((isSliceChart_iff.1 hs y hy).1 hys) (L.smul_mem c hv)

omit [ChartedSpace E M] in
/-- If a chart `q` flattens `s` onto a closed subspace `L`, the tangent cone of `s` read in `q` at
a point `y` of `s` is `L`. -/
theorem tangentConeAt_preimage_symm_eq (hs : IsSliceChart q (L : Set E) s)
    (hL : IsClosed (L : Set E)) (hy : y ∈ q.source) (hys : y ∈ s) :
    tangentConeAt 𝕜 (q.symm ⁻¹' s) (q y) = L := by
  have ht : q.target ∈ 𝓝 (q y) := q.open_target.mem_nhds (q.map_source hy)
  have hset : q.symm ⁻¹' s ∩ q.target = (L : Set E) ∩ q.target := by
    ext w
    refine and_congr_left fun hw ↦ ?_
    rw [mem_preimage, isSliceChart_iff.1 hs _ (q.map_target hw), q.right_inv hw, SetLike.mem_coe]
  rw [← tangentConeAt_inter_nhds ht, hset, tangentConeAt_inter_nhds ht,
    L.tangentConeAt_eq hL ((isSliceChart_iff.1 hs y hy).1 hys)]

/-- If `P ∘ q` vanishes on `s` near a point `y` of `s`, then `P` kills the tangent cone of `s`
at `y`, carried into the chart `q` by the derivative `A` of the transition map. -/
theorem map_mtangentConeAt_eq_zero {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {P : E →L[𝕜] G} {A : E ≃L[𝕜] E}
    (hA : HasFDerivAt ((chartAt E y).symm.trans q) (A : E →L[𝕜] E) (chartAt E y y))
    (hy : y ∈ q.source) (hys : y ∈ s) (hsP : ∀ᶠ w in 𝓝 y, w ∈ s → P (q w) = 0) {u : E}
    (hu : u ∈ mtangentConeAt 𝓘(𝕜, E) s y) :
    P (A u) = 0 := by
  have hu' : A u ∈ tangentConeAt 𝕜 (q.symm ⁻¹' s) (q y) :=
    image_mtangentConeAt_eq_tangentConeAt hy hA ▸ mem_image_of_mem _ hu
  -- Near `q y`, the image of `s` in the chart lies in `ker P`.
  have hN : {w | (q.symm w ∈ s → P (q (q.symm w)) = 0) ∧ w ∈ q.target} ∈ 𝓝 (q y) := by
    have hlim : Tendsto q.symm (𝓝 (q y)) (𝓝 y) := by
      have h := (q.continuousAt_symm (q.map_source hy)).tendsto
      rwa [q.left_inv hy] at h
    exact (hlim.eventually hsP).and (q.open_target.mem_nhds (q.map_source hy))
  have hsub : q.symm ⁻¹' s ∩ {w | (q.symm w ∈ s → P (q (q.symm w)) = 0) ∧ w ∈ q.target} ⊆
      (LinearMap.ker (P : E →ₗ[𝕜] G) : Set E) := by
    rintro w ⟨hw, hw₁, hw₂⟩
    simpa [q.right_inv hw₂] using hw₁ hw
  have hqy : q y ∈ LinearMap.ker (P : E →ₗ[𝕜] G) := by simpa using hsP.self_of_nhds hys
  rw [← tangentConeAt_inter_nhds hN] at hu'
  have h := tangentConeAt_mono hsub hu'
  rwa [Submodule.tangentConeAt_eq _ P.isClosed_ker hqy] at h

omit [ChartedSpace E M] in
/-- A chart `q` that flattens `s` onto `L`, read in a `C^n`-compatible chart `p` around a point `y`
of its source: the transition map from `p` to `q` is a `C^n` chart of the model space, with `C^n`
inverse, that flattens the image of `s` onto `L`, and the image of `y` is in its source. -/
private theorem isSliceChart_symm_trans {p : OpenPartialHomeomorph M E}
    (hpq : p.symm.trans q ∈ contDiffGroupoid n 𝓘(𝕜, E))
    (hs : IsSliceChart q (L : Set E) s) (hyp : y ∈ p.source) (hy : y ∈ q.source) :
    p y ∈ (p.symm.trans q).source ∧
      (∀ z ∈ (p.symm.trans q).source, ContDiffAt 𝕜 n (p.symm.trans q) z) ∧
      (∀ z ∈ (p.symm.trans q).target, ContDiffAt 𝕜 n (p.symm.trans q).symm z) ∧
      IsSliceChart (p.symm.trans q) (L : Set E) (p.symm ⁻¹' s) := by
  refine ⟨?_, fun z hz ↦ contDiffAt_of_mem_contDiffGroupoid hpq hz,
    fun z hz ↦ contDiffAt_of_mem_contDiffGroupoid ((contDiffGroupoid n 𝓘(𝕜, E)).symm hpq) hz,
    isSliceChart_iff.2 fun z hz ↦ ?_⟩
  · simp [hy, hyp]
  · rw [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage] at hz
    rw [mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    exact isSliceChart_iff.1 hs _ hz.2

/-- The case of `isSliceChart_symm_trans` in which the first chart is the preferred chart at `y`,
and `q` is in the maximal atlas. -/
private theorem isSliceChart_chartAt_symm_trans (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hs : IsSliceChart q (L : Set E) s) (hy : y ∈ q.source) :
    chartAt E y y ∈ ((chartAt E y).symm.trans q).source ∧
      (∀ z ∈ ((chartAt E y).symm.trans q).source,
        ContDiffAt 𝕜 n ((chartAt E y).symm.trans q) z) ∧
      (∀ z ∈ ((chartAt E y).symm.trans q).target,
        ContDiffAt 𝕜 n ((chartAt E y).symm.trans q).symm z) ∧
      IsSliceChart ((chartAt E y).symm.trans q) (L : Set E) ((chartAt E y).symm ⁻¹' s) :=
  isSliceChart_symm_trans (hq _ (chart_mem_atlas E y)).2 hs (mem_chart_source E y) hy

/-- A chart `e` of the model space flattening the image of a set `s` in the preferred chart at `y`,
`C^n` with `C^n` inverse, gives a chart of the maximal atlas flattening `s`, as soon as the maximal
atlas contains a chart `q` around `y`. It is the preferred chart, restricted to the source of `q`,
followed by `e`. -/
private theorem exists_isSliceChart_of_chartAt (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hy : y ∈ q.source) {e : OpenPartialHomeomorph E E} (hye : chartAt E y y ∈ e.source)
    (hC : ∀ z ∈ e.source, ContDiffAt 𝕜 n e z) (hCs : ∀ z ∈ e.target, ContDiffAt 𝕜 n e.symm z)
    (he : IsSliceChart e (L : Set E) ((chartAt E y).symm ⁻¹' s)) :
    ∃ q' : OpenPartialHomeomorph M E, y ∈ q'.source ∧
      q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M ∧ IsSliceChart q' (L : Set E) s := by
  let G := contDiffGroupoid n 𝓘(𝕜, E)
  -- The map `g` that reads the preferred chart followed by `e` in the chart `q`.
  set g := (q.symm.trans (chartAt E y)).trans e
  have hg : g ∈ G := G.trans (hq _ (chart_mem_atlas E y)).1 (mem_contDiffGroupoid_iff_contDiffOn.2
    ⟨fun z hz ↦ (hC z hz).contDiffWithinAt, fun z hz ↦ (hCs z hz).contDiffWithinAt⟩)
  refine ⟨q.trans g, ?_, fun p hp ↦ ⟨?_, ?_⟩, isSliceChart_iff.2 fun z hz ↦ ?_⟩
  · simp [g, hy, hye, mem_chart_source]
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc]
    exact G.trans (G.symm hg) (hq p hp).1
  · rw [← OpenPartialHomeomorph.trans_assoc]
    exact G.trans (hq p hp).2 hg
  · have hzq : z ∈ q.source := hz.1
    simp only [g, OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.coe_trans, Function.comp_apply, q.left_inv hzq] at hz ⊢
    rw [← isSliceChart_iff.1 he _ hz.2.2, mem_preimage, (chartAt E y).left_inv hz.2.1.2]

/-- **The tangent space of a flattened set.** If a chart `q` of the maximal atlas flattens `s`
onto a closed subspace `L` near a point `y` of `s`, then the span of the tangent cone of `s` at `y`
has the dimension of `L`. -/
theorem IsSliceChart.finrank_span_mtangentConeAt (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hs : IsSliceChart q (L : Set E) s)
    (hL : IsClosed (L : Set E)) (hy : y ∈ q.source) (hys : y ∈ s) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y)) = Module.finrank 𝕜 L := by
  obtain ⟨hy', -, -, he⟩ := isSliceChart_chartAt_symm_trans hq hs hy
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans_of_mem_atlas hn (chart_mem_atlas E y) hq hy'
  rw [mtangentConeAt_eq_tangentConeAt_chartAt]
  exact he.finrank_span_tangentConeAt hL hy' (chartAt_self_mem_preimage hys) hA

/-- **The tangent space of a flattened set, read in the slice chart.** If a chart `q` of the
maximal atlas flattens `s` onto a closed subspace `L` near a point `y` of `s`, then the span of the
tangent cone of `s` at `y` is the preimage of `L` under the differential of `q` at `y`; the tangent
cone is already this subspace. -/
theorem IsSliceChart.span_mtangentConeAt_eq_comap (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hs : IsSliceChart q (L : Set E) s)
    (hL : IsClosed (L : Set E)) (hy : y ∈ q.source) (hys : y ∈ s) :
    Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) =
      L.comap (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q y).toLinearMap := by
  obtain ⟨hy', -, -, -⟩ := isSliceChart_chartAt_symm_trans hq hs hy
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans_of_mem_atlas hn (chart_mem_atlas E y) hq hy'
  have himg := image_mtangentConeAt_eq_tangentConeAt (s := s) hy hA
  rw [tangentConeAt_preimage_symm_eq hs hL hy hys] at himg
  rw [OpenPartialHomeomorph.coe_trans] at hA
  rw [(hasMFDerivAt_iff_hasFDerivAt_comp_chartAt_symm.2 hA).mfderiv,
    ← A.injective.preimage_image (mtangentConeAt 𝓘(𝕜, E) s y), himg]
  exact Submodule.span_eq (L.comap ((A : E →L[𝕜] E) : E →ₗ[𝕜] E))

/-- If a chart `q` flattens `s` onto a closed subspace `L` near a point `y` of `s`, then the
differential of `q` at `y` carries the tangent space of `s` at `y` into `L`. The chart need
not be in the maximal atlas: where it is not differentiable, `mfderiv` is zero. -/
theorem IsSliceChart.mfderiv_mem_of_mem_span (hs : IsSliceChart q (L : Set E) s)
    (hL : IsClosed (L : Set E)) (hy : y ∈ q.source) (hys : y ∈ s) {τ : TangentSpace 𝓘(𝕜, E) y}
    (hτ : τ ∈ Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y)) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q y τ ∈ L := by
  by_cases hd : MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, E) q y
  swap
  · rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    exact L.zero_mem
  have hle : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) ≤
      L.comap (mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) q y).toLinearMap := by
    refine Submodule.span_le.2 fun v hv ↦ ?_
    rw [← mtangentConeAt_inter_nhds (q.open_source.mem_nhds hy)] at hv
    have himg : q '' (s ∩ q.source) ⊆ L :=
      image_subset_iff.2 fun z hz ↦ (isSliceChart_iff.1 hs z hz.2).1 hz.1
    have hv' := hd.hasMFDerivAt.hasMFDerivWithinAt.mapsTo_mtangentConeAt hv
    rw [mtangentConeAt_eq_tangentConeAt] at hv'
    replace hv' := tangentConeAt_mono himg hv'
    rwa [L.tangentConeAt_eq hL ((isSliceChart_iff.1 hs y hy).1 hys)] at hv'
  exact hle hτ

/-- **Sets flattened by one chart onto spanning subspaces are transverse.** If a single chart `q`
of the maximal atlas flattens `s₁` onto a subspace `L₁` and `s₂` onto a subspace `L₂` near a common
point `y`, and `L₁` and `L₂` span the model space, then the tangent spaces of `s₁` and `s₂` at `y`
span the model space. -/
theorem IsSliceChart.span_mtangentConeAt_sup_eq_top (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) {L₁ L₂ : Submodule 𝕜 E} {s₁ s₂ : Set M}
    (h₁ : IsSliceChart q (L₁ : Set E) s₁) (h₂ : IsSliceChart q (L₂ : Set E) s₂)
    (hy : y ∈ q.source) (hy₁ : y ∈ s₁) (hy₂ : y ∈ s₂) (hL : L₁ ⊔ L₂ = ⊤) :
    Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊔
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) = ⊤ := by
  have hy' : chartAt E y y ∈ ((chartAt E y).symm.trans q).source := by
    simp [hy, mem_chart_source]
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans_of_mem_atlas hn (chart_mem_atlas E y) hq hy'
  -- The inverse of the derivative of the transition map carries each `Lᵢ` into the tangent cone.
  have key {L : Submodule 𝕜 E} {s : Set M} (hs : IsSliceChart q (L : Set E) s) (hys : y ∈ s) :
      L.map (A.symm : E →ₗ[𝕜] E) ≤ Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ : v ∈ A '' mtangentConeAt 𝓘(𝕜, E) s y :=
      image_mtangentConeAt_eq_tangentConeAt (s := s) hy hA ▸
        subset_tangentConeAt_preimage_symm hs hy hys hv
    exact Submodule.subset_span (by simpa using hw)
  refine eq_top_iff.2 (le_trans ?_ (sup_le_sup (key h₁ hy₁) (key h₂ hy₂)))
  rw [← Submodule.map_sup, hL, Submodule.map_top, LinearMap.range_eq_top.2 A.symm.surjective]

end SliceChart

section Transverse

variable {𝕜 E M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [CompleteSpace E] [TopologicalSpace M] [ChartedSpace E M] {n : ℕ∞ω}
  {q₁ q₂ : OpenPartialHomeomorph M E} {L₁ L₂ : Submodule 𝕜 E}
  {s₁ s₂ : Set M} {y : M}

/-- **A transverse intersection of embedded submanifolds is an embedded submanifold.** Let charts
`q₁` and `q₂` of the `C^n` maximal atlas (`n ≠ 0`) flatten `s₁` and `s₂` onto closed subspaces near
`y`. If the tangent spaces of `s₁` and `s₂` at `y` span the model space and their intersection is
complemented, then a chart of the maximal atlas flattens `s₁ ∩ s₂` near `y` onto that
intersection. -/
theorem exists_isSliceChart_inter_of_span_mtangentConeAt_sup_eq_top (hn : n ≠ 0)
    (hq₁ : q₁ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hq₂ : q₂ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (h₁ : IsSliceChart q₁ (L₁ : Set E) s₁) (h₂ : IsSliceChart q₂ (L₂ : Set E) s₂)
    (hy₁ : y ∈ q₁.source) (hy₂ : y ∈ q₂.source)
    (htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊔
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) = ⊤)
    (hL₁ : IsClosed (L₁ : Set E)) (hL₂ : IsClosed (L₂ : Set E))
    (hI : (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊓
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y)).ClosedComplemented) :
    ∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧ q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M ∧
      IsSliceChart q ((Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊓
        Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) : Submodule 𝕜 E) : Set E) (s₁ ∩ s₂) := by
  obtain ⟨hy₁', hc₁, hcs₁, he₁⟩ := isSliceChart_chartAt_symm_trans hq₁ h₁ hy₁
  obtain ⟨hy₂', hc₂, hcs₂, he₂⟩ := isSliceChart_chartAt_symm_trans hq₂ h₂ hy₂
  rw [mtangentConeAt_eq_tangentConeAt_chartAt, mtangentConeAt_eq_tangentConeAt_chartAt] at htr hI ⊢
  obtain ⟨e, hye, hC, hCs, he⟩ := exists_isSliceChart_inter_of_span_tangentConeAt_sup_eq_top hn
    he₁ he₂ hy₁' hy₂'
    (eventually_of_mem (OpenPartialHomeomorph.open_source _ |>.mem_nhds hy₁') hc₁)
    (eventually_of_mem (OpenPartialHomeomorph.open_source _ |>.mem_nhds hy₂') hc₂)
    ((hcs₁ _ (OpenPartialHomeomorph.map_source _ hy₁')).differentiableAt hn)
    ((hcs₂ _ (OpenPartialHomeomorph.map_source _ hy₂')).differentiableAt hn) htr
    hL₁ hL₂ hI
  exact exists_isSliceChart_of_chartAt hq₁ hy₁ hye hC hCs he

/-- The tangent cone of a transverse intersection in a Banach model. Let charts of the `C^n` maximal
atlas (`n ≠ 0`) flatten `s₁` and `s₂` onto closed subspaces near a common point `y ∈ s₁ ∩ s₂`. If
the tangent spaces of `s₁` and `s₂` at `y` span the model space, then the tangent cone of `s₁ ∩ s₂`
at `y` is their intersection. No subspace is assumed to be complemented. -/
theorem mtangentConeAt_inter_of_span_mtangentConeAt_sup_eq_top (hn : n ≠ 0)
    (hq₁ : q₁ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hq₂ : q₂ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (h₁ : IsSliceChart q₁ (L₁ : Set E) s₁) (h₂ : IsSliceChart q₂ (L₂ : Set E) s₂)
    (hy₁ : y ∈ q₁.source) (hy₂ : y ∈ q₂.source) (hys₁ : y ∈ s₁) (hys₂ : y ∈ s₂)
    (htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊔
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) = ⊤)
    (hL₁ : IsClosed (L₁ : Set E)) (hL₂ : IsClosed (L₂ : Set E)) :
    mtangentConeAt 𝓘(𝕜, E) (s₁ ∩ s₂) y =
      ((Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊓
        Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) : Submodule 𝕜 E) : Set E) := by
  obtain ⟨hy₁', -, -, he₁⟩ := isSliceChart_chartAt_symm_trans hq₁ h₁ hy₁
  obtain ⟨hy₂', -, -, he₂⟩ := isSliceChart_chartAt_symm_trans hq₂ h₂ hy₂
  obtain ⟨A₁, hA₁⟩ :=
    exists_hasStrictFDerivAt_symm_trans_of_mem_atlas hn (chart_mem_atlas E y) hq₁ hy₁'
  obtain ⟨A₂, hA₂⟩ :=
    exists_hasStrictFDerivAt_symm_trans_of_mem_atlas hn (chart_mem_atlas E y) hq₂ hy₂'
  simp only [mtangentConeAt_eq_tangentConeAt_chartAt, preimage_inter] at htr ⊢
  exact tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top he₁ he₂ hL₁ hL₂ hy₁' hy₂'
    (chartAt_self_mem_preimage hys₁) (chartAt_self_mem_preimage hys₂) hA₁ hA₂ htr

/-- The tangent space of a transverse intersection in a Banach model. Let charts of the `C^n`
maximal atlas (`n ≠ 0`) flatten `s₁` and `s₂` onto closed subspaces near `y`. If the tangent spaces
of `s₁` and `s₂` at `y` span the model space, then the tangent space of `s₁ ∩ s₂` at `y`, expressed
as the span of its tangent cone, is their intersection. No complementation is assumed. -/
theorem span_mtangentConeAt_inter_of_span_mtangentConeAt_sup_eq_top (hn : n ≠ 0)
    (hq₁ : q₁ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hq₂ : q₂ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (h₁ : IsSliceChart q₁ (L₁ : Set E) s₁) (h₂ : IsSliceChart q₂ (L₂ : Set E) s₂)
    (hy₁ : y ∈ q₁.source) (hy₂ : y ∈ q₂.source)
    (htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊔
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) = ⊤)
    (hL₁ : IsClosed (L₁ : Set E)) (hL₂ : IsClosed (L₂ : Set E)) :
    Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) (s₁ ∩ s₂) y) =
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊓
        Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) := by
  obtain ⟨hy₁', -, -, he₁⟩ := isSliceChart_chartAt_symm_trans hq₁ h₁ hy₁
  obtain ⟨hy₂', -, -, he₂⟩ := isSliceChart_chartAt_symm_trans hq₂ h₂ hy₂
  obtain ⟨A₁, hA₁⟩ :=
    exists_hasStrictFDerivAt_symm_trans_of_mem_atlas hn (chart_mem_atlas E y) hq₁ hy₁'
  obtain ⟨A₂, hA₂⟩ :=
    exists_hasStrictFDerivAt_symm_trans_of_mem_atlas hn (chart_mem_atlas E y) hq₂ hy₂'
  simp only [mtangentConeAt_eq_tangentConeAt_chartAt, preimage_inter] at htr ⊢
  exact span_tangentConeAt_inter_of_span_tangentConeAt_sup_eq_top he₁ he₂ hL₁ hL₂ hy₁' hy₂'
    hA₁ hA₂ htr

omit [CompleteSpace E] in
/-- **A transverse intersection in finite dimension.** Let charts of the `C^n` maximal atlas
(`n ≠ 0`) of a manifold with finite-dimensional model flatten two sets near `y`. If their tangent
spaces at `y` span the model space, then a chart of the maximal atlas flattens the intersection of
the sets near `y` onto the intersection of their tangent spaces, which is its tangent space. -/
theorem exists_isSliceChart_inter_and_span_mtangentConeAt_inter_eq [FiniteDimensional 𝕜 E]
    (hn : n ≠ 0) (hq₁ : q₁ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hq₂ : q₂ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (h₁ : IsSliceChart q₁ (L₁ : Set E) s₁) (h₂ : IsSliceChart q₂ (L₂ : Set E) s₂)
    (hy₁ : y ∈ q₁.source) (hy₂ : y ∈ q₂.source)
    (htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊔
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) = ⊤) :
    ∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧ q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M ∧
      IsSliceChart q ((Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊓
        Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) : Submodule 𝕜 E) : Set E) (s₁ ∩ s₂) ∧
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) (s₁ ∩ s₂) y) =
        Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊓
          Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨q, hyq, hq, hs⟩ := exists_isSliceChart_inter_of_span_mtangentConeAt_sup_eq_top hn hq₁ hq₂
    h₁ h₂ hy₁ hy₂ htr (Submodule.isClosed_of_finiteDimensional _)
    (Submodule.isClosed_of_finiteDimensional _) (.of_finiteDimensional_quotient
      (Submodule.isClosed_of_finiteDimensional _))
  exact ⟨q, hyq, hq, hs, span_mtangentConeAt_inter_of_span_mtangentConeAt_sup_eq_top hn hq₁ hq₂ h₁
    h₂ hy₁ hy₂ htr (Submodule.isClosed_of_finiteDimensional _)
    (Submodule.isClosed_of_finiteDimensional _)⟩

end Transverse

section Level

variable {𝕜 E F M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace M]
  [ChartedSpace E M] {n : ℕ∞ω} {q : OpenPartialHomeomorph M E}
  {L : Submodule 𝕜 E} {s : Set M} {y : M} {g : M → F} {c : F} {U : Set M}

/-- A map `g` that is `C^n` (`n ≠ 0`) at `y`, read in the preferred chart at `y`: the coordinate
expression of `g - c` has strict derivative the differential of `g` at `y`, and its zero set is the
chart image of the level `g⁻¹ {c}`. -/
private theorem level_chartAt_symm_at (hn : n ≠ 0)
    (hg : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) n g y) :
    HasStrictFDerivAt (fun z ↦ g ((chartAt E y).symm z) - c) (mvfderiv 𝓘(𝕜, E) g y)
        (chartAt E y y) ∧
      (chartAt E y).symm ⁻¹' (s ∩ g ⁻¹' {c}) =
        (chartAt E y).symm ⁻¹' s ∩ (fun z ↦ g ((chartAt E y).symm z) - c) ⁻¹' {0} := by
  refine ⟨?_, by ext z; simp [sub_eq_zero]⟩
  rw [← TauCeti.fderiv_comp_chartAt_symm]
  exact (hg.contDiffAt_comp_chartAt_symm.hasStrictFDerivAt_fderiv hn).sub_const c

/-- A `C^n` map `g` on an open set `U ∋ y`, read in the preferred chart at `y`: this extends
`level_chartAt_symm_at` with `C^n` regularity near the image of `y`, when the maximal atlas contains
a chart `q` around `y`. -/
private theorem level_chartAt_symm (hn : n ≠ 0) (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hy : y ∈ q.source) (hU : IsOpen U) (hyU : y ∈ U)
    (hg : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) n g U) :
    HasStrictFDerivAt (fun z ↦ g ((chartAt E y).symm z) - c) (mvfderiv 𝓘(𝕜, E) g y)
        (chartAt E y y) ∧
      (∀ᶠ z in 𝓝 (chartAt E y y), ContDiffAt 𝕜 n (fun z ↦ g ((chartAt E y).symm z) - c) z) ∧
      (chartAt E y).symm ⁻¹' (s ∩ g ⁻¹' {c}) =
        (chartAt E y).symm ⁻¹' s ∩ (fun z ↦ g ((chartAt E y).symm z) - c) ⁻¹' {0} := by
  set e := chartAt E y
  obtain ⟨hstrict, hpre⟩ :=
    level_chartAt_symm_at (s := s) (c := c) hn (hg.contMDiffAt (hU.mem_nhds hyU))
  refine ⟨hstrict, ?_, hpre⟩
  have hW : e.target ∩ e.symm ⁻¹' (U ∩ q.source) ∈ 𝓝 (e y) :=
    (e.isOpen_inter_preimage_symm (hU.inter q.open_source)).mem_nhds
      ⟨mem_chart_target E y, by
        rw [mem_preimage, e.left_inv (mem_chart_source E y)]; exact ⟨hyU, hy⟩⟩
  filter_upwards [hW] with z ⟨hz, hzU, hzq⟩
  -- Near `w = e.symm z`, the map `e.symm` is the transition to `q`, then to the chart at `w`.
  set w := e.symm z
  have h₁ : ContDiffAt 𝕜 n (q ∘ e.symm) z :=
    contDiffAt_of_mem_contDiffGroupoid (hq _ (chart_mem_atlas E y)).2 ⟨hz, hzq⟩
  have h₂ : ContDiffAt 𝕜 n (chartAt E w ∘ q.symm) (q w) :=
    contDiffAt_of_mem_contDiffGroupoid (hq _ (chart_mem_atlas E w)).1
      ⟨q.map_source hzq, by simp [q.left_inv hzq, mem_chart_source]⟩
  have h₃ := (hg.contMDiffAt (hU.mem_nhds hzU)).contDiffAt_comp_chartAt_symm
  have hzw : (chartAt E w ∘ q.symm) ((q ∘ e.symm) z) = chartAt E w w := by
    simp [w, q.left_inv hzq]
  have h := ((hzw ▸ h₃).comp z (h₂.comp z h₁)).sub (contDiffAt_const (c := c))
  refine h.congr_of_eventuallyEq ?_
  have hc := (e.continuousAt_symm hz).tendsto
  filter_upwards [hc (q.open_source.mem_nhds hzq),
    hc ((chartAt E w).open_source.mem_nhds (mem_chart_source E w))] with x hxq hxw
  simp [q.left_inv hxq, (chartAt E w).left_inv hxw]

variable [CompleteSpace E] [CompleteSpace F]

/-- **Cutting by a transverse regular level set.** Let a chart `q` of the `C^n` maximal atlas
(`n ≠ 0`) flatten `s` onto a closed subspace near a point `y`, and let `g : M → F` be `C^n` on an
open set around `y`, with surjective differential at `y`. If the tangent space of `s` at `y` and the
kernel of the differential of `g` at `y` span the model space and their intersection is
complemented, then a chart of the maximal atlas flattens `s ∩ g⁻¹ {c}` near `y` onto that
intersection. -/
theorem exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hs : IsSliceChart q (L : Set E) s)
    (hy : y ∈ q.source) (hU : IsOpen U) (hyU : y ∈ U)
    (hg : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) n g U)
    (hg' : (mvfderiv 𝓘(𝕜, E) g y).range = ⊤)
    (htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) ⊔ (mvfderiv 𝓘(𝕜, E) g y).ker = ⊤)
    (hL : IsClosed (L : Set E))
    (hI : (Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) ⊓
      (mvfderiv 𝓘(𝕜, E) g y).ker).ClosedComplemented) :
    ∃ q' : OpenPartialHomeomorph M E, y ∈ q'.source ∧
      q' ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M ∧
      IsSliceChart q' ((Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) ⊓
        (mvfderiv 𝓘(𝕜, E) g y).ker : Submodule 𝕜 E) : Set E) (s ∩ g ⁻¹' {c}) := by
  obtain ⟨hy', hc, hcs, he⟩ := isSliceChart_chartAt_symm_trans hq hs hy
  obtain ⟨hG, hC, hpre⟩ := level_chartAt_symm (s := s) (c := c) hn hq hy hU hyU hg
  rw [mtangentConeAt_eq_tangentConeAt_chartAt] at htr hI ⊢
  obtain ⟨e, hye, hC, hCs, he⟩ := exists_isSliceChart_inter_preimage_zero hn he hy'
    (eventually_of_mem (OpenPartialHomeomorph.open_source _ |>.mem_nhds hy') hc)
    ((hcs _ (OpenPartialHomeomorph.map_source _ hy')).differentiableAt hn) hG.hasFDerivAt hg' hC
    htr hL hI
  exact exists_isSliceChart_of_chartAt hq hy hye hC hCs (hpre ▸ he)

/-- **The tangent cone of a cut by a transverse regular level set.** Let a chart of the `C^n`
maximal atlas (`n ≠ 0`) flatten `s` onto a closed subspace near `y ∈ s`, and let `g` be `C^n` at
`y`, with `g y = c` and surjective differential there. If the tangent space of `s` at `y` and the
kernel of that differential span the model space, then the tangent cone of `s ∩ g⁻¹ {c}` at `y` is
their intersection. No subspace is assumed to be complemented. -/
theorem mtangentConeAt_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hs : IsSliceChart q (L : Set E) s)
    (hy : y ∈ q.source) (hys : y ∈ s) (hg : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) n g y) (hgy : g y = c)
    (hg' : (mvfderiv 𝓘(𝕜, E) g y).range = ⊤)
    (htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) ⊔ (mvfderiv 𝓘(𝕜, E) g y).ker = ⊤)
    (hL : IsClosed (L : Set E)) :
    mtangentConeAt 𝓘(𝕜, E) (s ∩ g ⁻¹' {c}) y =
      ((Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) ⊓ (mvfderiv 𝓘(𝕜, E) g y).ker :
        Submodule 𝕜 E) : Set E) := by
  obtain ⟨hy', -, -, he⟩ := isSliceChart_chartAt_symm_trans hq hs hy
  obtain ⟨A, hA⟩ :=
    exists_hasStrictFDerivAt_symm_trans_of_mem_atlas hn (chart_mem_atlas E y) hq hy'
  obtain ⟨hG, hpre⟩ := level_chartAt_symm_at (s := s) (c := c) hn hg
  have hGy : g ((chartAt E y).symm (chartAt E y y)) - c = 0 := by
    rw [(chartAt E y).left_inv (mem_chart_source E y), hgy, sub_self]
  rw [mtangentConeAt_eq_tangentConeAt_chartAt] at htr
  rw [mtangentConeAt_eq_tangentConeAt_chartAt, mtangentConeAt_eq_tangentConeAt_chartAt, hpre]
  exact tangentConeAt_inter_preimage_zero he hL hy' (chartAt_self_mem_preimage hys) hA hG hg'
    hGy htr

/-- **The tangent space of a cut by a transverse regular level set.** Let a chart of the `C^n`
maximal atlas (`n ≠ 0`) flatten `s` onto a closed subspace near `y`, and let `g` be `C^n` at `y`,
with `g y = c` and surjective differential there. If the tangent space of `s` at `y` and the kernel
of that differential span the model space, then the tangent space of `s ∩ g⁻¹ {c}` at `y`, expressed
as the span of its tangent cone, is their intersection. No subspace is assumed to be
complemented. -/
theorem span_mtangentConeAt_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top (hn : n ≠ 0)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hs : IsSliceChart q (L : Set E) s)
    (hy : y ∈ q.source) (hg : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) n g y) (hgy : g y = c)
    (hg' : (mvfderiv 𝓘(𝕜, E) g y).range = ⊤)
    (htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) ⊔ (mvfderiv 𝓘(𝕜, E) g y).ker = ⊤)
    (hL : IsClosed (L : Set E)) :
    Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) (s ∩ g ⁻¹' {c}) y) =
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s y) ⊓ (mvfderiv 𝓘(𝕜, E) g y).ker := by
  obtain ⟨hy', -, -, he⟩ := isSliceChart_chartAt_symm_trans hq hs hy
  obtain ⟨A, hA⟩ :=
    exists_hasStrictFDerivAt_symm_trans_of_mem_atlas hn (chart_mem_atlas E y) hq hy'
  obtain ⟨hG, hpre⟩ := level_chartAt_symm_at (s := s) (c := c) hn hg
  have hGy : g ((chartAt E y).symm (chartAt E y y)) - c = 0 := by
    rw [(chartAt E y).left_inv (mem_chart_source E y), hgy, sub_self]
  rw [mtangentConeAt_eq_tangentConeAt_chartAt] at htr
  rw [mtangentConeAt_eq_tangentConeAt_chartAt, mtangentConeAt_eq_tangentConeAt_chartAt, hpre]
  exact span_tangentConeAt_inter_preimage_zero he hL hy' hA hG hg' hGy htr

/-- **A regular zero set read in a chart.** Let `χ` be the extended chart at `y`, and `G` a `C^n`
map (`n ≠ 0`) on an open set `V ∋ χ y` with `G (χ y) = 0` and surjective derivative `T` at `χ y`,
whose kernel is complemented. Then the points `y'` of `U = χ.source ∩ χ⁻¹ V` with `G (χ y') = 0`
are flattened near `y` by a chart of the maximal atlas onto `ker T`, which is the span of their
tangent cone at `y`. This is the case of an open set of
`TauCeti.exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top`. -/
theorem exists_isSliceChart_chart_inter_preimage_zero [IsManifold 𝓘(𝕜, E) n M] (hn : n ≠ 0)
    {V : Set E} (hV : IsOpen V) (hyV : extChartAt 𝓘(𝕜, E) y y ∈ V) {G : E → F}
    (hG : ContDiffOn 𝕜 n G V) {T : E →L[𝕜] F}
    (hT : HasFDerivAt G T (extChartAt 𝓘(𝕜, E) y y)) (hG0 : G (extChartAt 𝓘(𝕜, E) y y) = 0)
    (hTr : T.range = ⊤) (hker : T.ker.ClosedComplemented) :
    ∃ φ : OpenPartialHomeomorph M E, φ ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M ∧ y ∈ φ.source ∧
      IsSliceChart φ (T.ker : Set E) (((extChartAt 𝓘(𝕜, E) y).source ∩
        extChartAt 𝓘(𝕜, E) y ⁻¹' V) ∩ (G ∘ extChartAt 𝓘(𝕜, E) y) ⁻¹' {0}) ∧
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) (((extChartAt 𝓘(𝕜, E) y).source ∩
        extChartAt 𝓘(𝕜, E) y ⁻¹' V) ∩ (G ∘ extChartAt 𝓘(𝕜, E) y) ⁻¹' {0}) y) = T.ker := by
  set χ := extChartAt 𝓘(𝕜, E) y
  set U := χ.source ∩ χ ⁻¹' V
  have hU : IsOpen U := (continuousOn_extChartAt y).isOpen_inter_preimage
    (isOpen_extChartAt_source y) hV
  have hyU : y ∈ U := ⟨mem_extChartAt_source y, hyV⟩
  have hg : ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) n (G ∘ χ) U :=
    hG.contMDiffOn.comp (contMDiffOn_extChartAt.mono fun y' (hy' : y' ∈ U) ↦ by
      simpa [χ] using hy'.1) fun _ hy' ↦ hy'.2
  -- Read in the chart, the differential of `G ∘ χ` at `y` is `T`.
  have hgd : mvfderiv 𝓘(𝕜, E) (G ∘ χ) y = T := by
    rw [mvfderiv_eq_fderiv_comp_extChartAt_symm]
    refine (Filter.EventuallyEq.fderiv_eq ?_).trans hT.fderiv
    filter_upwards [extChartAt_target_mem_nhds y] with u hu
    exact congrArg G (χ.right_inv hu)
  -- `U` is flattened onto the whole model space by the preferred chart restricted to `U`.
  have hq := restr_mem_maximalAtlas (contDiffGroupoid n 𝓘(𝕜, E))
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(𝕜, E)) (n := n) y) hU
  have hyq : y ∈ ((chartAt E y).restr U).source := by
    rw [(chartAt E y).restr_source' _ hU]; exact ⟨mem_chart_source E y, hyU⟩
  have hs : IsSliceChart ((chartAt E y).restr U) ((⊤ : Submodule 𝕜 E) : Set E) U := by
    rw [Submodule.top_coe, isSliceChart_univ_iff, (chartAt E y).restr_source' _ hU]
    exact inter_subset_right
  have hTU : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) U y) = ⊤ :=
    span_mtangentConeAt_eq_top_of_mem_nhds (hU.mem_nhds hyU)
  have htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) U y) ⊔ (mvfderiv 𝓘(𝕜, E) (G ∘ χ) y).ker =
      ⊤ := by
    rw [hTU]
    exact top_le_iff.1 le_sup_left
  have hL : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) U y) ⊓ (mvfderiv 𝓘(𝕜, E) (G ∘ χ) y).ker =
      T.ker := by
    rw [hTU, hgd]
    exact top_inf_eq _
  have hg' : (mvfderiv 𝓘(𝕜, E) (G ∘ χ) y).range = ⊤ := hgd ▸ hTr
  obtain ⟨φ, hyφ, hφ, hcut⟩ :=
    exists_isSliceChart_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top hn hq hs hyq
      hU hyU hg hg' htr isClosed_univ (hL ▸ hker)
  have hspan := span_mtangentConeAt_inter_preimage_of_span_mtangentConeAt_sup_ker_eq_top
    hn hq hs hyq (hg.contMDiffAt (hU.mem_nhds hyU)) hG0 hg' htr isClosed_univ
  rw [hL] at hcut hspan
  exact ⟨φ, hφ, hyφ, hcut, hspan⟩

end Level

section TransverseChart

variable {𝕜 E M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [TopologicalSpace M] [ChartedSpace E M] {n : ℕ∞ω}
  {p : OpenPartialHomeomorph M E} {s₁ s₂ : Set M} {y : M}

/-- **Transversality read in a chart.** If the tangent spaces of `s₁` and `s₂` at `y` span the
model space, then so do the tangent spaces, at the image of `y`, of their images in any chart `p`
of the maximal atlas around `y`. -/
theorem span_tangentConeAt_sup_eq_top_of_span_mtangentConeAt_sup_eq_top (hn : n ≠ 0)
    (hp : p ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hy : y ∈ p.source)
    (htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊔
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) = ⊤) :
    Submodule.span 𝕜 (tangentConeAt 𝕜 (p.symm ⁻¹' s₁) (p y)) ⊔
      Submodule.span 𝕜 (tangentConeAt 𝕜 (p.symm ⁻¹' s₂) (p y)) = ⊤ := by
  have hy' : chartAt E y y ∈ ((chartAt E y).symm.trans p).source := by
    simp [hy, mem_chart_source]
  -- The transition map from the preferred chart is a `C^n` change of coordinates of the model
  -- space, since `p` is in the maximal atlas.
  obtain ⟨A, hA⟩ := exists_hasFDerivAt_symm_trans_of_mem_atlas hn (chart_mem_atlas E y) hp hy'
  have h := congrArg (Submodule.map (A : E →ₗ[𝕜] E)) htr
  rw [Submodule.map_sup, ← Submodule.span_image, ← Submodule.span_image, Submodule.map_top,
    LinearMap.range_eq_top_of_surjective _ A.surjective] at h
  simpa [image_mtangentConeAt_eq_tangentConeAt hy hA] using h

end TransverseChart

section TransverseDisc

variable {𝕜 E G M : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] [FiniteDimensional 𝕜 G] [TopologicalSpace M]
  [ChartedSpace E M] {n : ℕ∞ω} {p q : OpenPartialHomeomorph M E}
  {L : Submodule 𝕜 E} {s₁ s₂ : Set M} {y : M}

omit [FiniteDimensional 𝕜 G] in
/-- Transversality of `s₁` to a set `s₂` which is, near `y`, the kernel of `π ∘ p` for a chart `p`
of the maximal atlas, read in `p`: the tangent space of the image of `s₁` and the kernel of `π`
span the model space. -/
theorem span_tangentConeAt_sup_ker_eq_top_of_span_mtangentConeAt_sup_eq_top (hn : n ≠ 0)
    (hp : p ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hyp : y ∈ p.source) {π : E →L[𝕜] G}
    (hs₂ : ∀ᶠ z in 𝓝 y, z ∈ s₂ ↔ π (p z) = 0) (hys₂ : y ∈ s₂)
    (htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊔
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) = ⊤) :
    Submodule.span 𝕜 (tangentConeAt 𝕜 (p.symm ⁻¹' s₁) (p y)) ⊔ π.ker = ⊤ := by
  have hyt : p y ∈ p.target := p.map_source hyp
  -- Read in `p`, the set `s₂` is the kernel of `π` near `p y`.
  have hker : tangentConeAt 𝕜 (p.symm ⁻¹' s₂) (p y) = π.ker := by
    have hev : p.symm ⁻¹' s₂ =ᶠ[𝓝 (p y)] (π.ker : Set E) := by
      have h := (p.continuousAt_symm hyt).tendsto.eventually (p := fun z ↦ z ∈ s₂ ↔ π (p z) = 0)
        (by rwa [p.left_inv hyp])
      filter_upwards [h, p.open_target.mem_nhds hyt] with z hz hzt
      rw [p.right_inv hzt] at hz
      simpa using hz
    rw [tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEqSet.2 hev),
      π.ker.tangentConeAt_eq π.isClosed_ker (by simpa using (hs₂.self_of_nhds).1 hys₂)]
  have htr' := span_tangentConeAt_sup_eq_top_of_span_mtangentConeAt_sup_eq_top hn hp hyp htr
  rwa [hker, Submodule.span_eq] at htr'

/-- **A transverse disc in a flattened set.** Let a chart `q` of the maximal atlas flatten `s₁` onto
a closed subspace near a point `y` of `s₁`, and let `s₂` be, near `y`, the set where `π ∘ p`
vanishes, for a chart `p` of the maximal atlas around `y` and a continuous linear surjection `π`
onto a finite-dimensional space. If `s₁` and `s₂` meet transversally at `y`, then `s₁` contains a
disc through `y` that `π ∘ p` sees as a chart: a map `ψ` into the model with `ψ 0 = p y`, strictly
differentiable at `0` with derivative `ψ'` such that `π ∘ ψ' = id`, whose values near `0` lie in
the target of `p` and are sent by `p⁻¹` into `s₁`. -/
theorem exists_hasStrictFDerivAt_comp_eq_id_of_span_mtangentConeAt_sup_eq_top (hn : n ≠ 0)
    (hp : p ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hs₁ : IsSliceChart q (L : Set E) s₁) (hL : IsClosed (L : Set E)) (hyp : y ∈ p.source)
    (hyq : y ∈ q.source) (hys₁ : y ∈ s₁) {π : E →L[𝕜] G} (hπ : π.range = ⊤)
    (hs₂ : ∀ᶠ z in 𝓝 y, z ∈ s₂ ↔ π (p z) = 0) (hys₂ : y ∈ s₂)
    (htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊔
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) = ⊤) :
    ∃ (ψ : G → E) (ψ' : G →L[𝕜] E), HasStrictFDerivAt ψ ψ' 0 ∧
      π ∘L ψ' = ContinuousLinearMap.id 𝕜 G ∧ ψ 0 = p y ∧
      ∀ᶠ z in 𝓝 0, ψ z ∈ p.target ∧ p.symm (ψ z) ∈ s₁ := by
  have hyt : p y ∈ p.target := p.map_source hyp
  have htr' := span_tangentConeAt_sup_ker_eq_top_of_span_mtangentConeAt_sup_eq_top hn hp hyp hs₂
    hys₂ htr
  -- Read in `p`, the set `s₁` is flattened by the transition map to `q`.
  obtain ⟨hy', -, -, he⟩ := isSliceChart_symm_trans
    (IsManifold.compatible_of_mem_maximalAtlas hp hq) hs₁ hyp hyq
  obtain ⟨A, hA⟩ := exists_hasStrictFDerivAt_symm_trans hn hp hq hy'
  obtain ⟨ψ, ψ', hψ, hπψ, hψ0, hψs⟩ := he.exists_hasStrictFDerivAt_comp_eq_id hL hy'
    (by rwa [mem_preimage, p.left_inv hyp]) hA hπ htr'
  have ht : ∀ᶠ z in 𝓝 0, ψ z ∈ p.target :=
    hψ.continuousAt.preimage_mem_nhds (hψ0 ▸ p.open_target.mem_nhds hyt)
  exact ⟨ψ, ψ', hψ, hπψ, hψ0, ht.and hψs⟩

/-- **A flattened set of complementary dimension is locally a Lipschitz graph.** Let a chart `q`
of the maximal atlas flatten `s₁` onto a closed finite-dimensional subspace `L` near a point `y`
of `s₁`, and let `s₂` be, near `y`, the set where `π ∘ p` vanishes, for a chart `p` of the maximal
atlas around `y` and a continuous linear surjection `π` onto a finite-dimensional space `G`. If
`s₁` and `s₂` meet transversally at `y` and `dim L ≤ dim G`, so that their dimensions are
complementary, then near `y` the points of `s₁` are determined by their images under `π ∘ p`, in a
Lipschitz way: `‖p w - p w'‖ ≤ K ‖π (p w) - π (p w')‖`. -/
theorem exists_forall_norm_sub_le_mul_norm_sub_of_span_mtangentConeAt_sup_eq_top
    [FiniteDimensional 𝕜 L] (hn : n ≠ 0) (hp : p ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M)
    (hq : q ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) n M) (hs₁ : IsSliceChart q (L : Set E) s₁)
    (hyp : y ∈ p.source) (hyq : y ∈ q.source) (hys₁ : y ∈ s₁)
    {π : E →L[𝕜] G} (hπ : π.range = ⊤) (hs₂ : ∀ᶠ z in 𝓝 y, z ∈ s₂ ↔ π (p z) = 0)
    (hys₂ : y ∈ s₂)
    (htr : Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₁ y) ⊔
      Submodule.span 𝕜 (mtangentConeAt 𝓘(𝕜, E) s₂ y) = ⊤)
    (hdim : Module.finrank 𝕜 L ≤ Module.finrank 𝕜 G) :
    ∃ K : ℝ, ∃ U ∈ 𝓝 y, ∀ w ∈ s₁ ∩ U, ∀ w' ∈ s₁ ∩ U,
      ‖p w - p w'‖ ≤ K * ‖π (p w) - π (p w')‖ := by
  have htr' := span_tangentConeAt_sup_ker_eq_top_of_span_mtangentConeAt_sup_eq_top hn hp hyp hs₂
    hys₂ htr
  -- Read in `p`, the set `s₁` is flattened by the transition map to `q`.
  obtain ⟨hy', -, -, he⟩ := isSliceChart_symm_trans
    (IsManifold.compatible_of_mem_maximalAtlas hp hq) hs₁ hyp hyq
  obtain ⟨A, hA⟩ := exists_hasStrictFDerivAt_symm_trans hn hp hq hy'
  obtain ⟨K, U', hU', hK⟩ := he.exists_forall_norm_sub_le_mul_norm_sub hy'
    (by rwa [mem_preimage, p.left_inv hyp]) hA hπ htr' hdim
  refine ⟨K, p.source ∩ p ⁻¹' U', inter_mem (p.open_source.mem_nhds hyp)
    ((p.continuousAt hyp).preimage_mem_nhds hU'), fun w ⟨hws, hwp, hwU⟩ w' ⟨hw's, hw'p, hw'U⟩ ↦
      hK _ ⟨by rwa [mem_preimage, p.left_inv hwp], hwU⟩ _
        ⟨by rwa [mem_preimage, p.left_inv hw'p], hw'U⟩⟩

end TransverseDisc

end TauCeti
