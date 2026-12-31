/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.TotalSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Exponential
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Uniform convergence in the exponential chart

Let `u : M → N` be a smooth map from a closed manifold to a Riemannian manifold. The maps near `u`
are the maps `exp_u ξ : x ↦ exp_{u x} (ξ x)`, where `ξ` is a small section of `u^* TN` of class
`W^{1,p}` with `p` above the dimension of `M` (`TauCeti.SobolevSection.expChart`). This file proves
that the maps `exp_u ξ` converge to `u` locally uniformly as `ξ → 0` in `W^{1,p}`
(`TauCeti.SobolevSection.tendsto_expChart`), by the Sobolev embedding.

In a bundle chart `i` of `u^* TN`, the map `exp_u ξ` is a composite `z ↦ Θ (z, ξ z)` of the
coordinates of `ξ` with a fixed smooth map `Θ`, the exponential reading
(`TauCeti.SobolevSection.expReading`). The exponential reading is smooth at the coordinates of every
section in the domain of the exponential chart
(`TauCeti.SobolevSection.contMDiffAt_expReading_coord`).

## Main results

* `TauCeti.SobolevSection.tendsto_expChart`: the maps `exp_u ξ` converge to `u` locally uniformly as
  `ξ → 0` in `W^{1,p}`.
* `TauCeti.SobolevSection.contMDiffAt_expReading_coord`: smoothness of the exponential reading.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Section 3.1 (the exponential chart).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal Topology

namespace TauCeti

namespace SobolevSection

section ExpReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  {u : C(M, N)} (hu : ContMDiff 𝓘(ℝ, E) I' ∞ u)
  {A : FiniteBundleAtlas E M E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _))}
  {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- The exponential map along `u` in the bundle chart `i`: the map
`(z, w) ↦ exp_{u y} (v)` where `y` is the point with coordinate `z` and `v` the vector of
`T_{u y} N` with coordinates `w`. -/
def expReading (i : Fin A.n) (q : E × E') : N :=
  (Manifold.riemannianExpGraphTube hu hU hr (A.totalSpaceChart i q)).2

/-- The value of the exponential reading at `(z, w)` is `exp_{u y} (v)`, where `(y, v)` is the
vector `A.totalSpaceChart i (z, w)` of `u^* TN` with coordinates `(z, w)` in the bundle chart
`i`. -/
theorem expReading_apply (i : Fin A.n) (z : E) (w : E') :
    expReading hu hU hr i (z, w) =
      Manifold.riemannianExp I' N (u (A.totalSpaceChart i (z, w)).proj)
        (A.totalSpaceChart i (z, w)).snd := by
  rw [expReading, Manifold.riemannianExpGraphTube_apply]

/-- The exponential reading in the bundle chart `i` is smooth at the coordinates of every vector in
the domain of the exponential map along `u`. -/
theorem contMDiffAt_expReading_of_mem_source [IsManifold 𝓘(ℝ, E) ∞ M] {i : Fin A.n} {q : E × E'}
    (hq : q.1 ∈ (A.chart i).target) (hqb : (A.chart i).symm q.1 ∈ (A.triv i).baseSet)
    (hsrc : A.totalSpaceChart i q ∈ (Manifold.riemannianExpGraphTube hu hU hr).source) :
    ContMDiffAt 𝓘(ℝ, E × E') I' ∞ (expReading hu hU hr i) q := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have h := (Manifold.riemannianExpGraphTube hu hU hr).contMDiffOn.contMDiffAt
    ((Manifold.riemannianExpGraphTube hu hU hr).open_source.mem_nhds hsrc)
  exact contMDiffAt_snd.comp q (h.comp q (A.contMDiffAt_totalSpaceChart (n := ∞) hq hqb))

/-- The exponential reading in the bundle chart `i` is smooth at the zero vector over every point of
the domain of the chart. -/
theorem contMDiffAt_expReading [IsManifold 𝓘(ℝ, E) ∞ M] (huU : ∀ x, u x ∈ U) {i : Fin A.n} {x : M}
    (hx : x ∈ A.dom i) :
    ContMDiffAt 𝓘(ℝ, E × E') I' ∞ (expReading hu hU hr i) (A.chart i x, 0) := by
  have hxs := A.dom_subset_chart_source i hx
  have hb : (A.chart i).symm (A.chart i x) ∈ (A.triv i).baseSet := by
    rw [(A.chart i).left_inv hxs]
    exact A.dom_subset_baseSet i hx
  refine contMDiffAt_expReading_of_mem_source hu hU hr ((A.chart i).map_source hxs) hb ?_
  have hzero : A.totalSpaceChart i (A.chart i x, 0) =
      TotalSpace.mk' E' (E := (u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x 0 := by
    rw [A.totalSpaceChart_def, (A.triv i).mk_symm_zero ℝ hb, (A.chart i).left_inv hxs]
    rfl
  rw [hzero, Manifold.mem_riemannianExpGraphTube_source]
  exact ⟨huU x, by simpa using Metric.pos_of_mem_ball (hr (u x) (huU x)).zero_mem⟩

/-- The exponential reading in the bundle chart `i` sends the zero vector over the point with
coordinate `z` to the value of `u` at that point. -/
@[simp]
theorem expReading_zero {i : Fin A.n} {z : E} (hz : z ∈ A.image i) :
    expReading hu hU hr i (z, 0) = u ((A.chart i).symm z) := by
  have hb := A.dom_subset_baseSet i (A.symm_mem_dom hz)
  rw [expReading_apply, A.totalSpaceChart_def, (A.triv i).mk_symm_zero ℝ hb]
  exact Manifold.riemannianExp_zero _

/-- The exponential reading in the bundle chart `i` sends the zero vector over a point `x` of the
domain of the chart to `u x`. -/
@[simp]
theorem expReading_apply_zero {i : Fin A.n} {x : M}
    (hx : x ∈ A.dom i) : expReading hu hU hr i (A.chart i x, 0) = u x := by
  rw [expReading_zero hu hU hr (A.mem_image.2 (mem_image_of_mem _ hx)),
    (A.chart i).left_inv (A.dom_subset_chart_source i hx)]

end ExpReading

section ExpChart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  {u : C(M, N)} (hu : ContMDiff 𝓘(ℝ, E) I' ∞ u)
  {A : FiniteBundleAtlas E M E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- At the coordinate `z` of a point `y` of the bundle chart `i`, the exponential reading of the
coordinates of `ξ` is `exp_u ξ (y)`. -/
theorem expReading_coord [IsManifold 𝓘(ℝ, E) 1 M]
    (h : HasContinuousRepresentatives A volume p 1) (i : Fin A.n)
    (ξ : SobolevSection A volume p 1) {z : E} (hz : z ∈ A.image i) :
    expReading hu hU hr i (z, A.coord i (toSection ξ) z) =
      expChart hu h hU hr ξ ((A.chart i).symm z) := by
  have hb := A.dom_subset_baseSet i (A.symm_mem_dom hz)
  rw [expReading_apply, A.totalSpaceChart_coord (toSection ξ) hb, expChart_apply]

/-- The exponential reading in the bundle chart `i` is smooth at the coordinates of the values of an
element of the source of the exponential chart. -/
theorem contMDiffAt_expReading_coord [IsManifold 𝓘(ℝ, E) ∞ M]
    (h : HasContinuousRepresentatives A volume p 1) (i : Fin A.n)
    {ξ : SobolevSection A volume p 1} (hξ : ξ ∈ (expChart hu h hU hr).source) {z : E}
    (hz : z ∈ (A.chart i).target) (hzb : (A.chart i).symm z ∈ (A.triv i).baseSet) :
    ContMDiffAt 𝓘(ℝ, E × E') I' ∞ (expReading hu hU hr i) (z, A.coord i (toSection ξ) z) := by
  refine contMDiffAt_expReading_of_mem_source hu hU hr hz hzb ?_
  rw [A.totalSpaceChart_coord (toSection ξ) hzb, Manifold.mem_riemannianExpGraphTube_source]
  rw [expChart_source] at hξ
  exact hξ _

/-- **Uniform convergence in the exponential chart.** The maps `exp_u ξ` converge to `u` as `ξ → 0`
in `W^{1,p}`, for `p` above the dimension of `M`, locally uniformly: `exp_u ξ (y)` is close to `u x`
for `ξ` near `0` and `y` near `x`. -/
theorem tendsto_expChart [IsManifold 𝓘(ℝ, E) ∞ M] (hp : (finrank ℝ E : ℝ≥0∞) < p)
    (huU : ∀ x, u x ∈ U) (x : M) :
    Tendsto (fun q : SobolevSection A volume p 1 × M ↦
      expChart hu (.of_finrank_lt hp) hU hr q.1 q.2) (𝓝 0 ×ˢ 𝓝 x) (𝓝 (u x)) := by
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  have hxs := A.dom_subset_chart_source i hx
  have hxi : A.chart i x ∈ A.image i := A.mem_image.2 (mem_image_of_mem _ hx)
  have hc : Tendsto (fun q : SobolevSection A volume p 1 × M ↦ (q.1, A.chart i q.2))
      (𝓝 0 ×ˢ 𝓝 x) (𝓝 0 ×ˢ 𝓝 (A.chart i x)) :=
    tendsto_id.prodMap ((A.chart i).continuousAt hxs)
  have h := (contMDiffAt_expReading hu hU hr huU hx).continuousAt.tendsto.comp
    (((tendsto_snd.comp hc).prodMk_nhds
      ((tendsto_coord_toSection (.of_finrank_lt hp) hxi).comp hc)))
  rw [expReading_zero hu hU hr hxi, (A.chart i).left_inv hxs] at h
  refine h.congr' ?_
  filter_upwards [tendsto_snd.eventually ((A.isOpen_dom i).mem_nhds hx)] with q hq
  simp only [Function.comp_apply]
  rw [expReading_coord hu hU hr (.of_finrank_lt hp) i q.1 (A.mem_image.2 (mem_image_of_mem _ hq)),
    (A.chart i).left_inv (A.dom_subset_chart_source i hq)]

end ExpChart

end SobolevSection

end TauCeti
