/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Exponential
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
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
(`TauCeti.SobolevSection.expReading`). For any map `Θ` which is `C¹` at `(z₀, 0)`, and for small
`ξ`, such composites are uniformly close to `Θ (z₀, 0)` on a small ball, and by the chain rule
their weak derivatives are uniformly bounded in `L^p`
(`SobolevSection.exists_eventually_dist_comp_coord_le_and_exists_hasWeakFDerivOn_eLpNorm_le`).

## Main results

* `TauCeti.SobolevSection.tendsto_expChart`: the maps `exp_u ξ` converge to `u` locally uniformly as
  `ξ → 0` in `W^{1,p}`.
* `SobolevSection.exists_eventually_dist_comp_coord_le_and_exists_hasWeakFDerivOn_eLpNorm_le`:
  uniform bounds for the composites of a `C¹` map with the graphs of the coordinates of small
  sections of class `W^{1,p}`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Section 3.1 (the exponential chart).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace TauCeti

namespace SobolevSection

section Graph

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

omit [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] in
/-- A map which is `C¹` at `a` is `C¹`, with bounded derivative and values close to its value at
`a`, on a ball about `a`. -/
private theorem exists_forall_mem_ball_contDiffAt {Θ : F → G} {a : F} (hΘ : ContDiffAt ℝ 1 Θ a)
    {r : ℝ} (hr : 0 < r) :
    ∃ σ > 0, ∃ C : ℝ≥0, ∀ q ∈ ball a σ,
      ContDiffAt ℝ 1 Θ q ∧ ‖fderiv ℝ Θ q‖ ≤ C ∧ Θ q ∈ closedBall (Θ a) r := by
  have hC : ∀ᶠ q in 𝓝 a, ‖fderiv ℝ Θ q‖ ≤ (‖fderiv ℝ Θ a‖₊ + 1 : ℝ≥0) :=
    ((hΘ.continuousAt_fderiv one_ne_zero).norm.eventually_lt_const (by simp)).mono fun _ h ↦ h.le
  obtain ⟨σ, hσ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hΘ.eventually (by simp)).and (hC.and (hΘ.continuousAt.eventually (closedBall_mem_nhds _ hr))))
  exact ⟨σ, hσ, _, hball⟩

/-- Let `Θ` be a map which is `C¹` at `(z₀, 0)`. On a ball about `z₀`, and for all small `ξ` in
`W^{1,p}`, the composites `z ↦ Θ (z, ξ z)` are close to `Θ (z₀, 0)`, differ from `z ↦ Θ (z, 0)` by
a multiple of `‖ξ‖`, and have weak derivatives bounded in `L^p`. -/
theorem exists_eventually_dist_comp_coord_le_and_exists_hasWeakFDerivOn_eLpNorm_le
    [IsManifold 𝓘(ℝ, E) 1 M]
    (h : HasContinuousRepresentatives A μ p 1) {i : Fin A.n} {z₀ : E}
    (hz₀ : z₀ ∈ A.image i) {Θ : E × F → G} (hΘ : ContDiffAt ℝ 1 Θ (z₀, 0)) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ball z₀ ρ ⊆ A.image i ∧ ∃ B C : ℝ≥0, ∀ᶠ ξ in 𝓝 (0 : SobolevSection A μ p 1),
      (∀ z ∈ ball z₀ ρ, dist (Θ (z, A.coord i (toSection ξ) z)) (Θ (z₀, 0)) ≤ r ∧
        dist (Θ (z, A.coord i (toSection ξ) z)) (Θ (z, 0)) ≤ C * ‖ξ‖) ∧
      ∃ D : E → E →L[ℝ] G,
        HasWeakFDerivOn μ (⟨ball z₀ ρ, isOpen_ball⟩ : Opens E)
          (fun z ↦ Θ (z, A.coord i (toSection ξ) z)) D ∧
        eLpNorm D p (μ.restrict (ball z₀ ρ)) ≤ B := by
  obtain ⟨σ, hσ, C, hball⟩ := exists_forall_mem_ball_contDiffAt hΘ hr
  have hsub {z : E} {w : F} (hz : z ∈ ball z₀ σ) (hw : ‖w‖ < σ) :
      (z, w) ∈ ball (z₀, (0 : F)) σ := by
    rw [← ball_prod_same]
    exact ⟨hz, mem_ball_zero_iff.2 hw⟩
  obtain ⟨ρ', hρ', hρ'i⟩ := Metric.isOpen_iff.1 (A.image i).isOpen z₀ hz₀
  set ρ := min σ (ρ' / 2)
  have hρi : closedBall z₀ ρ ⊆ A.image i :=
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith))).trans hρ'i
  have hρi' : ball z₀ ρ ⊆ A.image i := ball_subset_closedBall.trans hρi
  have hρσ : ball z₀ ρ ⊆ ball z₀ σ := ball_subset_ball (min_le_left _ _)
  obtain ⟨K, hK⟩ := exists_norm_coord_toSection_le h i (isCompact_closedBall z₀ ρ) hρi
  set N := (A.sectionChartData.chartDerivL μ p i)
  set B : ℝ≥0∞ := C * (eLpNorm (fun _ : E ↦ (1 : ℝ)) p (μ.restrict (ball z₀ ρ)) + ‖N‖₊)
  have hB : B ≠ ⊤ := by
    have : IsFiniteMeasure (μ.restrict (ball z₀ ρ)) := ⟨by simp [measure_ball_lt_top]⟩
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨(memLp_const _).eLpNorm_ne_top, ENNReal.coe_ne_top⟩)
  refine ⟨ρ, lt_min hσ (by positivity), hρi', B.toNNReal, C * K, ?_⟩
  have h1 : Tendsto (fun ξ : SobolevSection A μ p 1 ↦ K * ‖ξ‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_norm_zero (E := SobolevSection A μ p 1)).const_mul (K : ℝ)
  filter_upwards [h1.eventually_lt_const hσ, tendsto_norm_zero.eventually_lt_const one_pos]
    with ξ hξσ hξ1
  set s := A.coord i (toSection ξ)
  have hs {z : E} (hz : z ∈ ball z₀ ρ) : ‖s z‖ ≤ K * ‖ξ‖ := hK ξ z (ball_subset_closedBall hz)
  have hsW (z : E) (hz : z ∈ ball z₀ ρ) : (z, s z) ∈ ball (z₀, (0 : F)) σ :=
    hsub (hρσ hz) ((hs hz).trans_lt hξσ)
  refine ⟨fun z hz ↦ ⟨(hball _ (hsW z hz)).2.2, ?_⟩, ?_⟩
  · -- `Θ` is Lipschitz on the ball.
    rw [dist_eq_norm]
    refine ((convex_ball (z₀, (0 : F)) σ).norm_image_sub_le_of_norm_fderiv_le (f := Θ)
      (fun q hq ↦ (hball q hq).1.differentiableAt one_ne_zero) (fun q hq ↦ (hball q hq).2.1)
      (hsub (w := 0) (hρσ hz) (by simpa using hσ)) (hsW z hz)).trans ?_
    rw [Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _),
      NNReal.coe_mul, mul_assoc]
    gcongr
    exact hs hz
  · have hw : HasWeakFDerivOn μ (⟨ball z₀ ρ, isOpen_ball⟩ : Opens E) s (N ξ) :=
      ((A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i ξ).congr_ae
        (chartValueL_ae_eq_coord_toSection h ξ i)).mono hρi'
    obtain ⟨D, hD, hDB⟩ := hw.exists_hasWeakFDerivOn_comp_graph_eLpNorm_le (p := p)
      ((A.continuousOn_coord (continuous_toSection h ξ) i).mono hρi') isOpen_ball
      (fun q hq ↦ (hball q hq).1.contDiffWithinAt) (fun q hq ↦ (hball q hq).2.1) hsW
    refine ⟨D, hD, hDB.trans ?_⟩
    rw [ENNReal.coe_toNNReal hB]
    refine mul_le_mul_right (add_le_add le_rfl ?_) _
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hρi')).trans ?_
    refine (Lp.eNorm_def (N ξ)).symm.le.trans (eNorm_le_coe.2 (NNReal.coe_le_coe.1 ?_))
    exact (N.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hξ1.le)

end Graph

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
  (Manifold.riemannianExpGraphTube hu hU hr
    ((A.triv i).toOpenPartialHomeomorph.symm ((A.chart i).symm q.1, q.2))).2

/-- The value of the exponential reading at `(z, w)` is `exp_{u y} (v)`, where `(y, v)` is the
vector of `u^* TN` with coordinates `(z, w)` in the bundle chart `i`. -/
theorem expReading_apply (i : Fin A.n) (z : E) (w : E') :
    expReading hu hU hr i (z, w) =
      Manifold.riemannianExp I' N
        (u ((A.triv i).toOpenPartialHomeomorph.symm ((A.chart i).symm z, w)).proj)
        ((A.triv i).toOpenPartialHomeomorph.symm ((A.chart i).symm z, w)).snd := by
  rw [expReading, Manifold.riemannianExpGraphTube_apply]

/-- The exponential reading in the bundle chart `i` is smooth at the zero vector over every point of
the domain of the chart. -/
theorem contMDiffAt_expReading [IsManifold 𝓘(ℝ, E) ∞ M] (huU : ∀ x, u x ∈ U) {i : Fin A.n} {x : M}
    (hx : x ∈ A.dom i) :
    ContMDiffAt 𝓘(ℝ, E × E') I' ∞ (expReading hu hU hr i) (A.chart i x, 0) := by
  have : ContMDiffVectorBundle ∞ E' ((u : M → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, E) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have hxs := A.dom_subset_chart_source i hx
  have hxb := A.dom_subset_baseSet i hx
  have h1 : ContMDiffAt 𝓘(ℝ, E × E') (𝓘(ℝ, E).prod 𝓘(ℝ, E')) ∞
      (fun q : E × E' ↦ ((A.chart i).symm q.1, q.2)) (A.chart i x, 0) :=
    (((contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := A.center i)).contMDiffAt
      ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hxs))).comp (A.chart i x, (0 : E'))
        contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt
  have hmem : ((A.chart i).symm (A.chart i x), (0 : E')) ∈ (A.triv i).target :=
    (A.triv i).mem_target.2 (by rwa [(A.chart i).left_inv hxs])
  have h2 := (((A.triv i).contMDiffOn_symm (IB := 𝓘(ℝ, E)) (n := ∞)).contMDiffAt
    ((A.triv i).open_target.mem_nhds hmem)).comp (A.chart i x, (0 : E')) h1
  have hzero : (A.triv i).toOpenPartialHomeomorph.symm ((A.chart i).symm (A.chart i x), (0 : E')) =
      TotalSpace.mk' E' (E := (u : M → N) *ᵖ (TangentSpace I' : N → Type _)) x 0 := by
    rw [(A.chart i).left_inv hxs, ← (A.triv i).mk_symm hxb]
    exact (A.triv i).mk_symm_zero ℝ hxb
  have hsrc : (A.triv i).toOpenPartialHomeomorph.symm ((A.chart i).symm (A.chart i x), (0 : E')) ∈
      (Manifold.riemannianExpGraphTube hu hU hr).source := by
    rw [hzero, Manifold.mem_riemannianExpGraphTube_source]
    exact ⟨huU x, by simpa using Metric.pos_of_mem_ball (hr (u x) (huU x)).zero_mem⟩
  have h3 := (((Manifold.riemannianExpGraphTube hu hU hr).contMDiffOn).contMDiffAt
    ((Manifold.riemannianExpGraphTube hu hU hr).open_source.mem_nhds hsrc)).comp
      (A.chart i x, (0 : E')) h2
  exact contMDiffAt_snd.comp (A.chart i x, (0 : E')) h3

private theorem expReading_zero {i : Fin A.n} {z : E}
    (hz : z ∈ A.image i) : expReading hu hU hr i (z, 0) = u ((A.chart i).symm z) := by
  have hb := A.dom_subset_baseSet i (A.symm_mem_dom hz)
  rw [expReading_apply, ← (A.triv i).mk_symm hb, (A.triv i).mk_symm_zero ℝ hb]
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
  have hz' : (A.triv i).toOpenPartialHomeomorph.symm
      ((A.chart i).symm z, A.coord i (toSection ξ) z) =
        TotalSpace.mk' E' (E := (u : M → N) *ᵖ (TangentSpace I' : N → Type _))
          ((A.chart i).symm z) (toSection ξ ((A.chart i).symm z)) := by
    rw [A.coord_def]
    exact (A.triv i).symm_apply_mk_proj (x := ⟨_, toSection ξ ((A.chart i).symm z)⟩)
      ((A.triv i).mem_source.2 hb)
  rw [expReading_apply, hz', expChart_apply]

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
