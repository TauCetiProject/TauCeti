/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Exponential
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Autonomous
import TauCeti.Analysis.Sobolev.WeakDeriv.ChainRule
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# `W^{1,p}` convergence of pseudoholomorphic curves is `C¹` convergence

Let `u : S → N` be a smooth map from a compact Riemann surface to a Riemannian manifold. The maps
near `u` are the maps `exp_u ξ : x ↦ exp_{u x} (ξ x)`, where `ξ` is a small section of `u^* TN` of
class `W^{1,p}` with `2 < p` (`TauCeti.SobolevSection.expChart`). As `ξ → 0` in `W^{1,p}`, the maps
`exp_u ξ` converge uniformly to `u`, by the Sobolev embedding; their first derivatives converge only
in `L^p`. This file proves that if the maps `exp_u ξ` are pseudoholomorphic then their first
derivatives converge uniformly as well.

In a bundle chart of `u^* TN` and a chart of `N`, the map `exp_u ξ` is a composite
`z ↦ Θ (z, ξ z)` with a fixed smooth map `Θ`. Hence for small `ξ` these maps have uniformly small
oscillation on a small disc, and by the chain rule their derivatives are uniformly bounded in `L^p`.
In the same charts pseudoholomorphic curves are solutions of `∂ₛf + J(f) ∂ₜf = 0`, and solutions
which converge uniformly and have derivatives bounded in `L^p` converge in `C¹` on compact subsets,
by elliptic regularity.

## Main results

* `TauCeti.SobolevSection.tendsto_expChart`: the maps `exp_u ξ` converge to `u` locally uniformly as
  `ξ → 0` in `W^{1,p}`.
* `TauCeti.SobolevSection.tendsto_fderiv_expChart`: among the `ξ` for which `exp_u ξ` is
  pseudoholomorphic, the derivatives of `exp_u ξ` in charts converge locally uniformly to those of
  `u`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  AMS Colloquium Publications 52 (2012), Section 3.1 (the exponential chart) and Theorem B.4.2
  (compactness for solutions with derivatives bounded in `L^p`).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped Manifold ContDiff ENNReal NNReal Topology TauCeti.ComplexManifold

namespace TauCeti

namespace SobolevSection

section Graph

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : S → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℝ, ℂ)]
  {A : FiniteBundleAtlas ℂ S F V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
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

omit [FiniteDimensional ℝ F] in
/-- The weak derivative of the composite of a `C¹` map `Θ` with bounded derivative and the graph of
a function `s` with weak derivative `N` in `L^p` is bounded in `L^p` in terms of `N`. -/
private theorem exists_hasWeakFDerivOn_eLpNorm_le {Ω : Opens ℂ} {W : Set (ℂ × F)} (hW : IsOpen W)
    {Θ : ℂ × F → G} {C : ℝ≥0} (hΘ : ∀ q ∈ W, ContDiffAt ℝ 1 Θ q ∧ ‖fderiv ℝ Θ q‖ ≤ C) {s : ℂ → F}
    (hs : ContinuousOn s Ω) (hsW : ∀ z ∈ Ω, (z, s z) ∈ W) {N : ℂ → ℂ →L[ℝ] F}
    (hw : HasWeakFDerivOn volume Ω s N) :
    ∃ D : ℂ → ℂ →L[ℝ] G, HasWeakFDerivOn volume Ω (fun z ↦ Θ (z, s z)) D ∧
      eLpNorm D p (volume.restrict Ω) ≤
        C * (eLpNorm (fun _ : ℂ ↦ (1 : ℝ)) p (volume.restrict Ω) +
          eLpNorm N p (volume.restrict Ω)) := by
  have hΘw := hw.contDiffOn_comp_graph hs hW (fun q hq ↦ (hΘ q hq).1.contDiffWithinAt) hsW
  refine ⟨_, hΘw, ?_⟩
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (g := fun z ↦ (1 : ℝ) + ‖N z‖) (c := C)
    (hΘw.locallyIntegrableOn_deriv.aestronglyMeasurable)
    ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun z hz ↦ ?_) p).trans ?_
  · rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm, coe_nnNorm]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    gcongr
    · exact (hΘ _ (hsW z hz)).2
    · rw [Real.norm_of_nonneg (by positivity), ContinuousLinearMap.opNorm_prod]
      refine (Prod.norm_mk _ _).le.trans (max_le ?_ (by linarith [norm_nonneg (N z)]))
      exact ContinuousLinearMap.norm_id_le.trans (by linarith [norm_nonneg (N z)])
  · rw [ENNReal.smul_def, smul_eq_mul]
    refine mul_le_mul_right ((eLpNorm_add_le Fact.out).trans ?_) _
    exact add_le_add le_rfl
      (eLpNorm_norm _ hw.locallyIntegrableOn_deriv.aestronglyMeasurable).le

omit [ContMDiffVectorBundle 1 F V 𝓘(ℝ, ℂ)] in
/-- Let `Θ` be a map which is `C¹` at `(z₀, 0)`. On a ball about `z₀`, and for all small `ξ` in
`W^{1,p}`, the composites `z ↦ Θ (z, ξ z)` are close to `Θ (z₀, 0)`, differ from `z ↦ Θ (z, 0)` by
a multiple of `‖ξ‖`, and have weak derivatives bounded in `L^p`. -/
private theorem exists_forall_eventually_comp_coord (h : HasContinuousRepresentatives A volume p 1)
    {i : Fin A.n} {z₀ : ℂ} (hz₀ : z₀ ∈ A.image i) {Θ : ℂ × F → G}
    (hΘ : ContDiffAt ℝ 1 Θ (z₀, 0)) {r : ℝ} (hr : 0 < r) :
    ∃ ρ > 0, ball z₀ ρ ⊆ A.image i ∧ ∃ B C : ℝ≥0, ∀ᶠ ξ in 𝓝 (0 : SobolevSection A volume p 1),
      (∀ z ∈ ball z₀ ρ, dist (Θ (z, A.coord i (toSection ξ) z)) (Θ (z₀, 0)) ≤ r ∧
        dist (Θ (z, A.coord i (toSection ξ) z)) (Θ (z, 0)) ≤ C * ‖ξ‖) ∧
      ∃ D : ℂ → ℂ →L[ℝ] G,
        HasWeakFDerivOn volume (⟨ball z₀ ρ, isOpen_ball⟩ : Opens ℂ)
          (fun z ↦ Θ (z, A.coord i (toSection ξ) z)) D ∧
        eLpNorm D p (volume.restrict (ball z₀ ρ)) ≤ B := by
  obtain ⟨σ, hσ, C, hball⟩ := exists_forall_mem_ball_contDiffAt hΘ hr
  have hsub {z : ℂ} {w : F} (hz : z ∈ ball z₀ σ) (hw : ‖w‖ < σ) :
      (z, w) ∈ ball (z₀, (0 : F)) σ := by
    rw [← ball_prod_same]
    exact ⟨hz, mem_ball_zero_iff.2 hw⟩
  obtain ⟨ρ', hρ', hρ'i⟩ := Metric.isOpen_iff.1 (A.image i).isOpen z₀ hz₀
  set ρ := min σ (ρ' / 2)
  have hρi : closedBall z₀ ρ ⊆ A.image i :=
    (closedBall_subset_ball ((min_le_right _ _).trans_lt (by linarith))).trans hρ'i
  have hρi' : ball z₀ ρ ⊆ A.image i := ball_subset_closedBall.trans hρi
  have hρσ : ball z₀ ρ ⊆ ball z₀ σ := ball_subset_ball (min_le_left _ _)
  obtain ⟨M, hM⟩ := exists_norm_coord_toSection_le h i (isCompact_closedBall z₀ ρ) hρi
  set N := (A.sectionChartData.chartDerivL volume p i)
  set B : ℝ≥0∞ := C * (eLpNorm (fun _ : ℂ ↦ (1 : ℝ)) p (volume.restrict (ball z₀ ρ)) + ‖N‖₊)
  have hB : B ≠ ⊤ := by
    have : IsFiniteMeasure (volume.restrict (ball z₀ ρ)) := ⟨by simp [measure_ball_lt_top]⟩
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.add_ne_top.2 ⟨(memLp_const _).eLpNorm_ne_top, ENNReal.coe_ne_top⟩)
  refine ⟨ρ, lt_min hσ (by positivity), hρi', B.toNNReal, C * M, ?_⟩
  have h1 : Tendsto (fun ξ : SobolevSection A volume p 1 ↦ M * ‖ξ‖) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_norm_zero (E := SobolevSection A volume p 1)).const_mul (M : ℝ)
  filter_upwards [h1.eventually_lt_const hσ, tendsto_norm_zero.eventually_lt_const one_pos]
    with ξ hξσ hξ1
  set s := A.coord i (toSection ξ)
  have hs {z : ℂ} (hz : z ∈ ball z₀ ρ) : ‖s z‖ ≤ M * ‖ξ‖ := hM ξ z (ball_subset_closedBall hz)
  have hsW (z : ℂ) (hz : z ∈ ball z₀ ρ) : (z, s z) ∈ ball (z₀, (0 : F)) σ :=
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
  · have hw : HasWeakFDerivOn volume (⟨ball z₀ ρ, isOpen_ball⟩ : Opens ℂ) s (N ξ) :=
      ((A.sectionChartData.hasWeakFDerivOn_chartValueL volume p i ξ).congr_ae
        (chartValueL_ae_eq_coord_toSection h ξ i)).mono hρi'
    obtain ⟨D, hD, hDB⟩ := exists_hasWeakFDerivOn_eLpNorm_le (p := p) isOpen_ball
      (fun q hq ↦ ⟨(hball q hq).1, (hball q hq).2.1⟩)
      ((A.continuousOn_coord (continuous_toSection h ξ) i).mono hρi') hsW hw
    refine ⟨D, hD, hDB.trans ?_⟩
    rw [ENNReal.coe_toNNReal hB]
    refine mul_le_mul_right (add_le_add le_rfl ?_) _
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hρi')).trans ?_
    refine (Lp.eNorm_def (N ξ)).symm.le.trans (eNorm_le_coe.2 (NNReal.coe_le_coe.1 ?_))
    exact (N.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) hξ1.le)

omit [ContMDiffVectorBundle 1 F V 𝓘(ℝ, ℂ)] in
private theorem tendsto_coord_toSection (h : HasContinuousRepresentatives A volume p 1)
    {i : Fin A.n} {z₀ : ℂ} (hz₀ : z₀ ∈ A.image i) :
    Tendsto (fun q : SobolevSection A volume p 1 × ℂ ↦ A.coord i (toSection q.1) q.2)
      (𝓝 0 ×ˢ 𝓝 z₀) (𝓝 0) := by
  obtain ⟨K, hK, hKi, hKc⟩ := local_compact_nhds ((A.image i).isOpen.mem_nhds hz₀)
  obtain ⟨M, hM⟩ := exists_norm_coord_toSection_le h i hKc hKi
  refine squeeze_zero_norm' ((tendsto_snd.eventually hK).mono fun q hq ↦ hM q.1 q.2 hq) ?_
  simpa using ((tendsto_norm_zero (E := SobolevSection A volume p 1)).comp tendsto_fst).const_mul
    (M : ℝ)

omit [IsManifold 𝓘(ℝ, ℂ) 1 S] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle 1 F V 𝓘(ℝ, ℂ)] in
private theorem image_subset_extChartAt_target (i : Fin A.n) :
    (A.image i : Set ℂ) ⊆ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).target := by
  rw [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id, modelWithCornersSelf_coe,
    range_id, inter_univ]
  exact fun z hz ↦ (A.image_subset_target_inter_preimage_baseSet i hz).1

end Graph

section Curves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)]
  {u : C(S, N)} (hu : ContMDiff 𝓘(ℝ, ℂ) I' ∞ u)
  {A : FiniteBundleAtlas ℂ S E' ((u : S → N) *ᵖ (TangentSpace I' : N → Type _))}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {U : Set N} {r : ℝ} (hU : IsOpen U)
  (hr : ∀ q ∈ U, Manifold.IsNormalDomain I' N q (Metric.ball 0 r))

/-- The exponential map along `u` in the bundle chart `i`: the map
`(z, w) ↦ exp_{u y} (v)` where `y` is the point with coordinate `z` and `v` the vector of
`T_{u y} N` with coordinates `w`. -/
private def expReading (i : Fin A.n) (q : ℂ × E') : N :=
  (Manifold.riemannianExpGraphTube hu hU hr
    ((A.triv i).toOpenPartialHomeomorph.symm ((A.chart i).symm q.1, q.2))).2

private theorem expReading_coord (h : HasContinuousRepresentatives A volume p 1) (i : Fin A.n)
    (ξ : SobolevSection A volume p 1) {z : ℂ} (hz : z ∈ A.image i) :
    expReading hu hU hr i (z, A.coord i (toSection ξ) z) =
      expChart hu h hU hr ξ ((A.chart i).symm z) := by
  have hb := A.dom_subset_baseSet i (A.symm_mem_dom hz)
  have hz' : (A.triv i).toOpenPartialHomeomorph.symm
      ((A.chart i).symm z, A.coord i (toSection ξ) z) =
        TotalSpace.mk' E' (E := (u : S → N) *ᵖ (TangentSpace I' : N → Type _))
          ((A.chart i).symm z) (toSection ξ ((A.chart i).symm z)) := by
    rw [A.coord_def]
    exact (congrArg (A.triv i).toOpenPartialHomeomorph.symm
      ((A.triv i).mk_proj_snd' (x := ⟨_, toSection ξ ((A.chart i).symm z)⟩) hb)).trans
        ((A.triv i).toOpenPartialHomeomorph.left_inv ((A.triv i).mem_source.2 hb))
  rw [expReading, hz', expChart_apply, Manifold.riemannianExpGraphTube_apply]

private theorem contMDiffAt_expReading (huU : ∀ x, u x ∈ U) {i : Fin A.n} {x : S}
    (hx : x ∈ A.dom i) :
    ContMDiffAt 𝓘(ℝ, ℂ × E') I' ∞ (expReading hu hU hr i) (A.chart i x, 0) := by
  have : ContMDiffVectorBundle ∞ E' ((u : S → N) *ᵖ (TangentSpace I' : N → Type _)) 𝓘(ℝ, ℂ) :=
    Bundle.Pullback.contMDiffVectorBundle hu
  have hxs := A.dom_subset_chart_source i hx
  have hxb := A.dom_subset_baseSet i hx
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ × E') (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E')) ∞
      (fun q : ℂ × E' ↦ ((A.chart i).symm q.1, q.2)) (A.chart i x, 0) :=
    (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (x := A.center i)).contMDiffAt
      ((A.chart i).open_target.mem_nhds ((A.chart i).map_source hxs))).comp (A.chart i x, (0 : E'))
        contDiff_fst.contMDiff.contMDiffAt).prodMk contDiff_snd.contMDiff.contMDiffAt
  have hmem : ((A.chart i).symm (A.chart i x), (0 : E')) ∈ (A.triv i).target :=
    (A.triv i).mem_target.2 (by rwa [(A.chart i).left_inv hxs])
  have h2 := (((A.triv i).contMDiffOn_symm (IB := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
    ((A.triv i).open_target.mem_nhds hmem)).comp (A.chart i x, (0 : E')) h1
  have hzero : (A.triv i).toOpenPartialHomeomorph.symm ((A.chart i).symm (A.chart i x), (0 : E')) =
      TotalSpace.mk' E' (E := (u : S → N) *ᵖ (TangentSpace I' : N → Type _)) x 0 := by
    rw [(A.chart i).left_inv hxs]
    exact (congrArg (A.triv i).toOpenPartialHomeomorph.symm
      ((A.triv i).zeroSection ℝ hxb).symm).trans
        ((A.triv i).toOpenPartialHomeomorph.left_inv ((A.triv i).mem_source.2 hxb))
  have hsrc : (A.triv i).toOpenPartialHomeomorph.symm ((A.chart i).symm (A.chart i x), (0 : E')) ∈
      (Manifold.riemannianExpGraphTube hu hU hr).source := by
    rw [hzero, Manifold.mem_riemannianExpGraphTube_source]
    exact ⟨huU x, by simpa using Metric.pos_of_mem_ball (hr (u x) (huU x)).zero_mem⟩
  have h3 := (((Manifold.riemannianExpGraphTube hu hU hr).contMDiffOn).contMDiffAt
    ((Manifold.riemannianExpGraphTube hu hU hr).open_source.mem_nhds hsrc)).comp
      (A.chart i x, (0 : E')) h2
  exact contMDiffAt_snd.comp (A.chart i x, (0 : E')) h3

private theorem expReading_zero (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) {i : Fin A.n} {z : ℂ}
    (hz : z ∈ A.image i) : expReading hu hU hr i (z, 0) = u ((A.chart i).symm z) := by
  have h := expReading_coord (p := p) hu hU hr (.of_finrank_lt hp) i 0 hz
  rwa [A.coord_eq_zero hz (congrFun (toSection_zero (.of_finrank_lt hp)) _), expChart_zero] at h

private theorem expReading_apply_zero (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) {i : Fin A.n} {x : S}
    (hx : x ∈ A.dom i) : expReading hu hU hr i (A.chart i x, 0) = u x := by
  rw [expReading_zero (p := p) hu hU hr hp (A.mem_image.2 (mem_image_of_mem _ hx)),
    (A.chart i).left_inv (A.dom_subset_chart_source i hx)]

/-- **Uniform convergence in the exponential chart.** The maps `exp_u ξ` converge to `u` as `ξ → 0`
in `W^{1,p}`, locally uniformly: `exp_u ξ (y)` is close to `u x` for `ξ` near `0` and `y` near
`x`. -/
theorem tendsto_expChart (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) (huU : ∀ x, u x ∈ U) (x : S) :
    Tendsto (fun q : SobolevSection A volume p 1 × S ↦
      expChart hu (.of_finrank_lt hp) hU hr q.1 q.2) (𝓝 0 ×ˢ 𝓝 x) (𝓝 (u x)) := by
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  have hxs := A.dom_subset_chart_source i hx
  have hxi : A.chart i x ∈ A.image i := A.mem_image.2 (mem_image_of_mem _ hx)
  have hc : Tendsto (fun q : SobolevSection A volume p 1 × S ↦ (q.1, A.chart i q.2))
      (𝓝 0 ×ˢ 𝓝 x) (𝓝 0 ×ˢ 𝓝 (A.chart i x)) :=
    tendsto_id.prodMap ((A.chart i).continuousAt hxs)
  have h := (contMDiffAt_expReading hu hU hr huU hx).continuousAt.tendsto.comp
    (((tendsto_snd.comp hc).prodMk_nhds
      ((tendsto_coord_toSection (.of_finrank_lt hp) hxi).comp hc)))
  rw [expReading_zero (p := p) hu hU hr hp hxi, (A.chart i).left_inv hxs] at h
  refine h.congr' ?_
  filter_upwards [tendsto_snd.eventually ((A.isOpen_dom i).mem_nhds hx)] with q hq
  simp only [Function.comp_apply]
  rw [expReading_coord hu hU hr (.of_finrank_lt hp) i q.1 (A.mem_image.2 (mem_image_of_mem _ hq)),
    (A.chart i).left_inv (A.dom_subset_chart_source i hq)]

omit [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E' (fun y : N ↦ TangentSpace I' y)] in
/-- A pseudoholomorphic curve `f` read in a chart of `S` on an open set `Ω` and in the chart of `N`
at `y`, into which it maps `Ω`, is a `C¹` solution of `∂ₛf + J_y(f) ∂ₜf = 0`. -/
private theorem contDiffOn_and_fderiv_add_eq_zero {J : SmoothAlmostComplexStructure I' N}
    {f : S → N} (hf : ContMDiff 𝓘(ℝ, ℂ) I' ∞ f)
    (hJ : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J f)
    {c : S} {y : N} {Ω : Set ℂ} (hΩ : Ω ⊆ (extChartAt 𝓘(ℝ, ℂ) c).target)
    (hfΩ : ∀ z ∈ Ω, f ((extChartAt 𝓘(ℝ, ℂ) c).symm z) ∈ (extChartAt I' y).source) :
    ContDiffOn ℝ 1 (extChartAt I' y ∘ f ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) Ω ∧
      ∀ z ∈ Ω, fderiv ℝ (extChartAt I' y ∘ f ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) z 1 +
        J.inChart y ((extChartAt I' y ∘ f ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) z)
          (fderiv ℝ (extChartAt I' y ∘ f ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) z Complex.I) = 0 := by
  refine ⟨contMDiffOn_iff_contDiffOn.1 ?_, fun z hz ↦ ?_⟩
  · refine ((contMDiffOn_extChartAt (I := I') (x := y) (n := 1)).comp
      ((hf.of_le (by simp)).comp_contMDiffOn ((contMDiffOn_extChartAt_symm (n := 1) c).mono hΩ)) ?_)
    intro z hz
    exact extChartAt_source I' y ▸ hfΩ z hz
  · have h := (hJ.isPseudoholomorphicAt _).cauchyRiemannOperator_extChartAt_comp_eq_zero_of_mem y
      (hΩ hz) (hfΩ z hz)
    have h1 := congrArg (fun T : ℂ →L[ℝ] E' ↦ T 1) h
    simp only [cauchyRiemannOperator_apply,
      SmoothAlmostComplexStructure.inChart_ofComplexManifold (hΩ hz), zero_apply,
      _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one, sub_eq_zero] at h1
    have hm : (extChartAt I' y ∘ f ∘ (extChartAt 𝓘(ℝ, ℂ) c).symm) z ∈ (extChartAt I' y).target :=
      (extChartAt I' y).map_source (hfΩ z hz)
    rw [h1, J.inChart_inChart y hm, add_neg_cancel]

private theorem contDiffAt_extChartAt_comp_expReading (hp : (finrank ℝ ℂ : ℝ≥0∞) < p)
    (huU : ∀ x, u x ∈ U) {i : Fin A.n} {x : S} (hx : x ∈ A.dom i) :
    ContDiffAt ℝ 1 (extChartAt I' (u x) ∘ expReading hu hU hr i) (A.chart i x, 0) := by
  refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ ?_
    ((contMDiffAt_expReading hu hU hr huU hx).of_le (by simp)))
  rw [expReading_apply_zero (p := p) hu hU hr hp hx]
  exact contMDiffAt_extChartAt

/-- For `ξ` near `0`, the map `exp_u ξ` sends a fixed ball about the coordinate of `x` to the chart
of `N` at `u x`. -/
private theorem exists_eventually_forall_expChart_mem_source (hp : (finrank ℝ ℂ : ℝ≥0∞) < p)
    (huU : ∀ x, u x ∈ U) {i : Fin A.n} {x : S} (hx : x ∈ A.dom i) :
    ∃ ρ > 0, ∀ᶠ ξ in 𝓝 (0 : SobolevSection A volume p 1), ∀ z ∈ ball (A.chart i x) ρ,
      z ∈ A.image i → expChart hu (.of_finrank_lt hp) hU hr ξ ((A.chart i).symm z) ∈
        (extChartAt I' (u x)).source := by
  have hc := HasContinuousRepresentatives.of_finrank_lt (A := A) (μ := volume) hp
  have h := (contMDiffAt_expReading hu hU hr huU hx).continuousAt.tendsto.comp
    (tendsto_snd.prodMk_nhds
      (tendsto_coord_toSection hc (A.mem_image.2 (mem_image_of_mem _ hx))))
  rw [expReading_apply_zero (p := p) hu hU hr hp hx] at h
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
    (h.eventually (extChartAt_source_mem_nhds (I := I') (u x)))
  obtain ⟨ρ, hρ, hρQ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  refine ⟨ρ, hρ, hP.mono fun ξ hξ z hz hzi ↦ ?_⟩
  rw [← expReading_coord hu hU hr hc i ξ hzi]
  exact hPQ hξ (hρQ z hz)

/-- Near `x`, the pseudoholomorphic curves `exp_u ξ` with `ξ` near `0` satisfy the hypotheses of
`TauCeti.tendstoLocallyUniformlyOn_fderiv_of_eLpNorm_fderiv_le` with uniform constants. -/
private theorem exists_forall_eventually_reading (hp : (finrank ℝ ℂ : ℝ≥0∞) < p)
    (huU : ∀ x, u x ∈ U) (J : SmoothAlmostComplexStructure I' N) {i : Fin A.n} {x : S}
    (hx : x ∈ A.dom i) {r' : ℝ} (hr' : 0 < r') :
    letI e := expChart (A := A) (p := p) hu (.of_finrank_lt hp) hU hr
    letI f := fun ξ ↦ extChartAt I' (u x) ∘ e ξ ∘ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm
    ∃ ρ > 0, ∃ B C : ℝ≥0, ∀ᶠ ξ in 𝓝 (0 : SobolevSection A volume p 1),
      ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e ξ) →
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e ξ) →
        ContDiffOn ℝ 1 (f ξ) (ball (A.chart i x) ρ) ∧
        (∀ z ∈ ball (A.chart i x) ρ, f ξ z ∈ closedBall (extChartAt I' (u x) (u x)) r' ∧
          fderiv ℝ (f ξ) z 1 + J.inChart (u x) (f ξ z) (fderiv ℝ (f ξ) z Complex.I) = 0 ∧
          dist (f ξ z) (f 0 z) ≤ C * ‖ξ‖) ∧
        eLpNorm (fderiv ℝ (f ξ)) p (volume.restrict (ball (A.chart i x) ρ)) ≤ B := by
  have hc := HasContinuousRepresentatives.of_finrank_lt (A := A) (μ := volume) hp
  have hxi : A.chart i x ∈ A.image i := A.mem_image.2 (mem_image_of_mem _ hx)
  have hval := expReading_apply_zero (p := p) hu hU hr hp hx
  obtain ⟨ρ₁, hρ₁, hρ₁i, B, C, hev⟩ := exists_forall_eventually_comp_coord hc hxi
    (contDiffAt_extChartAt_comp_expReading (p := p) hu hU hr hp huU hx) hr'
  -- On a smaller ball, the curves stay in the chart at `u x`.
  obtain ⟨ρ₂, hρ₂, hsource⟩ := exists_eventually_forall_expChart_mem_source (p := p) hu hU hr hp huU
    hx
  have hsub₁ : ball (A.chart i x) (min ρ₁ ρ₂) ⊆ ball (A.chart i x) ρ₁ :=
    ball_subset_ball (min_le_left _ _)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, B, C, ?_⟩
  filter_upwards [hev, hsource] with ξ ⟨hξ, D, hD, hDB⟩ hsrc hsm hJξ
  have hread (ζ : SobolevSection A volume p 1) {z : ℂ} (hz : z ∈ ball (A.chart i x) ρ₁) :
      (extChartAt I' (u x) ∘ expReading hu hU hr i) (z, A.coord i (toSection ζ) z) =
        extChartAt I' (u x) (expChart hu hc hU hr ζ ((A.chart i).symm z)) :=
    congrArg (extChartAt I' (u x)) (expReading_coord hu hU hr hc i ζ (hρ₁i hz))
  have hread₀ {z : ℂ} (hz : z ∈ ball (A.chart i x) ρ₁) :
      (extChartAt I' (u x) ∘ expReading hu hU hr i) (z, 0) =
        extChartAt I' (u x) (expChart hu hc hU hr (0 : SobolevSection A volume p 1)
          ((A.chart i).symm z)) := by
    rw [← hread 0 hz, A.coord_eq_zero (hρ₁i hz) (congrFun (toSection_zero hc) _)]
  obtain ⟨hf, hCR⟩ := contDiffOn_and_fderiv_add_eq_zero hsm hJξ
    ((hsub₁.trans hρ₁i).trans (image_subset_extChartAt_target i)) fun z hz ↦
      hsrc z (ball_subset_ball (min_le_right _ _) hz) (hρ₁i (hsub₁ hz))
  refine ⟨hf, fun z hz ↦ ⟨?_, hCR z hz, ?_⟩, ?_⟩
  · have h := (hξ z (hsub₁ hz)).1
    rw [hread ξ (hsub₁ hz), Function.comp_apply, hval] at h
    exact h
  · have h := (hξ z (hsub₁ hz)).2
    rwa [hread ξ (hsub₁ hz), hread₀ (hsub₁ hz)] at h
  · -- The weak derivative of a `C¹` map is its derivative.
    have hw : HasWeakFDerivOn volume
        (⟨ball (A.chart i x) (min ρ₁ ρ₂), isOpen_ball⟩ : Opens ℂ)
        (extChartAt I' (u x) ∘ expChart hu hc hU hr ξ ∘ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm) D :=
      (hD.mono hsub₁).congr_ae ((ae_restrict_mem measurableSet_ball).mono
        fun z hz ↦ hread ξ (hsub₁ hz))
    exact (eLpNorm_congr_ae ((ContDiffOn.hasWeakFDerivOn_fderiv hf).ae_eq hw)).le.trans
      ((eLpNorm_mono_measure _ (Measure.restrict_mono_set _ hsub₁)).trans hDB)

/-- **`W^{1,p}` convergence of pseudoholomorphic curves is `C¹` convergence.** Let `ξ` tend to `0`
in `W^{1,p}`, `2 < p < ∞`, through sections for which `exp_u ξ` is a smooth `J`-holomorphic curve.
Then the derivatives of `exp_u ξ`, read in the chart of `S` underlying the bundle chart `i` around
`x` and in the chart of `N` at `u x`, converge to those of `u` uniformly near `x`: the derivative of
`exp_u ξ` at `z` tends to the derivative of `u` at `x` as `ξ` tends to `0` and `z` to the coordinate
of `x`. -/
theorem tendsto_fderiv_expChart (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) (hp_top : p ≠ ⊤)
    (huU : ∀ x, u x ∈ U) (J : SmoothAlmostComplexStructure I' N) {i : Fin A.n} {x : S}
    (hx : x ∈ A.dom i) :
    letI e := expChart (A := A) (p := p) hu (.of_finrank_lt hp) hU hr
    Tendsto (fun q : SobolevSection A volume p 1 × ℂ ↦
        fderiv ℝ (extChartAt I' (u x) ∘ e q.1 ∘ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm) q.2)
      (𝓝[{ξ | ContMDiff 𝓘(ℝ, ℂ) I' ∞ (e ξ) ∧
        IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ S) J (e ξ)}] 0 ×ˢ
          𝓝 (extChartAt 𝓘(ℝ, ℂ) (A.center i) x))
      (𝓝 (fderiv ℝ (extChartAt I' (u x) ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm)
        (extChartAt 𝓘(ℝ, ℂ) (A.center i) x))) := by
  have hc := HasContinuousRepresentatives.of_finrank_lt (A := A) (μ := volume) hp
  set e := expChart (A := A) (p := p) hu hc hU hr
  set f := fun ξ ↦ extChartAt I' (u x) ∘ e ξ ∘ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm with hfdef
  obtain ⟨ε, hε, hεt⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := I') (u x)) _
    (mem_extChartAt_target (I := I') (u x))
  obtain ⟨ρ, hρ, B, C, hev⟩ := exists_forall_eventually_reading (A := A) (p := p) hu hU hr hp huU J
    hx (half_pos hε)
  have hf₀ : extChartAt I' (u x) ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm = f 0 := by
    simp only [hfdef, e, expChart_zero]
  rw [hf₀]
  refine tendsto_of_seq_tendsto fun q hq ↦ ?_
  have hq₁ := (tendsto_fst.comp hq).mono_right (nhdsWithin_le_nhds)
  have hq₁' := (tendsto_fst.comp hq).eventually self_mem_nhdsWithin
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hq₁.eventually hev).and hq₁')
  have hgood (n : ℕ) := (hn₀ (n + n₀) (Nat.le_add_left _ _)).1
    (hn₀ (n + n₀) (Nat.le_add_left _ _)).2.1 (hn₀ (n + n₀) (Nat.le_add_left _ _)).2.2
  have hshift := (tendsto_add_atTop_iff_nat n₀).2 hq₁
  have hunif : TendstoUniformlyOn (fun n ↦ f (q (n + n₀)).1) (f 0) atTop
      (ball (A.chart i x) ρ) := by
    have h0 : Tendsto (fun n ↦ (C : ℝ) * ‖(q (n + n₀)).1‖) atTop (𝓝 0) := by
      simpa using (hshift.norm).const_mul (C : ℝ)
    refine Metric.tendstoUniformlyOn_iff.2 fun δ hδ ↦ ?_
    filter_upwards [h0.eventually_lt_const hδ] with n hn z hz
    rw [dist_comm]
    exact ((hgood n).2.1 z hz).2.2.trans_lt hn
  have hp2 : 2 < p := by simpa [Complex.finrank_real_complex] using hp
  obtain ⟨hv, hlim⟩ := tendstoLocallyUniformlyOn_fderiv_of_eLpNorm_fderiv_le hp2 hp_top
    (half_pos hε) (half_lt_self hε) (((J.contDiffOn_inChart (u x)).of_le (by simp)).mono hεt)
    (fun w hw ↦ J.inChart_comp_inChart (u x) (hεt hw))
    (Ω := ⟨ball (A.chart i x) ρ, isOpen_ball⟩) (fun n ↦ (hgood n).1)
    (fun n z hz ↦ ((hgood n).2.1 z hz).1) (fun n z hz ↦ ((hgood n).2.1 z hz).2.1)
    (fun n ↦ (hgood n).2.2) hunif.tendstoLocallyUniformlyOn
  have hcont : ContinuousAt (fderiv ℝ (f 0)) (A.chart i x) :=
    (hv.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).continuousAt (ball_mem_nhds _ hρ)
  refine (tendsto_add_atTop_iff_nat n₀).1 ?_
  have hz : Tendsto (fun n ↦ (q (n + n₀)).2) atTop (𝓝 (A.chart i x)) :=
    (tendsto_add_atTop_iff_nat n₀).2 (tendsto_snd.comp hq)
  exact hlim.tendsto_apply_of_tendsto tendsto_id (mem_ball_self hρ)
    (tendsto_nhdsWithin_iff.2 ⟨hz, hz.eventually (ball_mem_nhds _ hρ)⟩) (hcont.tendsto.comp hz)

end Curves

end SobolevSection

end TauCeti
