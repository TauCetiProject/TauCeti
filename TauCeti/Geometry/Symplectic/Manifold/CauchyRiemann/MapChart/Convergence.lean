/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Exponential
public import TauCeti.Geometry.Symplectic.Manifold.CauchyRiemann
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Autonomous
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.MapChart.Convergence
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# `W^{1,p}` convergence of pseudoholomorphic curves is `C¹` convergence

Let `u : S → N` be a smooth map from a compact Riemann surface to a Riemannian manifold. The maps
near `u` are the maps `exp_u ξ : x ↦ exp_{u x} (ξ x)`, where `ξ` is a small section of `u^* TN` of
class `W^{1,p}` with `2 < p` (`TauCeti.SobolevSection.expChart`). As `ξ → 0` in `W^{1,p}`, the maps
`exp_u ξ` converge uniformly to `u`, by the Sobolev embedding
(`TauCeti.SobolevSection.tendsto_expChart`); their first derivatives converge only in `L^p`. This
file proves that if the maps `exp_u ξ` are pseudoholomorphic then their first derivatives converge
uniformly as well.

In a bundle chart of `u^* TN` and a chart of `N`, the map `exp_u ξ` is a composite
`z ↦ Θ (z, ξ z)` with a fixed smooth map `Θ`. Hence for small `ξ` these maps have uniformly small
oscillation on a small disc, and by the chain rule their derivatives are uniformly bounded in `L^p`.
In the same charts pseudoholomorphic curves are solutions of `∂ₛf + J(f) ∂ₜf = 0`, and solutions
which converge uniformly and have derivatives bounded in `L^p` converge in `C¹` on compact subsets,
by elliptic regularity.

## Main results

* `TauCeti.SobolevSection.tendsto_fderiv_expChart_of_isPseudoholomorphic`: among the `ξ` for which
  `exp_u ξ` is pseudoholomorphic, the derivatives of `exp_u ξ` in charts converge locally uniformly
  to those of `u`.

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

section Atlas

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
  {F : Type*} [NormedAddCommGroup F]
  {V : S → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] {A : FiniteBundleAtlas ℂ S F V}

private theorem image_subset_extChartAt_target (i : Fin A.n) :
    (A.image i : Set ℂ) ⊆ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).target := by
  rw [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id, modelWithCornersSelf_coe,
    range_id, inter_univ]
  exact fun z hz ↦ (A.image_subset_target_inter_preimage_baseSet i hz).1

end Atlas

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

private theorem contDiffAt_extChartAt_comp_expReading (huU : ∀ x, u x ∈ U) {i : Fin A.n} {x : S}
    (hx : x ∈ A.dom i) :
    ContDiffAt ℝ 1 (extChartAt I' (u x) ∘ expReading hu hU hr i) (A.chart i x, 0) := by
  refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp _ ?_
    ((contMDiffAt_expReading hu hU hr huU hx).of_le (by simp)))
  rw [expReading_apply_zero hu hU hr hx]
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
  rw [expReading_apply_zero hu hU hr hx] at h
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1
    (h.eventually (extChartAt_source_mem_nhds (I := I') (u x)))
  obtain ⟨ρ, hρ, hρQ⟩ := Metric.eventually_nhds_iff_ball.1 hQ
  refine ⟨ρ, hρ, hP.mono fun ξ hξ z hz hzi ↦ ?_⟩
  rw [← expReading_coord hu hU hr hc i ξ hzi]
  exact hPQ hξ (hρQ z hz)

/-- Near `x`, the pseudoholomorphic curves `exp_u ξ` with `ξ` near `0` satisfy the hypotheses of
`TauCeti.tendstoLocallyUniformlyOn_fderiv_of_fderiv_add_eq_zero_of_eLpNorm_fderiv_le` with uniform
constants. -/
private theorem exists_eventually_dist_reading_le_and_eLpNorm_fderiv_le
    (hp : (finrank ℝ ℂ : ℝ≥0∞) < p) (huU : ∀ x, u x ∈ U) (J : SmoothAlmostComplexStructure I' N)
    {i : Fin A.n} {x : S} (hx : x ∈ A.dom i) {r' : ℝ} (hr' : 0 < r') :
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
  have hval : (extChartAt I' (u x) ∘ expReading hu hU hr i) (A.chart i x, 0) =
      extChartAt I' (u x) (u x) := by rw [Function.comp_apply, expReading_apply_zero hu hU hr hx]
  obtain ⟨ρ₁, hρ₁, hρ₁i, B, C, hev⟩ :=
    exists_eventually_dist_comp_coord_le_and_eLpNorm_weakFDeriv_le hc hxi
      (contDiffAt_extChartAt_comp_expReading hu hU hr huU hx) hr'
  -- On a smaller ball, the curves stay in the chart at `u x`.
  obtain ⟨ρ₂, hρ₂, hsource⟩ := exists_eventually_forall_expChart_mem_source (p := p) hu hU hr hp huU
    hx
  have hsub₁ : ball (A.chart i x) (min ρ₁ ρ₂) ⊆ ball (A.chart i x) ρ₁ :=
    ball_subset_ball (min_le_left _ _)
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, B, C, ?_⟩
  filter_upwards [hev, hsource] with ξ ⟨hξ, D, hD, hDB⟩ hsrc hsm hJξ
  have hread (ζ : SobolevSection A volume p 1) {z : ℂ} (hz : z ∈ ball (A.chart i x) ρ₁) :
      (extChartAt I' (u x) ∘ expReading hu hU hr i) (z, A.coord i (toSection ζ) z) =
        (extChartAt I' (u x) ∘ expChart hu hc hU hr ζ ∘
          (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm) z := by
    simp only [Function.comp_apply]
    rw [expReading_coord hu hU hr hc i ζ (hρ₁i hz), extChartAt_model_symm_eq_chartAt_symm]
  have hread₀ {z : ℂ} (hz : z ∈ ball (A.chart i x) ρ₁) :
      (extChartAt I' (u x) ∘ expReading hu hU hr i) (z, 0) =
        (extChartAt I' (u x) ∘ expChart hu hc hU hr (0 : SobolevSection A volume p 1) ∘
          (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm) z := by
    rw [← hread 0 hz, A.coord_eq_zero (hρ₁i hz) (congrFun (toSection_zero hc) _)]
  obtain ⟨hf, hCR⟩ := contDiffOn_and_fderiv_add_eq_zero hsm hJξ
    ((hsub₁.trans hρ₁i).trans (image_subset_extChartAt_target i)) fun z hz ↦ by
      rw [extChartAt_model_symm_eq_chartAt_symm]
      exact hsrc z (ball_subset_ball (min_le_right _ _) hz) (hρ₁i (hsub₁ hz))
  refine ⟨hf, fun z hz ↦ ⟨?_, hCR z hz, ?_⟩, ?_⟩
  · have h := (hξ z (hsub₁ hz)).1
    rwa [hread ξ (hsub₁ hz), hval] at h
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
theorem tendsto_fderiv_expChart_of_isPseudoholomorphic (hp : (finrank ℝ ℂ : ℝ≥0∞) < p)
    (hp_top : p ≠ ⊤) (huU : ∀ x, u x ∈ U) (J : SmoothAlmostComplexStructure I' N) {i : Fin A.n}
    {x : S} (hx : x ∈ A.dom i) :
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
  obtain ⟨ρ, hρ, B, C, hev⟩ := exists_eventually_dist_reading_le_and_eLpNorm_fderiv_le
    (A := A) (p := p) hu hU hr hp huU J hx (half_pos hε)
  have hf₀ : extChartAt I' (u x) ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) (A.center i)).symm = f 0 := by
    simp only [hfdef, e, expChart_zero]
  rw [hf₀, extChartAt_model_apply_eq_chartAt_apply]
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
  obtain ⟨hv, hlim⟩ :=
    tendstoLocallyUniformlyOn_fderiv_of_fderiv_add_eq_zero_of_eLpNorm_fderiv_le hp2 hp_top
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
