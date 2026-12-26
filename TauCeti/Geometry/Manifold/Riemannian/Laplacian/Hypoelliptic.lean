/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Distribution.WaveFrontSet.DivergenceForm
import TauCeti.Geometry.Manifold.ContMDiff.LocalRepresentative
import TauCeti.Geometry.Manifold.Riemannian.Laplacian.Chart.DivergenceForm
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Chart.EuclideanCoordinates
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-!
# Hypoellipticity of the Laplacian with a smooth potential on a Riemannian manifold

Let `M` be a smooth Riemannian manifold without boundary, `V` a smooth real function and `f` a
smooth complex function. If a locally integrable function `u` solves `-Δ u + V u = f` weakly, that
is, `∫ (-Δ Φ + V Φ) u dV = ∫ Φ f dV` for every smooth compactly supported real function `Φ`, then
`u` agrees almost everywhere with a smooth function. Neither compactness nor completeness of `M` is
assumed, and `u` is not assumed to have weak derivatives. This is the form of elliptic regularity
needed for the maximal Laplacian, whose domain a priori contains only square-integrable functions.

In a chart, `-Δ + V`, multiplied by the volume density, is an elliptic operator in divergence form
with smooth coefficients
(`TauCeti.Manifold.eqOn_chartWeighted_neg_laplaceBeltrami_divergenceForm`), which is hypoelliptic
by the elliptic regularity of the wave front set
(`MeasureTheory.LocallyIntegrableOn.exists_contDiffOn_ae_eq_of_divergenceForm`).

## Main results

* `MeasureTheory.LocallyIntegrable.exists_contMDiff_ae_eq_of_neg_laplaceBeltrami`: weak solutions of
  `-Δ u + V u = f` with smooth `V` and `f` are smooth.
-/

public section

open Bundle Filter MeasureTheory Metric Module Set TauCeti TauCeti.Manifold TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace Manifold Matrix Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

namespace TauCeti.Manifold

/-- Every point `p` has a coordinate ball `Ω` with compact closure in the chart target. -/
private theorem exists_opens_closure_subset_target [I.Boundaryless] (p : M) :
    ∃ Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E))),
      (finBasis ℝ E).euclideanEquivL (extChartAt I p p) ∈ Ω ∧
        ∃ K : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))), IsCompact K ∧ (Ω : Set _) ⊆ K ∧
          MapsTo (finBasis ℝ E).euclideanEquivL.symm K (extChartAt I p).target := by
  let e := (finBasis ℝ E).euclideanEquivL
  have hopen : IsOpen (e.symm ⁻¹' (extChartAt I p).target) :=
    (isOpen_extChartAt_target p).preimage e.symm.continuous
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.1 (hopen.mem_nhds
    (show e (extChartAt I p p) ∈ _ by simp [e]))
  exact ⟨⟨ball _ r, isOpen_ball⟩, mem_ball_self hr, closedBall _ r, isCompact_closedBall _ r,
    ball_subset_closedBall, hball⟩

/-- The coefficient matrix of the Laplacian in a chart is positive definite, as a statement about
the quadratic form `∑ i, ∑ j, A i j ξ i ξ j`. -/
private theorem sum_chartMatrix_mul_inner_mul_inner_pos [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M)
    {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (finBasis ℝ E).euclideanEquivL.symm y ∈ (extChartAt I p).target)
    {ξ : EuclideanSpace ℝ (Fin (finrank ℝ E))} (hξ : ξ ≠ 0) :
    0 < ∑ i, ∑ j, SobolevH1.chartMatrix (I := I) p y i j *
      (⟪EuclideanSpace.basisFun _ ℝ i, ξ⟫_ℝ * ⟪EuclideanSpace.basisFun _ ℝ j, ξ⟫_ℝ) := by
  have hpos := (SobolevH1.posDef_chartMatrix (I := I) p hy).dotProduct_mulVec_pos
    (x := ξ.ofLp) (by simpa using hξ)
  refine hpos.trans_eq ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, map_one, one_mul]
  ring

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-- **The equation `-Δ u + V u = f` in a chart.** If `u` is a weak solution, then its coordinate
reading is a weak solution of the divergence-form equation whose coefficients on `Ω` are those of
the Laplacian, multiplied by the volume density `ρ`, with potential `ρ V` and right-hand side
`ρ f`. -/
private theorem integral_divergenceForm_smul_comp_chartInvMap (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {a : Fin (finrank ℝ E) → Fin (finrank ℝ E) → EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ}
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (haΩ : ∀ i j, ∀ y ∈ Ω, a i j y = SobolevH1.chartMatrix (I := I) p y i j)
    {V : M → ℝ} {W : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} (hW : ContDiff ℝ ∞ W)
    (hWΩ : ∀ y ∈ Ω, W y = chartWeighted (I := I) p V y) {u f : M → ℂ}
    (h : ∀ Φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ Φ → HasCompactSupport Φ →
      ∫ x, (-laplaceBeltrami I Φ x + V x * Φ x) • u x ∂riemannianVolume I M =
        ∫ x, Φ x • f x ∂riemannianVolume I M) (φ : 𝓓(Ω, ℝ)) :
    ∫ y, TestFunction.divergenceFormCLM Ω (EuclideanSpace.basisFun _ ℝ) a W φ y •
        u (chartInvMap (I := I) p y) =
      ∫ y, φ y • (chartVolumeDensity (I := I) p (chartInvMap (I := I) p y) •
        f (chartInvMap (I := I) p y)) := by
  let ψ := chartInvMap (I := I) p
  let ρ (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) : ℝ := chartVolumeDensity (I := I) p (ψ y)
  obtain ⟨Φ, hΦ, hΦc, hΦs, hΦφ⟩ := exists_contMDiff_eq_testFunction_chartInvMap (I := I) p hΩt φ
  have hΦ0 (x : M) (hx : x ∉ chartSet (I := I) p Ω) : Φ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΦs h)
  have hsupp (θ : 𝓓(Ω, ℝ)) (w : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℂ) :
      ∫ y, θ y • w y = ∫ y in (Ω : Set _), θ y • w y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (θ.tsupport_subset h), zero_smul]).symm
  have hΔ := eqOn_chartWeighted_neg_laplaceBeltrami_divergenceForm p hΩt ha haΩ hΦ hΦφ
  calc ∫ y, TestFunction.divergenceFormCLM Ω (EuclideanSpace.basisFun _ ℝ) a W φ y • u (ψ y)
      = ∫ y in (Ω : Set _), ρ y • ((-laplaceBeltrami I Φ (ψ y) + V (ψ y) * Φ (ψ y)) •
          u (ψ y)) := by
        rw [hsupp]
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ ?_
        have hΔy := hΔ hy
        rw [chartWeighted_apply] at hΔy
        have hWy : W y = ρ y * V (ψ y) := by rw [hWΩ y hy, chartWeighted_apply]
        rw [← mul_smul, TestFunction.divergenceFormCLM_apply_eq_add _ a hW, ← hΔy, hWy, ← hΦφ y hy]
        congr 1
        ring
    _ = ∫ x, (-laplaceBeltrami I Φ x + V x * Φ x) • u x ∂riemannianVolume I M :=
        (integral_riemannianVolume_eq_setIntegral_smul p hΩt
          (h := fun x ↦ (-laplaceBeltrami I Φ x + V x * Φ x) • u x) fun x hx ↦ by
          rw [hΦ0 x hx, laplaceBeltrami_eq_zero_of_notMem_tsupport I fun h ↦ hx (hΦs h)]
          simp).symm
    _ = ∫ x, Φ x • f x ∂riemannianVolume I M := h Φ hΦ hΦc
    _ = ∫ y in (Ω : Set _), ρ y • (Φ (ψ y) • f (ψ y)) :=
        integral_riemannianVolume_eq_setIntegral_smul p hΩt (h := fun x ↦ Φ x • f x) fun x hx ↦ by
          rw [hΦ0 x hx, zero_smul]
    _ = ∫ y, φ y • (ρ y • f (ψ y)) := by
        rw [hsupp]
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ ?_
        simp only [ψ, hΦφ y hy, smul_comm (ρ y)]

/-- **The Laplacian with a smooth potential is hypoelliptic on a Riemannian manifold.** Let `V` and
`f` be smooth and let `u` be locally integrable with `∫ (-Δ Φ + V Φ) u dV = ∫ Φ f dV` for every
smooth compactly supported real function `Φ`. Then `u` agrees almost everywhere with a smooth
function. -/
theorem _root_.MeasureTheory.LocallyIntegrable.exists_contMDiff_ae_eq_of_neg_laplaceBeltrami
    {V : M → ℝ} (hV : ContMDiff I 𝓘(ℝ) ∞ V) {u f : M → ℂ}
    (hu : LocallyIntegrable u (riemannianVolume I M)) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f)
    (h : ∀ Φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ Φ → HasCompactSupport Φ →
      ∫ x, (-laplaceBeltrami I Φ x + V x * Φ x) • u x ∂riemannianVolume I M =
        ∫ x, Φ x • f x ∂riemannianVolume I M) :
    ∃ g : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ g ∧ u =ᵐ[riemannianVolume I M] g := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold I (∞ + 1) M := by simpa using ‹IsManifold I ∞ M›
  refine exists_contMDiff_ae_eq_of_locally fun p ↦ ?_
  obtain ⟨Ω, hpΩ, K, hK, hΩK, hKt⟩ := exists_opens_closure_subset_target (I := I) p
  have hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target :=
    hKt.mono_left hΩK
  let ψ := chartInvMap (I := I) p
  let ρ (y : EuclideanSpace ℝ (Fin (finrank ℝ E))) : ℝ := chartVolumeDensity (I := I) p (ψ y)
  -- The coefficients are smooth near the compact set `K`; replace them by global functions.
  let U : Set (EuclideanSpace ℝ (Fin (finrank ℝ E))) :=
    (finBasis ℝ E).euclideanEquivL.symm ⁻¹' (extChartAt I p).target
  have hU : IsOpen U :=
    (isOpen_extChartAt_target p).preimage (finBasis ℝ E).euclideanEquivL.symm.continuous
  have hUt : MapsTo (finBasis ℝ E).euclideanEquivL.symm U (extChartAt I p).target :=
    mapsTo_preimage _ _
  choose a ha _ _ _ haK using fun i j ↦
    (SobolevH1.contDiffOn_chartMatrix (I := I) (k := ∞) p hUt i j)
      |>.exists_contDiff_eventuallyEq_on_isCompact hK hU hKt
  obtain ⟨W, hW, -, -, -, hWK⟩ :=
    (contDiffOn_chartWeighted (I := I) (k := ∞) p hUt (g := V) hV.contMDiffOn)
      |>.exists_contDiff_eventuallyEq_on_isCompact hK hU hKt
  have hρ : ContDiffOn ℝ ∞ ρ Ω := contDiffOn_chartVolumeDensity_chartInvMap (k := ∞) p hΩt
  have hfψ : ContDiffOn ℝ ∞ (fun y ↦ ρ y • f (ψ y)) Ω :=
    hρ.smul (hf.comp_contMDiffOn (contMDiffOn_chartInvMap p hΩt)).contDiffOn
  -- The coordinate reading of `u` is integrable on `Ω`.
  have hsub : chartSet (I := I) p Ω ⊆ ψ '' K := fun x hx ↦
    ⟨_, hΩK (mapsTo_euclideanEquivL_extChartAt_chartSet p Ω hx),
      chartInvMap_euclideanEquivL_extChartAt (chartSet_subset_source p Ω hx)⟩
  have huψ : LocallyIntegrableOn (fun y ↦ u (ψ y)) Ω :=
    IntegrableOn.locallyIntegrableOn <| integrableOn_comp_chartInvMap p hK hΩK hKt <|
      (hu.integrableOn_isCompact
        (hK.image_of_continuousOn (continuousOn_chartInvMap p hKt))).mono_set hsub
  have haΩ (i j) (y) (hy : y ∈ Ω) : a i j y = SobolevH1.chartMatrix (I := I) p y i j :=
    (haK i j y (hΩK hy)).eq_of_nhds
  obtain ⟨g, hg, hug⟩ := huψ.exists_contDiffOn_ae_eq_of_divergenceForm
    (EuclideanSpace.basisFun _ ℝ) (a := a) (V := W) ha hW (fun y hy ξ hξ ↦ by
      simpa only [haΩ _ _ y hy] using (sum_chartMatrix_mul_inner_mul_inner_pos p (hΩt hy) hξ).ne')
    hfψ (integral_divergenceForm_smul_comp_chartInvMap p hΩt ha haΩ hW
      (fun y hy ↦ (hWK y (hΩK hy)).eq_of_nhds) h)
  refine ⟨chartSet (I := I) p Ω, (isOpen_chartSet p Ω).mem_nhds (mem_chartSet_self p hpΩ),
    fun x ↦ g ((finBasis ℝ E).euclideanEquivL (extChartAt I p x)), ?_, ?_⟩
  · exact contMDiffOn_comp_euclideanEquivL_extChartAt p hg
  · refine (ae_eq_restrict_chartSet_iff p hΩt).2 (hug.trans ?_)
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with y hy
    rw [euclideanEquivL_extChartAt_chartInvMap (hΩt hy)]

end TauCeti.Manifold
