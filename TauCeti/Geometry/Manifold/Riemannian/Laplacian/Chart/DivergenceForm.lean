/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.DivergenceForm
public import TauCeti.Analysis.PDE.Regularity.Interior.DivMatrixGradient
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart
import TauCeti.Analysis.PDE.Ellipticity.Regularity
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Divergence
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorField.CoordinateFrame.EuclideanGradient

/-!
# The Laplace-Beltrami operator in divergence form in a chart

In the Euclidean coordinates `ψ = TauCeti.Manifold.chartInvMap p` of a chart, with `ρ` the density
of the Riemannian volume and `a = ρ G⁻¹` the coefficient matrix
`TauCeti.Manifold.SobolevH1.chartMatrix p`, the Laplace-Beltrami operator satisfies

`ρ (Δ Φ) ∘ ψ = ∑ i, ∂ i (∑ j, a i j ∂ j (Φ ∘ ψ))`.

This file proves the formula at every point of the chart at which `Φ` is `C²`, for a `C¹` metric. It
is the coordinate formula `ρ div X = ∑ i, ∂ i (ρ Xⁱ)` for the divergence, applied to `X = ∇Φ`. For
`Φ` of class `C²` near the point, the right-hand side is `PDE.divMatrixGradient a (Φ ∘ ψ)`, the
operator for which the Euclidean estimates for divergence-form equations are stated. When the
coordinate reading of `Φ` is a test function, the right-hand side is given by the operator
`TestFunction.divergenceFormCLM`.

## Main results

* `TauCeti.Manifold.chartWeighted_laplaceBeltrami_eq_sum_fderiv`: the pointwise formula.
* `TauCeti.Manifold.eqOn_chartWeighted_laplaceBeltrami_divMatrixGradient`: the formula in terms of
  `PDE.divMatrixGradient`.
* `TauCeti.Manifold.eqOn_chartWeighted_neg_laplaceBeltrami_divergenceForm`: the formula for
  functions whose coordinate reading is a test function, in terms of
  `TestFunction.divergenceFormCLM`.
-/

public section

open Bundle Filter Module Riemannian.Tensor Set TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The coordinate flux of the gradient of `Φ` is `∑ j, a i j ∂ j (Φ ∘ ψ)`, where
`a = SobolevH1.chartMatrix p`. -/
private theorem chartFlux_mgradient_euclideanEquivL_symm [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) (Φ : M → ℝ)
    {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (finBasis ℝ E).euclideanEquivL.symm y ∈ (extChartAt I p).target)
    (i : Fin (finrank ℝ E)) :
    (finBasis ℝ E).chartFlux (chartVolumeDensity (I := I) p) p (mgradient I Φ) i
        ((finBasis ℝ E).euclideanEquivL.symm y) =
      ∑ j, SobolevH1.chartMatrix (I := I) p y i j *
        fderiv ℝ (fun z ↦ Φ (chartInvMap (I := I) p z)) y (EuclideanSpace.basisFun _ ℝ j) := by
  have hx : chartInvMap (I := I) p y ∈ (chartAt H p).source := by
    rw [← extChartAt_source (I := I), chartInvMap_apply]
    exact (extChartAt I p).map_target hy
  have hx' : chartInvMap (I := I) p y ∈ (trivializationAt E (TangentSpace I) p).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  rw [(finBasis ℝ E).chartFlux_apply_of_mem _ i hy, ← chartInvMap_apply, mgradient_def,
    rieszDual_eq_sum_chartLocalFrame p hx, map_sum]
  simp only [fderiv_comp_chartInvMap_basisFun p Φ hy, SobolevH1.chartMatrix_apply,
    Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  simp [localFrameCoeff_localFrame (finBasis ℝ E) hx', chartLocalFrame_def, Matrix.mulVec,
    dotProduct]

variable [IsManifold I 2 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **The Laplace-Beltrami operator in divergence form in a chart.** If `Φ` is `C²` at the point
with coordinates `y`, then the density-weighted coordinate reading of `Δ Φ` at `y` is
`∑ i, ∂ i (∑ j, a i j ∂ j (Φ ∘ ψ))`, where `ψ = chartInvMap p` is the inverse chart and
`a = SobolevH1.chartMatrix p` is the inverse Gram matrix multiplied by the volume density. -/
theorem chartWeighted_laplaceBeltrami_eq_sum_fderiv (p : M) {Φ : M → ℝ}
    {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (finBasis ℝ E).euclideanEquivL.symm y ∈ (extChartAt I p).target)
    (hΦ : ContMDiffAt I 𝓘(ℝ) 2 Φ (chartInvMap (I := I) p y)) :
    chartWeighted (I := I) p (laplaceBeltrami I Φ) y =
      ∑ i, fderiv ℝ (fun z ↦ ∑ j, SobolevH1.chartMatrix (I := I) p z i j *
        fderiv ℝ (fun w ↦ Φ (chartInvMap (I := I) p w)) z (EuclideanSpace.basisFun _ ℝ j)) y
          (EuclideanSpace.basisFun _ ℝ i) := by
  let e := (finBasis ℝ E).euclideanEquivL
  rw [chartInvMap_apply] at hΦ
  rw [chartWeighted_apply, laplaceBeltrami_def, chartInvMap_apply,
    ← sum_fderiv_chartFlux_eq_chartVolumeDensity_mul_divergence p hy
      (mdifferentiableAt_mgradient hΦ)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hflux : (fun z ↦ ∑ j, SobolevH1.chartMatrix (I := I) p z i j *
      fderiv ℝ (fun w ↦ Φ (chartInvMap (I := I) p w)) z (EuclideanSpace.basisFun _ ℝ j)) =ᶠ[𝓝 y]
      (finBasis ℝ E).chartFlux (chartVolumeDensity (I := I) p) p (mgradient I Φ) i ∘ e.symm := by
    filter_upwards [((isOpen_extChartAt_target p).preimage e.symm.continuous).mem_nhds hy] with z hz
    exact (chartFlux_mgradient_euclideanEquivL_symm p Φ hz i).symm
  rw [hflux.fderiv_eq, e.symm.comp_right_fderiv]
  simp [e]

/-- **The Laplace-Beltrami operator as a Euclidean divergence-form operator.** On an open set `s` of
coordinates on which `Φ` is `C²`, the density-weighted coordinate reading of `Δ Φ` is
`div(a ∇(Φ ∘ ψ))`, where `ψ = chartInvMap p` is the inverse chart and `a = SobolevH1.chartMatrix p`
is the inverse Gram matrix multiplied by the volume density. -/
theorem eqOn_chartWeighted_laplaceBeltrami_divMatrixGradient (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (finrank ℝ E)))} (hs : IsOpen s)
    (hst : MapsTo (finBasis ℝ E).euclideanEquivL.symm s (extChartAt I p).target)
    {Φ : M → ℝ} (hΦ : ∀ y ∈ s, ContMDiffAt I 𝓘(ℝ) 2 Φ (chartInvMap (I := I) p y)) :
    EqOn (chartWeighted (I := I) p (laplaceBeltrami I Φ))
      (PDE.divMatrixGradient (SobolevH1.chartMatrix (I := I) p)
        fun y ↦ Φ (chartInvMap (I := I) p y)) s := by
  have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  have hg : ContDiffOn ℝ 2 (fun y ↦ Φ (chartInvMap (I := I) p y)) s := fun y hy ↦
    ((hΦ y hy).comp_contMDiffWithinAt y (contMDiffOn_chartInvMap p hst y hy)).contDiffWithinAt
  have hflux (i : Fin (finrank ℝ E)) := PDE.contDiffOn_matrixBilinearForm_apply
    (SobolevH1.contDiffOn_chartMatrix (I := I) (k := 1) p hst)
    (contDiffOn_const (c := EuclideanSpace.basisFun _ ℝ i))
    (hg.gradient_of_isOpen hs (by norm_num))
  intro y hy
  rw [chartWeighted_laplaceBeltrami_eq_sum_fderiv p (hst hy) (hΦ y hy),
    PDE.divMatrixGradient_eqOn_sum_fderiv hs (fun i ↦ (hflux i).differentiableOn one_ne_zero) hy]
  simp only [PDE.matrixBilinearForm_basisFun_left, inner_gradient_left]

/-- **The Laplace-Beltrami operator in divergence form on test functions.** Let `Φ` be a function
whose coordinate reading on `Ω` is a test function `φ` on `Ω`, and let `a i j` be smooth functions
which on `Ω` are the entries of `SobolevH1.chartMatrix p`, the inverse Gram matrix multiplied by the
volume density. Then the density-weighted coordinate reading of `-Δ Φ` is
`-∑ i, ∂ i (∑ j, a i j ∂ j φ)` on `Ω`. -/
theorem eqOn_chartWeighted_neg_laplaceBeltrami_divergenceForm (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {a : Fin (finrank ℝ E) → Fin (finrank ℝ E) → EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ}
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (haΩ : ∀ i j, ∀ y ∈ Ω, a i j y = SobolevH1.chartMatrix (I := I) p y i j)
    {Φ : M → ℝ} {φ : 𝓓(Ω, ℝ)} (hΦφ : ∀ y ∈ Ω, Φ (chartInvMap (I := I) p y) = φ y) :
    EqOn (chartWeighted (I := I) p fun x ↦ -laplaceBeltrami I Φ x)
      (TestFunction.divergenceFormCLM Ω (EuclideanSpace.basisFun _ ℝ) a 0 φ) Ω := by
  intro y hy
  -- On the chart set, `Φ` is the test function `φ` read through the chart, hence `C²`.
  have hΦ : ContMDiffAt I 𝓘(ℝ) 2 Φ (chartInvMap (I := I) p y) := by
    refine ((contMDiffOn_comp_euclideanEquivL_extChartAt p
      (φ.contDiff.of_le (by simp)).contDiffOn).congr fun x hx ↦ ?_).contMDiffAt
        ((isOpen_chartSet p Ω).mem_nhds (chartInvMap_mem_chartSet hΩt hy))
    rw [← hΦφ _ (mapsTo_euclideanEquivL_extChartAt_chartSet p Ω hx),
      chartInvMap_euclideanEquivL_extChartAt (chartSet_subset_source p Ω hx)]
  have hΔ := chartWeighted_laplaceBeltrami_eq_sum_fderiv p (hΩt hy) hΦ
  rw [chartWeighted_apply] at hΔ ⊢
  have h0 : ContDiff ℝ ∞ (0 : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ) := contDiff_const
  rw [mul_neg, hΔ, TestFunction.divergenceFormCLM_apply_apply _ ha h0]
  simp only [Pi.zero_apply, zero_mul, add_zero, neg_inj]
  refine Finset.sum_congr rfl fun i _ ↦ DFunLike.congr_fun (EventuallyEq.fderiv_eq ?_) _
  filter_upwards [Ω.isOpen.mem_nhds hy] with z hz
  have hz' : (fun w ↦ Φ (chartInvMap (I := I) p w)) =ᶠ[𝓝 z] φ :=
    eventually_of_mem (Ω.isOpen.mem_nhds hz) hΦφ
  simp only [haΩ _ _ z hz, hz'.fderiv_eq]

end TauCeti.Manifold
