/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.DivergenceForm
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Coordinates

/-!
# The Laplace-Beltrami operator in divergence form in a chart

In the Euclidean coordinates `ψ = TauCeti.Manifold.chartInvMap p` of a chart, with `ρ` the density
of the Riemannian volume and `a = ρ G⁻¹` the coefficient matrix
`TauCeti.Manifold.SobolevH1.chartMatrix p`, the Laplace-Beltrami operator satisfies

`ρ (Δ Φ) ∘ ψ = ∑ i, ∂ i (∑ j, a i j ∂ j (Φ ∘ ψ))`.

This file proves the formula for the smooth functions `Φ` whose coordinate reading is a test
function, in particular for the transplants of the Euclidean test functions, in terms of the
operator `TestFunction.divergenceFormCLM`. The proof compares the integrals of the two sides against
test functions, by Green's identity on the manifold and integration by parts in the coordinates.

## Main results

* `TauCeti.Manifold.chartWeighted_inner_mgradient_eq_sum`: the density-weighted coordinate reading
  of `⟨∇Φ, ∇Θ⟩` as a bilinear form in the partial derivatives.
* `TauCeti.Manifold.eqOn_chartWeighted_neg_laplaceBeltrami_divergenceForm`: the coordinate formula.
-/

public section

open Bundle Filter LineDeriv MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace Manifold Matrix Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The coordinates of the Euclidean gradient of the coordinate reading of `u` are the partial
derivatives of any function `v` which agrees with this reading near the point. -/
private theorem gradient_comp_chartInvMap_apply_eq_fderiv {p : M} {u : M → ℝ}
    {v : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ} {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (h : (fun z ↦ u (chartInvMap (I := I) p z)) =ᶠ[𝓝 y] v) (i : Fin (finrank ℝ E)) :
    ∇ (fun z ↦ u (chartInvMap (I := I) p z)) y i =
      fderiv ℝ v y (EuclideanSpace.basisFun _ ℝ i) := by
  rw [← h.fderiv_eq, EuclideanSpace.basisFun_apply, ← inner_gradient_left,
    EuclideanSpace.inner_single_right, one_mul, conj_trivial]

/-- **The inner product of two gradients in a chart.** If `φ` and `η` agree near `y` with the
coordinate readings of `Φ` and `Θ`, then the density-weighted coordinate reading of `⟨∇Φ, ∇Θ⟩` at
`y` is `∑ i, (∑ j, A i j ∂ j φ) ∂ i η`, where `A = SobolevH1.chartMatrix p y` is the inverse Gram
matrix multiplied by the volume density. -/
theorem chartWeighted_inner_mgradient_eq_sum [I.Boundaryless] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) {Φ Θ : M → ℝ}
    {φ η : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ}
    {y : EuclideanSpace ℝ (Fin (finrank ℝ E))}
    (hy : (finBasis ℝ E).euclideanEquivL.symm y ∈ (extChartAt I p).target)
    (hφ : (fun z ↦ Φ (chartInvMap (I := I) p z)) =ᶠ[𝓝 y] φ)
    (hη : (fun z ↦ Θ (chartInvMap (I := I) p z)) =ᶠ[𝓝 y] η) :
    chartWeighted (I := I) p (fun x ↦ ⟪mgradient I Φ x, mgradient I Θ x⟫_ℝ) y =
      ∑ i, (∑ j, SobolevH1.chartMatrix (I := I) p y i j *
        fderiv ℝ φ y (EuclideanSpace.basisFun _ ℝ j)) *
          fderiv ℝ η y (EuclideanSpace.basisFun _ ℝ i) := by
  rw [chartWeighted_apply, inner_mgradient_eq_matrixBilinearForm p hy]
  simp only [PDE.matrixBilinearForm_apply, dotProduct, Matrix.mulVec,
    gradient_comp_chartInvMap_apply_eq_fderiv hη, gradient_comp_chartInvMap_apply_eq_fderiv hφ,
    SobolevH1.chartMatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

variable [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The divergence form of the Laplace-Beltrami operator after integration against a test function
`η`, by Green's identity on `M` and integration by parts in the coordinates. -/
private theorem integral_smul_chartWeighted_neg_laplaceBeltrami (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {a : Fin (finrank ℝ E) → Fin (finrank ℝ E) → EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ}
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (haΩ : ∀ i j, ∀ y ∈ Ω, a i j y = SobolevH1.chartMatrix (I := I) p y i j)
    {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) {φ : 𝓓(Ω, ℝ)}
    (hΦφ : ∀ y ∈ Ω, Φ (chartInvMap (I := I) p y) = φ y) (η : 𝓓(Ω, ℝ)) :
    ∫ y, η y • chartWeighted (I := I) p (fun x ↦ -laplaceBeltrami I Φ x) y =
      ∫ y, η y • TestFunction.divergenceFormCLM Ω (EuclideanSpace.basisFun _ ℝ) a 0 φ y := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  obtain ⟨Θ, hΘ, hΘc, hΘs, hΘη⟩ := exists_contMDiff_eq_testFunction_chartInvMap (I := I) p hΩt η
  have hsupp (f : 𝓓(Ω, ℝ)) (g : EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ) :
      ∫ y, f y * g y = ∫ y in (Ω : Set _), f y * g y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (f.tsupport_subset h), zero_mul]).symm
  calc ∫ y, η y • chartWeighted (I := I) p (fun x ↦ -laplaceBeltrami I Φ x) y
      = ∫ y in (Ω : Set _), chartWeighted (I := I) p (fun x ↦ Θ x * -laplaceBeltrami I Φ x) y := by
        simp only [smul_eq_mul]
        rw [hsupp]
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ ?_
        simp only [chartWeighted_apply, hΘη y hy]
        ring
    _ = ∫ x, Θ x * -laplaceBeltrami I Φ x ∂riemannianVolume I M :=
        (integral_riemannianVolume_eq_setIntegral_chartWeighted p hΩt fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hΘs h), zero_mul]).symm
    _ = ∫ x, ⟪mgradient I Φ x, mgradient I Θ x⟫_ℝ ∂riemannianVolume I M := by
        simp only [mul_neg, integral_neg]
        rw [integral_mul_laplaceBeltrami (hΘ.of_le (by simp)) hΘc (hΦ.of_le (by simp)), neg_neg]
        simp only [real_inner_comm]
    _ = ∫ y in (Ω : Set _), chartWeighted (I := I) p
          (fun x ↦ ⟪mgradient I Φ x, mgradient I Θ x⟫_ℝ) y :=
        integral_riemannianVolume_eq_setIntegral_chartWeighted p hΩt fun x hx ↦ by
          rw [mgradient_eq_zero_of_notMem_tsupport fun h ↦ hx (hΘs h), inner_zero_right]
    _ = ∫ y in (Ω : Set _), ∑ i, (∑ j, a i j y * fderiv ℝ φ y (EuclideanSpace.basisFun _ ℝ j)) *
          fderiv ℝ η y (EuclideanSpace.basisFun _ ℝ i) := by
        refine setIntegral_congr_fun Ω.isOpen.measurableSet fun y hy ↦ ?_
        beta_reduce
        rw [chartWeighted_inner_mgradient_eq_sum p (hΩt hy)
          (eventually_of_mem (Ω.isOpen.mem_nhds hy) hΦφ)
          (eventually_of_mem (Ω.isOpen.mem_nhds hy) hΘη)]
        simp only [haΩ _ _ y hy]
    _ = ∫ y, ∑ i, (∑ j, a i j y * fderiv ℝ φ y (EuclideanSpace.basisFun _ ℝ j)) *
          fderiv ℝ η y (EuclideanSpace.basisFun _ ℝ i) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
          Finset.sum_eq_zero fun i _ ↦ by
            rw [← TestFunction.lineDerivOp_apply_eq_fderiv η, image_eq_zero_of_notMem_tsupport
              fun h ↦ hy (TestFunction.tsupport_subset _ h), mul_zero]
    _ = ∫ y, η y • TestFunction.divergenceFormCLM Ω (EuclideanSpace.basisFun _ ℝ) a 0 φ y := by
        rw [← TestFunction.integral_divergenceFormCLM_zero_mul _ ha]
        simp only [smul_eq_mul, mul_comm]

omit [MeasurableSpace M] [BorelSpace M] in
/-- **The Laplace-Beltrami operator in divergence form.** Let `Φ` be a smooth function whose
coordinate reading on `Ω` is a test function `φ` on `Ω`, and let `a i j` be smooth functions which
on `Ω` are the entries of `SobolevH1.chartMatrix p`, the inverse Gram matrix multiplied by the
volume density. Then the density-weighted coordinate reading of `-Δ Φ` is
`-∑ i, ∂ i (∑ j, a i j ∂ j φ)` on `Ω`. -/
theorem eqOn_chartWeighted_neg_laplaceBeltrami_divergenceForm (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target)
    {a : Fin (finrank ℝ E) → Fin (finrank ℝ E) → EuclideanSpace ℝ (Fin (finrank ℝ E)) → ℝ}
    (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (haΩ : ∀ i j, ∀ y ∈ Ω, a i j y = SobolevH1.chartMatrix (I := I) p y i j)
    {Φ : M → ℝ} (hΦ : ContMDiff I 𝓘(ℝ) ∞ Φ) {φ : 𝓓(Ω, ℝ)}
    (hΦφ : ∀ y ∈ Ω, Φ (chartInvMap (I := I) p y) = φ y) :
    EqOn (chartWeighted (I := I) p fun x ↦ -laplaceBeltrami I Φ x)
      (TestFunction.divergenceFormCLM Ω (EuclideanSpace.basisFun _ ℝ) a 0 φ) Ω := by
  borelize M
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hΔ : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I Φ) :=
    contMDiff_laplaceBeltrami (m := ∞) (k := ∞) (by simp) (by simp) (hΦ.of_le (by simp))
  have hcont : ContinuousOn (chartWeighted (I := I) p fun x ↦ -laplaceBeltrami I Φ x) Ω :=
    continuousOn_chartWeighted p hΩt hΔ.continuous.neg.continuousOn
  have hcont' :
      ContinuousOn (TestFunction.divergenceFormCLM Ω (EuclideanSpace.basisFun _ ℝ) a 0 φ) Ω :=
    (TestFunction.divergenceFormCLM Ω (EuclideanSpace.basisFun _ ℝ) a 0 φ).continuous.continuousOn
  refine Measure.eqOn_open_of_ae_eq (μ := volume) (Distribution.ofFun_injective (n := ⊤)
    (hcont.locallyIntegrableOn Ω.isOpen.measurableSet)
    (hcont'.locallyIntegrableOn Ω.isOpen.measurableSet) ?_) Ω.isOpen hcont hcont'
  ext η
  rw [Distribution.ofFun_apply (hcont.locallyIntegrableOn Ω.isOpen.measurableSet),
    Distribution.ofFun_apply (hcont'.locallyIntegrableOn Ω.isOpen.measurableSet)]
  exact integral_smul_chartWeighted_neg_laplaceBeltrami p hΩt ha haΩ hΦ hΦφ η

end TauCeti.Manifold
