/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.DivergenceForm
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Regularity.Chart
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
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
operator `TestFunction.divergenceForm`. The proof compares the integrals of the two sides against
test functions, by Green's identity on the manifold and integration by parts in the coordinates.

## Main results

* `TauCeti.Manifold.exists_contMDiff_eq_testFunction_chartInvMap`: a test function on a coordinate
  domain is the coordinate reading of a compactly supported smooth function on the manifold.
* `TauCeti.Manifold.eqOn_chartWeighted_neg_laplaceBeltrami_divergenceForm`: the coordinate formula.
-/

public section

open Bundle Filter LineDeriv MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace Manifold Matrix Topology

namespace TestFunction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}
  {ι : Type*} [Fintype ι]

/-- **Integration by parts for a divergence-form operator**: with `L = divergenceForm b a 0`,
`∫ (L φ) η = ∫ ∑ i, ∑ j, a i j ∂_{b j} φ ∂_{b i} η`. -/
theorem integral_divergenceForm_zero_mul [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) {a : ι → ι → E → ℝ} (ha : ∀ i j, ContDiff ℝ ∞ (a i j))
    (φ η : 𝓓(Ω, ℝ)) :
    ∫ x, divergenceForm b a 0 φ x * η x =
      ∫ x, ∑ i, (∑ j, a i j x * fderiv ℝ φ x (b j)) * fderiv ℝ η x (b i) := by
  have hint (f g : 𝓓(Ω, ℝ)) : Integrable fun x ↦ f x * g x :=
    (f.continuous.mul g.continuous).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  have hdiff (f : 𝓓(Ω, ℝ)) : Differentiable ℝ f := f.contDiff.differentiable (by simp)
  let F (i : ι) : 𝓓(Ω, ℝ) := ∑ j, smulLeftCLM Ω ℝ ⊤ (a i j) (∂_{b j} φ)
  have hF (i : ι) (x : E) : F i x = ∑ j, a i j x * fderiv ℝ φ x (b j) := by
    simp only [F, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smulLeftCLM_apply_apply (by simpa using ha i j), lineDerivOp_apply_eq_fderiv, smul_eq_mul]
  have hparts (i : ι) : -∫ x, ∂_{b i} (F i) x * η x = ∫ x, F i x * fderiv ℝ η x (b i) := by
    simp only [lineDerivOp_apply_eq_fderiv]
    refine (integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ (hint _ _)
      (fun x _ ↦ hdiff _ x) (fun x _ ↦ hdiff _ x)).symm
    · simpa only [lineDerivOp_apply_eq_fderiv] using hint (∂_{b i} (F i)) η
    · simpa only [lineDerivOp_apply_eq_fderiv] using hint (F i) (∂_{b i} η)
  have hdiv (x : E) : divergenceForm b a 0 φ x * η x = -∑ i, ∂_{b i} (F i) x * η x := by
    have h0 : smulLeftCLM Ω ℝ ⊤ (0 : E → ℝ) φ = 0 := by
      ext y
      simp [smulLeftCLM_apply_apply (n := ⊤) (g := (0 : E → ℝ)) contDiff_const]
    rw [divergenceForm_def, h0, add_zero, FunLike.coe_neg, Pi.neg_apply, neg_mul,
      FunLike.coe_sum,
      Finset.sum_apply, Finset.sum_mul]
  simp only [hdiv, ← hF]
  rw [integral_neg, integral_finsetSum _ fun i _ ↦ hint _ _, integral_finsetSum _ fun i _ ↦ by
      simpa only [lineDerivOp_apply_eq_fderiv] using hint (F i) (∂_{b i} η),
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ hparts i

end TestFunction

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- A test function on an open set `Ω` of Euclidean coordinates in the chart at `p` is the
coordinate reading of a smooth function on `M` with compact support in `chartSet p Ω`. -/
theorem exists_contMDiff_eq_testFunction_chartInvMap (p : M)
    {Ω : Opens (EuclideanSpace ℝ (Fin (finrank ℝ E)))}
    (hΩt : MapsTo (finBasis ℝ E).euclideanEquivL.symm Ω (extChartAt I p).target) (φ : 𝓓(Ω, ℝ)) :
    ∃ Φ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ Φ ∧ HasCompactSupport Φ ∧
      tsupport Φ ⊆ chartSet (I := I) p Ω ∧ ∀ y ∈ Ω, Φ (chartInvMap (I := I) p y) = φ y := by
  have hφΩ : tsupport (φ : _ → ℝ) ⊆ (Ω : Set _) := φ.tsupport_subset
  obtain ⟨Φ, hΦ, hΦc, hΦs, hΦφ⟩ := exists_contMDiff_comp_extChartAt_symm_comp_symm_eq (I := I)
    (n := ∞) (c := p) (finBasis ℝ E).euclideanEquivL φ.contDiff φ.hasCompactSupport
    fun y hy ↦ hΩt (hφΩ hy)
  refine ⟨Φ, hΦ, hΦc, hΦs.trans ?_, fun y hy ↦ by rw [chartInvMap_apply, hΦφ _ (hΩt hy)]⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  simpa only [chartInvMap_apply] using chartInvMap_mem_chartSet hΩt (hφΩ hy)

variable [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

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
      (TestFunction.divergenceForm (EuclideanSpace.basisFun _ ℝ) a 0 φ) Ω := by
  borelize M
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have hΔ : ContMDiff I 𝓘(ℝ) ∞ (laplaceBeltrami I Φ) :=
    contMDiff_laplaceBeltrami (m := ∞) (k := ∞) (by simp) (by simp) (hΦ.of_le (by simp))
  have hcont : ContinuousOn (chartWeighted (I := I) p fun x ↦ -laplaceBeltrami I Φ x) Ω :=
    continuousOn_chartWeighted p hΩt hΔ.continuous.neg.continuousOn
  have hcont' : ContinuousOn (TestFunction.divergenceForm (EuclideanSpace.basisFun _ ℝ) a 0 φ) Ω :=
    (TestFunction.divergenceForm (EuclideanSpace.basisFun _ ℝ) a 0 φ).continuous.continuousOn
  refine Measure.eqOn_open_of_ae_eq (μ := volume) (Distribution.ofFun_injective (n := ⊤)
    (hcont.locallyIntegrableOn Ω.isOpen.measurableSet)
    (hcont'.locallyIntegrableOn Ω.isOpen.measurableSet) ?_) Ω.isOpen hcont hcont'
  -- Compare the two sides after integration against a test function `η`.
  ext η
  rw [Distribution.ofFun_apply (hcont.locallyIntegrableOn Ω.isOpen.measurableSet),
    Distribution.ofFun_apply (hcont'.locallyIntegrableOn Ω.isOpen.measurableSet)]
  obtain ⟨Θ, hΘ, hΘc, hΘs, hΘη⟩ := exists_contMDiff_eq_testFunction_chartInvMap (I := I) p hΩt η
  have hreading {u : M → ℝ} {θ : 𝓓(Ω, ℝ)} (h : ∀ y ∈ Ω, u (chartInvMap (I := I) p y) = θ y)
      {y : EuclideanSpace ℝ (Fin (finrank ℝ E))} (hy : y ∈ Ω) (i : Fin (finrank ℝ E)) :
      ∇ (fun z ↦ u (chartInvMap (I := I) p z)) y i =
        fderiv ℝ θ y (EuclideanSpace.basisFun _ ℝ i) := by
    have hev : (fun z ↦ u (chartInvMap (I := I) p z)) =ᶠ[𝓝 y] θ :=
      eventually_of_mem (Ω.isOpen.mem_nhds hy) h
    rw [← hev.fderiv_eq, EuclideanSpace.basisFun_apply, ← inner_gradient_left,
      EuclideanSpace.inner_single_right, one_mul, conj_trivial]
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
        simp only [chartWeighted_apply]
        rw [inner_mgradient_eq_matrixBilinearForm p (hΩt hy)]
        simp only [PDE.matrixBilinearForm_apply, dotProduct, Matrix.mulVec, hreading hΘη hy,
          hreading hΦφ hy, haΩ _ _ y hy, SobolevH1.chartMatrix_apply, Matrix.smul_apply,
          smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = ∫ y, ∑ i, (∑ j, a i j y * fderiv ℝ φ y (EuclideanSpace.basisFun _ ℝ j)) *
          fderiv ℝ η y (EuclideanSpace.basisFun _ ℝ i) :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
          Finset.sum_eq_zero fun i _ ↦ by
            rw [← TestFunction.lineDerivOp_apply_eq_fderiv η, image_eq_zero_of_notMem_tsupport
              fun h ↦ hy (TestFunction.tsupport_subset _ h), mul_zero]
    _ = ∫ y, η y • TestFunction.divergenceForm (EuclideanSpace.basisFun _ ℝ) a 0 φ y := by
        rw [← TestFunction.integral_divergenceForm_zero_mul _ ha]
        simp only [smul_eq_mul, mul_comm]

end TauCeti.Manifold
