/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Density
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.Prod.Density
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.DualDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Gluing
import TauCeti.Geometry.Manifold.VectorBundle.Section.LineTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.Section.ParsevalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Localization
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Regularity

/-!
# Operators between vector bundles with a smooth Schwartz kernel

Let `V → M` and `W → N` be finite-rank smooth real vector bundles over boundaryless `σ`-compact
manifolds. A continuous linear map `A` from the tests of `W` to the tests of `V` has a Schwartz
kernel `K_A`, a distributional section of `V ⊠ Hom(W, |Λ|_N)` over `M × N`
(`ContinuousLinearMap.sectionSchwartzKernelDistribution`). This file shows that `K_A` is a smooth
section exactly when `A` is an integral operator with a smooth kernel
(`ContinuousLinearMap.exists_sectionSchwartzKernelDistribution_eq_ofSection_iff`): for a smooth
Riemannian metric on `N`, with volume `dV`,

`A s (x) = ∫ K(x, y) (s y) dV(y)`

for linear maps `K(x, y) : W y → V x` such that `(x, y) ↦ K(x, y) (s y)` is smooth for every smooth
section `s` of `W`. The fibres of `V` carry no norm, so the integral is read against the linear
functionals on `V x`. No support condition is put on `K`, and `M` needs no metric.

## The argument

The Riemannian density `ρ_N` of `N` has no zeros, so a vector of `V x ⊗ Hom(W y, |Λ|_y)` is the
same as a linear map `W y → V x`, with `v ⊗ ℓ` acting by `w ↦ (ℓ w / ρ_N) v`. Choose a Riemannian
metric on `M`, with density `ρ_M`, and fibre metrics on `V` and `W`. Every dual-density test of `V`
is `⟪a, ·⟫ ρ_M` for a test `a` of `V`. For a smooth section `k` of `V ⊠ Hom(W, |Λ|_N)`, the pairing
of the product `⟪a, ·⟫ ρ_M ⊗ s` with `k` is `⟪a x, k(x, y) (s y)⟫` times the Riemannian density of
the product metric, so Fubini's theorem
(`TauCeti.integralDensity_smul_riemannianDensitySection_prod`) gives

`⟨k, ⟪a, ·⟫ ρ_M ⊗ s⟩ = ∫ ∫ ⟪a x, k(x, y) (s y)⟫ dV(y) dV(x)`,

while `⟨K_A, ⟪a, ·⟫ ρ_M ⊗ s⟩ = ∫ ⟪a, A s⟫ dV`.

* If `K_A = k`, the two integrals agree for all `a`, and replacing `a` by `h a` for test functions
  `h` shows that `⟪a x, A s x⟫ = ∫ ⟪a x, k(x, y) (s y)⟫ dV(y)` for every `x`.
* Conversely, let `A` be the integral operator of `K`. Over a product of compact sets, finite
  Parseval frames `σᵢ` of `V` and `τⱼ` of `W` (`IsCompact.exists_sum_inner_smul_apply_eq`) give the
  smooth section `∑ ⟪σᵢ x, K(x, y) (τⱼ y)⟫ σᵢ ⊗ ⟪τⱼ, ·⟫ ρ_N`, which is `K` there, so `K_A` is
  smooth near every point. The local representatives glue
  (`TauCeti.BundleDistribution.exists_eq_ofSection_iff_forall_exists_notMem_dsupport_sub`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (operators with smooth kernels) and §6.3 (densities).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff CompactConvergenceCLM TensorProduct RealInnerProductSpace Topology
open scoped TauCeti

namespace TauCeti

open BundleTest BundleDistribution DensityBundle

-- A smooth Riemannian metric is continuous.
local instance instIsContinuousRiemannianBundleTangentSpaceSmoothKernel
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

section KernelMap

variable {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]

/-- Relative to a nonzero density `ν` at `y`, a vector `v ⊗ ℓ` of `V x ⊗ Hom(W y, |Λ|_y)` is the
linear map `W y → V x` sending `w` to `c • v` for the number `c` with `ℓ w = c • ν`. -/
private def kernelMap {p : M × N} {ν : DensityBundle J N p.2} (hν : ν ≠ 0) :
    KernelCoeff J V W p →ₗ[ℝ] W p.2 →ₗ[ℝ] V p.1 :=
  let B : (W p.2 →L[ℝ] DensityBundle J N p.2) →ₗ[ℝ] V p.1 →ₗ[ℝ] W p.2 →ₗ[ℝ] V p.1 :=
    LinearMap.smulRightₗ ∘ₗ
      LinearMap.compRight ℝ (VectorBundle.lineCoord (F := ℝ) (finrank_self ℝ) hν).toLinearMap ∘ₗ
        ContinuousLinearMap.coeLM ℝ
  TensorProduct.lift B.flip

private theorem kernelMap_tmul {p : M × N} {ν : DensityBundle J N p.2} (hν : ν ≠ 0) (v : V p.1)
    (ℓ : W p.2 →L[ℝ] DensityBundle J N p.2) (w : W p.2) :
    kernelMap hν (v ⊗ₜ[ℝ] ℓ : KernelCoeff J V W p) w =
      VectorBundle.lineCoord (F := ℝ) (finrank_self ℝ) hν (ℓ w) • v := by
  unfold kernelMap
  -- `simp` does not rewrite `lift.tmul` through the fibre `KernelCoeff J V W p`, so name the
  -- tensor factors explicitly, then evaluate each wrapper of `B.flip`.
  refine (LinearMap.congr_fun (TensorProduct.lift.tmul (R := ℝ) (M := V p.1)
    (N := W p.2 →L[ℝ] DensityBundle J N p.2) v ℓ) w).trans ?_
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.smulRightₗ_apply,
    LinearMap.compRight_apply, ContinuousLinearMap.coeLM_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv]

end KernelMap

section Riemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]

/-- The product of the dual-density test `⟪a, ·⟫ ρ_M` and the test `s`, applied to a vector `u` of
`V x ⊗ Hom(W y, |Λ|_y)`, is `⟪a x, u (s y)⟫` times the Riemannian density of the product, for the
linear map `u : W y → V x` relative to the Riemannian density of `N`. -/
private theorem dualDensityProd_dualDensityCLE_apply (g : ContMDiffRiemannianMetric I ∞ F V)
    (hg : ∀ x (v w : V x), g.inner x v w = ⟪v, w⟫) (a : BundleTest I F V) (s : BundleTest J G W)
    (p : M × N) (u : KernelCoeff J V W p) :
    (dualDensityCLE g riemannianDensitySection_ne_zero a).dualDensityProd s p u =
      ⟪a p.1, kernelMap (riemannianDensitySection_ne_zero (I := J) p.2) u (s p.2)⟫ •
        riemannianDensitySection (I.prod J) (M × N) p := by
  set hρ := riemannianDensitySection_ne_zero (I := J) p.2
  -- Both sides are linear in `u`, so it suffices to compare them on the products `v ⊗ ℓ`.
  suffices h : ((dualDensityCLE g riemannianDensitySection_ne_zero a).dualDensityProd s
      p).toLinearMap = (((innerₗ (V p.1) (a p.1)) ∘ₗ LinearMap.applyₗ (s p.2)) ∘ₗ
        kernelMap hρ).smulRight (riemannianDensitySection (I.prod J) (M × N) p) by
    simpa only [ContinuousLinearMap.coe_coe, LinearMap.smulRight_apply, LinearMap.comp_apply,
      LinearMap.applyₗ_apply_apply, innerₗ_apply_apply] using LinearMap.congr_fun h u
  refine ExternalTensor.linearMap_ext fun v ℓ ↦ ?_
  have h := VectorBundle.lineCoord_smul_self (F := ℝ) (finrank_self ℝ) hρ (ℓ (s p.2))
  rw [ContinuousLinearMap.coe_coe, dualDensityProd_apply_tmul, dualDensityCLE_apply_apply, hg]
  simp only [LinearMap.smulRight_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
    kernelMap_tmul, innerₗ_apply_apply, inner_smul_right, riemannianDensitySection_prod]
  rw [externalTensorEquiv_tmul, smul_prod]
  conv_lhs => rw [← h]
  rw [prod_smul, smul_smul, mul_comm]

/-- For a smooth section `k` of `V ⊠ Hom(W, |Λ|_N)`, read as a family of linear maps
`W y → V x` relative to the Riemannian density of `N`, the pairing `⟪a x, k(x, y) (s y)⟫` with
tests `a` and `s` is smooth on `M × N`. -/
private theorem contMDiff_inner_kernelMap (g : ContMDiffRiemannianMetric I ∞ F V)
    (hg : ∀ x (v w : V x), g.inner x v w = ⟪v, w⟫) (a : BundleTest I F V) (s : BundleTest J G W)
    (k : Cₛ^∞⟮I.prod J; ProjectiveTensor ℝ F (G →L[ℝ] ℝ), KernelCoeff J V W⟯) :
    ContMDiff (I.prod J) 𝓘(ℝ) ∞ fun p : M × N ↦
      ⟪a p.1, kernelMap (riemannianDensitySection_ne_zero (I := J) p.2) (k p) (s p.2)⟫ := by
  have h := ContMDiff.clm_bundle_apply (((ofCompactlySupported _ _ _).symm
    ((dualDensityCLE g riemannianDensitySection_ne_zero a).dualDensityProd s)).val.contMDiff)
    k.contMDiff
  refine (TauCeti.VectorBundle.contMDiff_lineCoord_apply (finrank_self ℝ)
    (riemannianDensitySection (I.prod J) (M × N)).contMDiff
    riemannianDensitySection_ne_zero h).congr fun p ↦ ?_
  rw [eq_comm, VectorBundle.lineCoord_eq_iff, ← dualDensityProd_dualDensityCLE_apply g hg]

/-- A smooth section `k` of `V ⊠ Hom(W, |Λ|_N)`, read as a family of linear maps `W y → V x`
relative to the Riemannian density of `N`, sends smooth sections of `W` to smooth families. -/
private theorem contMDiff_kernelMap_apply [T2Space M] [T2Space N]
    [IsContMDiffRiemannianBundle I ∞ F V]
    (g : ContMDiffRiemannianMetric I ∞ F V) (hg : ∀ x (v w : V x), g.inner x v w = ⟪v, w⟫)
    (k : Cₛ^∞⟮I.prod J; ProjectiveTensor ℝ F (G →L[ℝ] ℝ), KernelCoeff J V W⟯)
    (s : Cₛ^∞⟮J; G, W⟯) :
    ContMDiff (I.prod J) (I.prod 𝓘(ℝ, F)) ∞ fun p : M × N ↦ TotalSpace.mk' F p.1
      (kernelMap (riemannianDensitySection_ne_zero (I := J) p.2) (k p) (s p.2)) := by
  intro p₀
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  -- Near `p₀`, expand in a finite Parseval frame of `V`, and cut `s` off to a test.
  obtain ⟨K₁, hK₁, hK₁p⟩ := exists_compact_mem_nhds p₀.1
  obtain ⟨n, σ, hσc, hσ⟩ := hK₁.exists_sum_inner_smul_apply_eq (I := I) (n := ∞) (F := F) (V := V)
  obtain ⟨χ, hχc, hχ1⟩ := (isCompact_singleton
    (x := p₀.2)).exists_contMDiffMap_one_nhds_hasCompactSupport J
  rw [nhdsSet_singleton] at hχ1
  let s' : BundleTest J G W := ofCompactlySupported J G W ⟨χ • s,
    ContMDiffSection.smul_function_mem_compactlySupported_of_hasCompactSupport χ hχc s⟩
  let σ' (i : Fin n) : BundleTest I F V := ofCompactlySupported I F V
    ⟨σ i, ContMDiffSection.mem_compactlySupported.2 (hσc i)⟩
  have hsum : ContMDiffAt (I.prod J) (I.prod 𝓘(ℝ, F)) ∞ (fun p : M × N ↦ TotalSpace.mk' F p.1
      (∑ i, ⟪σ' i p.1, kernelMap (riemannianDensitySection_ne_zero (I := J) p.2) (k p) (s' p.2)⟫ •
        σ i p.1)) p₀ :=
    ContMDiffAt.sum_sectionAlong Finset.univ _ contMDiffAt_fst fun i _ ↦
      (contMDiff_inner_kernelMap g hg (σ' i) s' k p₀).smul_totalSpace
        ((σ i).contMDiff.contMDiffAt.comp p₀ contMDiffAt_fst)
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [prod_mem_nhds hK₁p hχ1] with p hp
  have hs : s' p.2 = s p.2 := by simp [s', show χ p.2 = 1 from hp.2]
  rw [hs]
  exact congrArg (TotalSpace.mk' F p.1) (hσ p.1 hp.1 _).symm

omit [RiemannianBundle fun x : M ↦ TangentSpace I x]
  [IsContMDiffRiemannianBundle I ∞ E fun x : M ↦ TangentSpace I x] in
/-- A family of linear maps `K x y : W y → V x` that sends smooth sections of `W` to smooth
families is given, over a product of compact sets, by a smooth section of `V ⊠ Hom(W, |Λ|_N)`. -/
private theorem exists_kernelMap_eq
    {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
    [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W J] [T2Space M] [T2Space N]
    [IsContMDiffRiemannianBundle I ∞ F V] [IsContMDiffRiemannianBundle J ∞ G W]
    (g' : ContMDiffRiemannianMetric J ∞ G W) (hg' : ∀ y (v w : W y), g'.inner y v w = ⟪v, w⟫)
    {K : ∀ x y, W y →ₗ[ℝ] V x}
    (hK : ∀ s : Cₛ^∞⟮J; G, W⟯, ContMDiff (I.prod J) (I.prod 𝓘(ℝ, F)) ∞
      fun p : M × N ↦ TotalSpace.mk' F p.1 (K p.1 p.2 (s p.2)))
    {K₁ : Set M} (hK₁ : IsCompact K₁) {K₂ : Set N} (hK₂ : IsCompact K₂) :
    ∃ k : Cₛ^∞⟮I.prod J; ProjectiveTensor ℝ F (G →L[ℝ] ℝ), KernelCoeff J V W⟯,
      ∀ p : M × N, p.1 ∈ K₁ → p.2 ∈ K₂ → ∀ w : W p.2,
        kernelMap (riemannianDensitySection_ne_zero (I := J) p.2) (k p) w = K p.1 p.2 w := by
  obtain ⟨n, σ, -, hσ⟩ := hK₁.exists_sum_inner_smul_apply_eq (I := I) (n := ∞) (F := F) (V := V)
  obtain ⟨m, τ, -, hτ⟩ := hK₂.exists_sum_inner_smul_apply_eq (I := J) (n := ∞) (F := G) (V := W)
  let c (i : Fin n) (l : Fin m) : C^∞⟮I.prod J, M × N; ℝ⟯ :=
    ⟨fun p ↦ ⟪σ i p.1, K p.1 p.2 (τ l p.2)⟫,
      ((σ i).contMDiff.comp contMDiff_fst).inner_bundle (hK (τ l))⟩
  let e (i : Fin n) (l : Fin m) :
      Cₛ^∞⟮I.prod J; ProjectiveTensor ℝ F (G →L[ℝ] ℝ), KernelCoeff J V W⟯ :=
    (σ i).externalTensor (dualDensitySectionEquiv g' riemannianDensitySection_ne_zero (τ l))
  refine ⟨∑ i, ∑ l, c i l • e i l, fun p h₁ h₂ w ↦ ?_⟩
  have he (i : Fin n) (l : Fin m) :
      kernelMap (riemannianDensitySection_ne_zero (I := J) p.2) (e i l p) w =
        ⟪τ l p.2, w⟫ • σ i p.1 := by
    refine (congr(kernelMap (riemannianDensitySection_ne_zero (I := J) p.2)
      $(ContMDiffSection.externalTensor_apply _ _ p) w)).trans ((kernelMap_tmul _ _ _ _).trans ?_)
    rw [dualDensitySectionEquiv_apply_apply, hg', VectorBundle.lineCoord_apply_smul]
  have hw : K p.1 p.2 w = ∑ l, ⟪τ l p.2, w⟫ • K p.1 p.2 (τ l p.2) := by
    conv_lhs => rw [← hτ p.2 h₂ w]
    simp only [map_sum, map_smul]
  simp only [ContMDiffSection.coe_sum, Finset.sum_apply, ContMDiffSection.smul_apply, map_sum,
    LinearMap.sum_apply, map_smul, LinearMap.smul_apply, he]
  conv_rhs => rw [← hσ p.1 h₁ (K p.1 p.2 w), hw]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [c, ContMDiffMap.coeFn_mk, real_inner_smul_right, smul_smul, mul_comm]

variable [I.Boundaryless] [J.Boundaryless] [T2Space M] [T2Space N]
  [SecondCountableTopology M] [SecondCountableTopology N] [SigmaCompactSpace M]
  [SigmaCompactSpace N]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]

/-- The distributional section of a smooth section `k` of `V ⊠ Hom(W, |Λ|_N)`, evaluated on the
product of the dual-density test `⟪a, ·⟫ ρ_M` and the test `s`, is the iterated integral of
`⟪a x, k(x, y) (s y)⟫`. -/
private theorem ofSection_dualDensityProd_dualDensityCLE
    (g : ContMDiffRiemannianMetric I ∞ F V) (hg : ∀ x (v w : V x), g.inner x v w = ⟪v, w⟫)
    (k : Cₛ^∞⟮I.prod J; ProjectiveTensor ℝ F (G →L[ℝ] ℝ), KernelCoeff J V W⟯)
    (a : BundleTest I F V) (s : BundleTest J G W) :
    ofSection (I.prod J) (ProjectiveTensor ℝ F (G →L[ℝ] ℝ)) k
        ((dualDensityCLE g riemannianDensitySection_ne_zero a).dualDensityProd s) =
      ∫ x, ∫ y, ⟪a x, kernelMap (p := (x, y)) (riemannianDensitySection_ne_zero (I := J) y)
        (k (x, y)) (s y)⟫ ∂riemannianVolume J N ∂riemannianVolume I M := by
  rw [ofSection_apply (k.contMDiff.continuous.locallyIntegrableSection (I.prod J)),
    ← integralDensity_smul_riemannianDensitySection_prod
      (contMDiff_inner_kernelMap g hg a s k).continuous
      (HasCompactSupport.intro (a.isCompact_tsupport.prod s.isCompact_tsupport) fun p hp ↦ ?_)]
  · exact congrArg _ (funext fun p ↦ dualDensityProd_dualDensityCLE_apply g hg a s p (k p))
  · by_cases ha : a p.1 = 0
    · simp [ha]
    · by_cases hs : s p.2 = 0
      · simp [hs]
      · exact (hp ⟨subset_closure ha, subset_closure hs⟩).elim

variable {A : BundleTest J G W →L[ℝ] BundleTest I F V}

omit [RiemannianBundle fun y : N ↦ TangentSpace J y]
  [IsContMDiffRiemannianBundle J ∞ E' fun y : N ↦ TangentSpace J y] [SecondCountableTopology N]
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] in
/-- The kernel of `A`, evaluated on the product of the dual-density test `⟪a, ·⟫ ρ_M` and the test
`s`, is `∫ ⟪a, A s⟫`. -/
private theorem sectionSchwartzKernelDistribution_dualDensityProd_dualDensityCLE
    [IsContMDiffRiemannianBundle I ∞ F V]
    (g : ContMDiffRiemannianMetric I ∞ F V) (hg : ∀ x (v w : V x), g.inner x v w = ⟪v, w⟫)
    (a : BundleTest I F V) (s : BundleTest J G W) :
    A.sectionSchwartzKernelDistribution
        ((dualDensityCLE g riemannianDensitySection_ne_zero a).dualDensityProd s) =
      ∫ x, ⟪a x, A s x⟫ ∂riemannianVolume I M := by
  have : IsContinuousRiemannianBundle F V :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  rw [ContinuousLinearMap.sectionSchwartzKernelDistribution_dualDensityProd,
    ofSection_apply ((A s).contMDiff.continuous.locallyIntegrableSection I)]
  exact integralDensity_dualDensityCLE_riemannianDensitySection g hg a
    ((ofCompactlySupported I F V).symm (A s)).val

/-- **From a smooth Schwartz kernel to an integral operator.** If the Schwartz kernel of `A` is
the smooth section `k`, then `A` is the integral operator of the maps `W y → V x` read off from
`k`. -/
private theorem inner_apply_eq_integral_kernelMap [IsContMDiffRiemannianBundle I ∞ F V]
    (g : ContMDiffRiemannianMetric I ∞ F V) (hg : ∀ x (v w : V x), g.inner x v w = ⟪v, w⟫)
    (k : Cₛ^∞⟮I.prod J; ProjectiveTensor ℝ F (G →L[ℝ] ℝ), KernelCoeff J V W⟯)
    (hk : A.sectionSchwartzKernelDistribution = ofSection (I.prod J) _ k)
    (a : BundleTest I F V) (s : BundleTest J G W) (x : M) :
    ⟪a x, A s x⟫ = ∫ y, ⟪a x, kernelMap (p := (x, y))
      (riemannianDensitySection_ne_zero (I := J) y) (k (x, y)) (s y)⟫ ∂riemannianVolume J N := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  have hl : Continuous fun x ↦ ⟪a x, A s x⟫ :=
    (a.contMDiff.inner_bundle (A s).contMDiff).continuous
  have hr : Continuous fun x ↦ ∫ y, ⟪a x, kernelMap (p := (x, y))
      (riemannianDensitySection_ne_zero (I := J) y) (k (x, y)) (s y)⟫ ∂riemannianVolume J N := by
    refine (continuous_parametric_integral_of_continuous (μ := riemannianVolume J N)
      (f := fun x y ↦ ⟪a x, kernelMap (p := (x, y))
        (riemannianDensitySection_ne_zero (I := J) y) (k (x, y)) (s y)⟫)
      (contMDiff_inner_kernelMap g hg a s k).continuous s.isCompact_tsupport).congr fun x ↦ ?_
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    have : s y = 0 := by_contra fun h ↦ hy (subset_closure h)
    simp [this]
  -- Both sides are continuous in `x` and have the same integrals against test functions.
  refine congrFun ((hl.ae_eq_iff_eq (riemannianVolume I M) hr).1
    (ae_eq_of_integral_contMDiff_smul_eq I hl.locallyIntegrable hr.locallyIntegrable
      fun h hh _ ↦ ?_)) x
  have h1 := sectionSchwartzKernelDistribution_dualDensityProd_dualDensityCLE (A := A) g hg
    (smulLeftCLM ⟨h, hh⟩ a) s
  rw [hk, ofSection_dualDensityProd_dualDensityCLE g hg] at h1
  have ha (x : M) : smulLeftCLM ⟨h, hh⟩ a x = h x • a x := smulLeftCLM_apply _ _ x
  simp only [ha, real_inner_smul_left, integral_const_mul] at h1
  simpa only [smul_eq_mul] using h1.symm

/-- **From an integral operator with a smooth kernel to a smooth Schwartz kernel.** -/
private theorem exists_eq_ofSection_of_forall_apply_eq_integral
    {W : N → Type*} [∀ y, NormedAddCommGroup (W y)] [∀ y, InnerProductSpace ℝ (W y)]
    [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
    [ContMDiffVectorBundle ∞ G W J]
    [IsContMDiffRiemannianBundle I ∞ F V] [IsContMDiffRiemannianBundle J ∞ G W]
    (g : ContMDiffRiemannianMetric I ∞ F V) (hg : ∀ x (v w : V x), g.inner x v w = ⟪v, w⟫)
    (g' : ContMDiffRiemannianMetric J ∞ G W) (hg' : ∀ y (v w : W y), g'.inner y v w = ⟪v, w⟫)
    {A : BundleTest J G W →L[ℝ] BundleTest I F V} {K : ∀ x y, W y →ₗ[ℝ] V x}
    (hK : ∀ s : Cₛ^∞⟮J; G, W⟯, ContMDiff (I.prod J) (I.prod 𝓘(ℝ, F)) ∞
      fun p : M × N ↦ TotalSpace.mk' F p.1 (K p.1 p.2 (s p.2)))
    (hA : ∀ (s : BundleTest J G W) (x : M) (φ : V x →L[ℝ] ℝ),
      φ (A s x) = ∫ y, φ (K x y (s y)) ∂riemannianVolume J N) :
    ∃ k : Cₛ^∞⟮I.prod J; ProjectiveTensor ℝ F (G →L[ℝ] ℝ), KernelCoeff J V W⟯,
      A.sectionSchwartzKernelDistribution = ofSection (I.prod J) _ k := by
  have := I.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H M
  have := J.locallyCompactSpace
  have := ChartedSpace.locallyCompactSpace H' N
  refine exists_eq_ofSection_iff_forall_exists_notMem_dsupport_sub.2 fun p₀ ↦ ?_
  obtain ⟨K₁, hK₁, hK₁p⟩ := exists_compact_mem_nhds p₀.1
  obtain ⟨K₂, hK₂, hK₂p⟩ := exists_compact_mem_nhds p₀.2
  obtain ⟨k, hk⟩ := exists_kernelMap_eq g' hg' hK hK₁ hK₂
  refine ⟨k, notMem_dsupport_iff.2 ⟨interior K₁ ×ˢ interior K₂,
    isOpen_interior.prod isOpen_interior,
    ⟨mem_interior_iff_mem_nhds.2 hK₁p, mem_interior_iff_mem_nhds.2 hK₂p⟩,
    isVanishingOn_iff.2 fun Φ hΦ ↦ sub_eq_zero.2 ?_⟩⟩
  refine (forall_eq_iff_forall_sectionKernelOperator_apply_eq isOpen_interior isOpen_interior).2
    (fun s hs φ hφ ↦ ?_) Φ hΦ
  obtain ⟨a, rfl⟩ := (dualDensityCLE g riemannianDensitySection_ne_zero).surjective φ
  rw [sectionKernelOperator_apply, sectionKernelOperator_apply,
    sectionSchwartzKernelDistribution_dualDensityProd_dualDensityCLE g hg,
    ofSection_dualDensityProd_dualDensityCLE g hg]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  by_cases hx : a x = 0
  · simp [hx]
  have hx₁ : x ∈ K₁ := interior_subset (hφ (subset_closure fun h ↦ hx <| by
    simpa [riemannianDensitySection_ne_zero] using
      (dualDensityCLE_apply g riemannianDensitySection_ne_zero a x).symm.trans h))
  have h := hA s x (innerSL ℝ (a x))
  simp only [innerSL_apply_apply] at h
  refine h.trans (integral_congr_ae (.of_forall fun y ↦ ?_))
  by_cases hy : s y = 0
  · simp [hy]
  · exact congrArg (⟪a x, ·⟫) (hk (x, y) hx₁ (interior_subset (hs (subset_closure hy))) _).symm

end Riemannian

section Main

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E'] [BorelSpace E']
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [J.Boundaryless] [T2Space N]
  [SigmaCompactSpace N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ E' (fun y : N ↦ TangentSpace J y)]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]

/-- **Smooth Schwartz kernels are the kernels of integral operators.** The Schwartz kernel of a
continuous linear map `A` from the tests of `W` to the tests of `V` is the distributional section
of a smooth section of `V ⊠ Hom(W, |Λ|_N)` exactly when `A` is the integral operator
`A s (x) = ∫ K(x, y) (s y) dV(y)`, for the Riemannian volume `dV` of `N`, of a family of linear maps
`K(x, y) : W y → V x` which is smooth: `(x, y) ↦ K(x, y) (s y)` is smooth for every smooth section
`s` of `W`. The fibres of `V` carry no norm, so the integral is read against the continuous linear
functionals `φ` on `V x`. -/
theorem _root_.ContinuousLinearMap.exists_sectionSchwartzKernelDistribution_eq_ofSection_iff
    {A : BundleTest J G W →L[ℝ] BundleTest I F V} :
    (∃ k : Cₛ^∞⟮I.prod J; ProjectiveTensor ℝ F (G →L[ℝ] ℝ), KernelCoeff J V W⟯,
      A.sectionSchwartzKernelDistribution = ofSection (I.prod J) _ k) ↔
    ∃ K : ∀ x y, W y →ₗ[ℝ] V x,
      (∀ s : Cₛ^∞⟮J; G, W⟯, ContMDiff (I.prod J) (I.prod 𝓘(ℝ, F)) ∞
        fun p : M × N ↦ TotalSpace.mk' F p.1 (K p.1 p.2 (s p.2))) ∧
      ∀ (s : BundleTest J G W) (x : M) (φ : V x →L[ℝ] ℝ),
        φ (A s x) = ∫ y, φ (K x y (s y)) ∂riemannianVolume J N := by
  have := I.secondCountableTopology
  have := J.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := ChartedSpace.secondCountable_of_sigmaCompact H' N
  borelize M
  have (x : M) : ContinuousSMul ℝ (V x) := VectorBundle.continuousSMul ℝ F V x
  have (x : M) : IsTopologicalAddGroup (V x) := VectorBundle.isTopologicalAddGroup ℝ F V x
  -- Choose a Riemannian metric on `M` and fibre metrics on `V` and `W`. The inner products of the
  -- fibres are defined by `g` and `g'`, so they agree with `g.inner` and `g'.inner` by definition.
  obtain ⟨gM⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace I x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨gM.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x) :=
    Bundle.instIsContMDiffRiemannianBundle gM
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I) (n := ⊤) (F := F) (E := V)
  obtain ⟨g'⟩ := nonempty_contMDiffRiemannianMetric (IB := J) (n := ⊤) (F := G) (E := W)
  let : RiemannianBundle V := ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle W := ⟨g'.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I ∞ F V := Bundle.instIsContMDiffRiemannianBundle g
  have : IsContMDiffRiemannianBundle J ∞ G W := Bundle.instIsContMDiffRiemannianBundle g'
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨fun x y ↦ kernelMap (p := (x, y)) (riemannianDensitySection_ne_zero (I := J) y)
      (k (x, y)), contMDiff_kernelMap_apply g (fun _ _ _ ↦ rfl) k, fun s x φ ↦ ?_⟩
    -- The functional `φ` is the inner product with the value at `x` of a test `a`.
    have := VectorBundle.finiteDimensional ℝ F V x
    obtain ⟨a, ha⟩ := exists_apply_eq (I := I) (F := F) x
      ((InnerProductSpace.toDual ℝ (V x)).symm φ)
    have h := inner_apply_eq_integral_kernelMap g (fun _ _ _ ↦ rfl) k hk a s x
    simpa only [ha, InnerProductSpace.toDual_symm_apply] using h
  · rintro ⟨K, hK, hA⟩
    exact exists_eq_ofSection_of_forall_apply_eq_integral g (fun _ _ _ ↦ rfl) g'
      (fun _ _ _ ↦ rfl) hK hA

end Main

end TauCeti
