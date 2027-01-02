/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution.Complex.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Localization
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.ProperSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Restriction

/-!
# Restriction and proper support of Schwartz kernels of complex bundles

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional real
models and `V → M`, `W → N` finite-rank smooth complex vector bundles. A distributional section `K`
of the complex bundle `V ⊠ Hom_ℂ(W, ℂ ⊗ |Λ|_N)` over `M × N` is the Schwartz kernel of a
complex-linear operator `A_K` from the tests of `W` to the distributional sections of `V`
(`TauCeti.BundleDistribution.sectionKernelOperatorComplex`). This file reads off from `A_K` the
support of `K`, its restrictions to open products and the two halves of proper support.

As a real-linear operator between the underlying real bundles, `A_K` also has a Schwartz kernel in
the larger real bundle `V ⊠ Hom_ℝ(W, |Λ|_N)`, the **real kernel** of `K`
(`TauCeti.BundleDistribution.realKernelCLM`). The two kernels determine each other through fibrewise
comparison maps of tests, so they have the same support
(`TauCeti.BundleDistribution.dsupport_realKernelCLM`), and the statements for complex bundles follow
from those for real bundles.

## Main declarations

* `TauCeti.BundleDistribution.sectionKernelOperator_realKernelCLM`,
  `TauCeti.BundleDistribution.dsupport_realKernelCLM`: a complex kernel and its real kernel have the
  same operator and the same support.
* `TauCeti.BundleDistribution.sectionKernelOperatorComplex_smulLeftDualCLM_mulProd_apply`: cut-offs
  of a kernel in the two variables cut off its operator.
* `TauCeti.BundleDistribution.isVanishingOn_prod_iff_isVanishingOn_sectionKernelOperatorComplex`,
  `TauCeti.BundleDistribution.forall_eq_iff_forall_sectionKernelOperatorComplex_apply_eq`:
  restriction to open products.
* `TauCeti.BundleDistribution.notMem_dsupport_iff_isVanishingOn_sectionKernelOperatorComplex`: the
  support of a kernel in terms of its operator.
* Proper support, in `TauCeti.BundleDistribution`: over `N`,
  `forall_isCompact_dsupport_inter_univ_prod_iff_dsupport_sectionKernelOperatorComplex_subset`, and
  over `M`,
  `forall_isCompact_dsupport_inter_prod_univ_iff_disjoint_dsupport_sectionKernelOperatorComplex`.
* `ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_eq_smulLeftDualCLM_mulProd`: the
  complex kernel of a cut-off operator between bundle tests.
* `ContinuousLinearMap.dsupport_sectionSchwartzKernelDistributionComplex`: the complex kernel of a
  complex-linear operator between bundle tests has the support of its real kernel, with the same
  consequences for restriction and proper support.
* `ContinuousLinearMap.sectionSchwartzKernelDistributionComplex_injective`: the complex kernel of a
  complex-linear operator between bundle tests determines the operator.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the restriction of a kernel to an open set, the support of `K u` and
  properly supported kernels).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985,
  Definition 18.1.21 (properly supported operators).
-/

public section

noncomputable section

open Bundle Set Filter Topology
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM

open TauCeti TauCeti.DensityBundle TauCeti.BundleTest

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)]
  [∀ y, IsScalarTower ℝ ℂ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] [∀ y, ContinuousSMul ℂ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W] [VectorBundle ℂ G W]
  [ContMDiffVectorBundle ∞ G W J]

local notation "KerC" => KernelCoeffComplex J V W
local notation "PKC" => ProjectiveTensor ℂ F (ComplexDualModel G)

namespace TauCeti.BundleDistribution

/-! ### The real kernel of a complex kernel -/

/-- **A complex kernel and its real kernel have the same operator.** -/
theorem sectionKernelOperator_realKernelCLM [T2Space N] [LindelofSpace N]
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    sectionKernelOperator (realKernelCLM I J F V G W K) =
      (sectionKernelOperatorComplex I J F V G W K).toLinearMap :=
  sectionKernelOperator_eq_iff.2 fun φ t ↦ by
    rw [realKernelCLM_dualDensityProd, ContinuousLinearMap.coe_coe,
      sectionKernelOperatorComplex_apply]

omit [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- **A complex kernel and its real kernel have the same support.** -/
@[simp]
theorem dsupport_realKernelCLM (K : BundleDistribution (I.prod J) (M × N) PKC KerC) :
    dsupport (realKernelCLM I J F V G W K) = dsupport K := by
  -- The comparison maps between the tests of the two coefficient bundles are actions of bundle
  -- maps, whose transposes do not enlarge supports.
  refine Subset.antisymm ?_ ?_
  · rw [realKernelCLM_eq_smul_precompCompactConvergenceCLM, FunLike.coe_smul,
      toKernelCoeffComplexCLM_eq_precompCLM, precompCLM_eq_mapCLM]
    exact (dsupport_smul_subset _ _).trans
      (dsupport_precompCompactConvergenceCLM_mapCLM_subset _ _ K)
  · conv_lhs => rw [eq_smul_precompCompactConvergenceCLM_realKernelCLM K, FunLike.coe_smul,
      ofKernelCoeffComplexCLM_eq_precompCLM, precompCLM_eq_mapCLM]
    exact (dsupport_smul_subset _ _).trans
      (dsupport_precompCompactConvergenceCLM_mapCLM_subset _ _ _)

/-! ### Cut-offs -/

/-- **The kernel of a cut-off operator.** Multiplying the complex Schwartz kernel `K` by
`(x, y) ↦ f x * g y` cuts off the operator with kernel `K` to `t ↦ f · A_K (g t)`. -/
theorem sectionKernelOperatorComplex_smulLeftDualCLM_mulProd_apply [T2Space N] [LindelofSpace N]
    (K : BundleDistribution (I.prod J) (M × N) PKC KerC) (f : C^∞⟮I, M; ℝ⟯)
    (g : C^∞⟮J, N; ℝ⟯) (t : BundleTest J G W) :
    sectionKernelOperatorComplex I J F V G W (smulLeftDualCLM (f.mulProd g) K) t =
      smulLeftDualCLM f (sectionKernelOperatorComplex I J F V G W K (smulLeftCLM g t)) := by
  ext φ
  rw [sectionKernelOperatorComplex_apply, smulLeftDualCLM_apply, smulLeftDualCLM_apply,
    sectionKernelOperatorComplex_apply, smulLeftCLM_mulProd_dualDensityProdComplex]

/-! ### Restriction to open products -/

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]
  [SigmaCompactSpace N] [T2Space N]

/-- **The support of a complex Schwartz kernel on an open product.** For open sets `O₁ ⊆ M` and
`O₂ ⊆ N`, the support of the kernel `K` misses `O₁ × O₂` exactly when the operator with kernel `K`
sends every test supported in `O₂` to a distributional section vanishing on `O₁`. -/
theorem disjoint_prod_dsupport_iff_isVanishingOn_sectionKernelOperatorComplex
    {K : BundleDistribution (I.prod J) (M × N) PKC KerC} {O₁ : Set M} {O₂ : Set N}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) :
    Disjoint (O₁ ×ˢ O₂) (dsupport K) ↔ ∀ t : BundleTest J G W, closure {y | t y ≠ 0} ⊆ O₂ →
      IsVanishingOn (sectionKernelOperatorComplex I J F V G W K t) O₁ := by
  rw [← dsupport_realKernelCLM,
    disjoint_prod_dsupport_iff_isVanishingOn_sectionKernelOperator hO₁ hO₂,
    sectionKernelOperator_realKernelCLM]
  simp only [ContinuousLinearMap.coe_coe]

/-- **Restriction of a complex Schwartz kernel to an open product.** For open sets `O₁ ⊆ M` and
`O₂ ⊆ N`, the kernel `K` vanishes on `O₁ × O₂` exactly when the operator with kernel `K` sends every
test supported in `O₂` to a distributional section vanishing on `O₁`. -/
theorem isVanishingOn_prod_iff_isVanishingOn_sectionKernelOperatorComplex
    {K : BundleDistribution (I.prod J) (M × N) PKC KerC} {O₁ : Set M} {O₂ : Set N}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) :
    IsVanishingOn K (O₁ ×ˢ O₂) ↔ ∀ t : BundleTest J G W, closure {y | t y ≠ 0} ⊆ O₂ →
      IsVanishingOn (sectionKernelOperatorComplex I J F V G W K t) O₁ :=
  (isVanishingOn_iff_disjoint_dsupport K (hO₁.prod hO₂)).trans
    (disjoint_prod_dsupport_iff_isVanishingOn_sectionKernelOperatorComplex hO₁ hO₂)

/-- **The support of a complex Schwartz kernel.** A pair `(x, y)` lies outside the support of the
kernel `K` exactly when there are neighbourhoods `O₁` of `x` and `O₂` of `y` such that the operator
with kernel `K` sends every test supported in `O₂` to a distributional section vanishing on
`O₁`. -/
theorem notMem_dsupport_iff_isVanishingOn_sectionKernelOperatorComplex
    {K : BundleDistribution (I.prod J) (M × N) PKC KerC} {x : M} {y : N} :
    (x, y) ∉ dsupport K ↔ ∃ O₁ ∈ 𝓝 x, ∃ O₂ ∈ 𝓝 y, ∀ t : BundleTest J G W,
      closure {y | t y ≠ 0} ⊆ O₂ →
        IsVanishingOn (sectionKernelOperatorComplex I J F V G W K t) O₁ := by
  rw [← dsupport_realKernelCLM, notMem_dsupport_iff_isVanishingOn_sectionKernelOperator,
    sectionKernelOperator_realKernelCLM]
  simp only [ContinuousLinearMap.coe_coe]

/-- A pair `(x, y)` lies outside the support of the complex Schwartz kernel `K` exactly when `K`
vanishes on the products `φ ⊗ t` of the dual-density tests `φ` supported near `x` and the tests `t`
supported near `y`. -/
theorem notMem_dsupport_iff_forall_dualDensityProdComplex
    {K : BundleDistribution (I.prod J) (M × N) PKC KerC} {x : M} {y : N} :
    (x, y) ∉ dsupport K ↔ ∃ O₁ ∈ 𝓝 x, ∃ O₂ ∈ 𝓝 y, ∀ (φ : DualDensityTest I M F V)
      (t : BundleTest J G W), closure {x | φ x ≠ 0} ⊆ O₁ → closure {y | t y ≠ 0} ⊆ O₂ →
        K (φ.dualDensityProdComplex t) = 0 := by
  simp only [notMem_dsupport_iff_isVanishingOn_sectionKernelOperatorComplex, isVanishingOn_iff,
    sectionKernelOperatorComplex_apply]
  exact ⟨fun ⟨O₁, h₁, O₂, h₂, h⟩ ↦ ⟨O₁, h₁, O₂, h₂, fun φ t hφ ht ↦ h t ht φ hφ⟩,
    fun ⟨O₁, h₁, O₂, h₂, h⟩ ↦ ⟨O₁, h₁, O₂, h₂, fun t ht φ hφ ↦ h φ t hφ ht⟩⟩

/-- **The restriction of a complex Schwartz kernel to an open product is determined by the
restriction of its operator, and conversely.** For open sets `O₁ ⊆ M` and `O₂ ⊆ N`, the kernels `K`
and `K'` agree on the tests supported in `O₁ × O₂` exactly when `⟨A_K t, φ⟩ = ⟨A_K' t, φ⟩` for all
tests `t` supported in `O₂` and dual-density tests `φ` supported in `O₁`. -/
theorem forall_eq_iff_forall_sectionKernelOperatorComplex_apply_eq
    {K K' : BundleDistribution (I.prod J) (M × N) PKC KerC} {O₁ : Set M} {O₂ : Set N}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) :
    (∀ Φ : DualDensityTest (I.prod J) (M × N) PKC KerC,
        closure {p | Φ p ≠ 0} ⊆ O₁ ×ˢ O₂ → K Φ = K' Φ) ↔
      ∀ t : BundleTest J G W, closure {y | t y ≠ 0} ⊆ O₂ →
        ∀ φ : DualDensityTest I M F V, closure {x | φ x ≠ 0} ⊆ O₁ →
          sectionKernelOperatorComplex I J F V G W K t φ =
            sectionKernelOperatorComplex I J F V G W K' t φ := by
  have h := isVanishingOn_prod_iff_isVanishingOn_sectionKernelOperatorComplex (K := K - K') hO₁ hO₂
  simpa only [isVanishingOn_iff, map_sub, _root_.sub_apply, sub_eq_zero] using h

/-! ### Proper support -/

/-- **Proper support over `N`.** The support of the complex Schwartz kernel `K` meets every `M × L`,
for `L ⊆ N` compact, in a compact set exactly when for every compact `L ⊆ N` there is a compact
`L' ⊆ M` containing the supports of the images under the operator with kernel `K` of all tests
supported in `L`. -/
theorem forall_isCompact_dsupport_inter_univ_prod_iff_dsupport_sectionKernelOperatorComplex_subset
    {K : BundleDistribution (I.prod J) (M × N) PKC KerC} :
    (∀ L : Set N, IsCompact L → IsCompact (dsupport K ∩ univ ×ˢ L)) ↔
      ∀ L : Set N, IsCompact L → ∃ L' : Set M, IsCompact L' ∧ ∀ t : BundleTest J G W,
        closure {y | t y ≠ 0} ⊆ L →
          dsupport (sectionKernelOperatorComplex I J F V G W K t) ⊆ L' := by
  rw [← dsupport_realKernelCLM,
    forall_isCompact_dsupport_inter_univ_prod_iff_dsupport_sectionKernelOperator_subset,
    sectionKernelOperator_realKernelCLM]
  simp only [ContinuousLinearMap.coe_coe]

/-- **Proper support over `M`.** The support of the complex Schwartz kernel `K` meets every
`K₀ × N`, for `K₀ ⊆ M` compact, in a compact set exactly when for every compact `K₀ ⊆ M` there is a
compact `K' ⊆ N` such that the operator with kernel `K` sends every test vanishing near `K'` to a
distributional section whose support misses `K₀`. -/
theorem
    forall_isCompact_dsupport_inter_prod_univ_iff_disjoint_dsupport_sectionKernelOperatorComplex
    {K : BundleDistribution (I.prod J) (M × N) PKC KerC} :
    (∀ K₀ : Set M, IsCompact K₀ → IsCompact (dsupport K ∩ K₀ ×ˢ univ)) ↔
      ∀ K₀ : Set M, IsCompact K₀ → ∃ K' : Set N, IsCompact K' ∧ ∀ t : BundleTest J G W,
        (∀ᶠ y in 𝓝ˢ K', t y = 0) →
          Disjoint K₀ (dsupport (sectionKernelOperatorComplex I J F V G W K t)) := by
  rw [← dsupport_realKernelCLM,
    forall_isCompact_dsupport_inter_prod_univ_iff_disjoint_dsupport_sectionKernelOperator,
    sectionKernelOperator_realKernelCLM]
  simp only [ContinuousLinearMap.coe_coe]

end TauCeti.BundleDistribution

/-! ### Operators between bundle tests -/

namespace ContinuousLinearMap

open TauCeti.BundleDistribution

section Kernel

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]
  [SigmaCompactSpace N] [T2Space N] [MeasurableSpace E] [BorelSpace E]
  (B : BundleTest J G W →L[ℂ] BundleTest I F V)

/-- The real kernel of the complex Schwartz kernel of a complex-linear map `B` between bundle tests
is the Schwartz kernel of `B` as a real-linear map. -/
@[simp]
theorem realKernelCLM_sectionSchwartzKernelDistributionComplex :
    realKernelCLM I J F V G W B.sectionSchwartzKernelDistributionComplex =
      (B.restrictScalars ℝ).sectionSchwartzKernelDistribution := by
  refine sectionKernelOperator_injective (LinearMap.ext fun t ↦ ?_)
  rw [sectionKernelOperator_realKernelCLM, ContinuousLinearMap.coe_coe,
    sectionKernelOperatorComplex_sectionSchwartzKernelDistributionComplex_apply,
    sectionKernelOperator_sectionSchwartzKernelDistribution_apply, coe_restrictScalars']

/-- **The complex and the real Schwartz kernel have the same support.** For a complex-linear map
`B` between bundle tests, the support of its complex kernel is that of the kernel of `B` as a
real-linear map (`ContinuousLinearMap.sectionSchwartzKernel`). -/
theorem dsupport_sectionSchwartzKernelDistributionComplex :
    dsupport B.sectionSchwartzKernelDistributionComplex =
      dsupport (B.restrictScalars ℝ).sectionSchwartzKernel := by
  rw [← dsupport_realKernelCLM, realKernelCLM_sectionSchwartzKernelDistributionComplex,
    dsupport_sectionSchwartzKernelDistribution]

/-- **The complex kernel of a cut-off operator between bundle tests.** If the complex-linear map `C`
is `t ↦ f · B (g t)`, for smooth real functions `f` and `g`, then its complex Schwartz kernel is
that of `B` multiplied by `(x, y) ↦ f x * g y`. -/
theorem sectionSchwartzKernelDistributionComplex_eq_smulLeftDualCLM_mulProd
    {B C : BundleTest J G W →L[ℂ] BundleTest I F V} {f : C^∞⟮I, M; ℝ⟯} {g : C^∞⟮J, N; ℝ⟯}
    (hC : C.restrictScalars ℝ = smulLeftCLM f ∘L B.restrictScalars ℝ ∘L smulLeftCLM g) :
    C.sectionSchwartzKernelDistributionComplex =
      smulLeftDualCLM (f.mulProd g) B.sectionSchwartzKernelDistributionComplex := by
  rw [eq_smul_mapCLM_realKernelCLM C.sectionSchwartzKernelDistributionComplex,
    realKernelCLM_sectionSchwartzKernelDistributionComplex, hC,
    sectionSchwartzKernelDistribution_smulLeftCLM_comp_comp_smulLeftCLM, mapCLM_smulLeftDualCLM,
    ← map_smul, ← realKernelCLM_sectionSchwartzKernelDistributionComplex,
    ← eq_smul_mapCLM_realKernelCLM]

end Kernel

section Restriction

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [ContMDiffVectorBundle ∞ F V I] [J.Boundaryless] [SigmaCompactSpace N] [T2Space N]
  (B : BundleTest J G W →L[ℂ] BundleTest I F V)

/-- **The complex kernel determines the operator.** Two continuous complex-linear maps between
bundle tests with the same complex Schwartz kernel are equal. -/
theorem sectionSchwartzKernelDistributionComplex_injective :
    Function.Injective fun B : BundleTest J G W →L[ℂ] BundleTest I F V ↦
      B.sectionSchwartzKernelDistributionComplex := by
  intro B B' (h : B.sectionSchwartzKernelDistributionComplex =
    B'.sectionSchwartzKernelDistributionComplex)
  refine ContinuousLinearMap.ext fun t ↦ BundleTest.ext <| congrFun <|
    ofSection_injective_of_continuous (I := I) (B t).contMDiff.continuous
      (B' t).contMDiff.continuous ?_
  ext φ
  refine (sectionSchwartzKernelDistributionComplex_dualDensityProdComplex B φ t).symm.trans ?_
  rw [h]
  exact sectionSchwartzKernelDistributionComplex_dualDensityProdComplex B' φ t

/-- **The complex kernel vanishes on `O₁ × O₂` exactly when the restriction of the operator does.**
For open sets `O₁ ⊆ M` and `O₂ ⊆ N`, the support of the complex Schwartz kernel of `B` misses
`O₁ × O₂` exactly when `B t` vanishes on `O₁` for every test `t` supported in `O₂`. -/
theorem disjoint_prod_dsupport_sectionSchwartzKernelDistributionComplex_iff {O₁ : Set M}
    {O₂ : Set N} (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) :
    Disjoint (O₁ ×ˢ O₂) (dsupport B.sectionSchwartzKernelDistributionComplex) ↔
      ∀ t : BundleTest J G W, closure {y | t y ≠ 0} ⊆ O₂ → ∀ x ∈ O₁, B t x = 0 := by
  simpa only [dsupport_sectionSchwartzKernelDistributionComplex, coe_restrictScalars'] using
    (B.restrictScalars ℝ).disjoint_prod_dsupport_sectionSchwartzKernel_iff hO₁ hO₂

/-- **Proper support over `N`.** The support of the complex Schwartz kernel of `B` meets every
`M × L`, for `L ⊆ N` compact, in a compact set exactly when for every compact `L ⊆ N` there is a
compact `L' ⊆ M` containing the supports of the images of all tests supported in `L`. -/
theorem
    forall_isCompact_dsupport_sectionSchwartzKernelDistributionComplex_inter_univ_prod_iff :
    (∀ L : Set N, IsCompact L →
        IsCompact (dsupport B.sectionSchwartzKernelDistributionComplex ∩ univ ×ˢ L)) ↔
      ∀ L : Set N, IsCompact L → ∃ L' : Set M, IsCompact L' ∧
        ∀ t : BundleTest J G W, closure {y | t y ≠ 0} ⊆ L → closure {x | B t x ≠ 0} ⊆ L' := by
  simpa only [dsupport_sectionSchwartzKernelDistributionComplex, coe_restrictScalars'] using
    (B.restrictScalars ℝ).forall_isCompact_dsupport_sectionSchwartzKernel_inter_univ_prod_iff

/-- **Proper support over `M`.** The support of the complex Schwartz kernel of `B` meets every
`K × N`, for `K ⊆ M` compact, in a compact set exactly when for every compact `K ⊆ M` there is a
compact `K' ⊆ N` such that `B t` vanishes on `K` whenever `t` vanishes near `K'`. -/
theorem
    forall_isCompact_dsupport_sectionSchwartzKernelDistributionComplex_inter_prod_univ_iff :
    (∀ K : Set M, IsCompact K →
        IsCompact (dsupport B.sectionSchwartzKernelDistributionComplex ∩ K ×ˢ univ)) ↔
      ∀ K : Set M, IsCompact K → ∃ K' : Set N, IsCompact K' ∧
        ∀ t : BundleTest J G W, (∀ᶠ y in 𝓝ˢ K', t y = 0) → ∀ x ∈ K, B t x = 0 := by
  simpa only [dsupport_sectionSchwartzKernelDistributionComplex, coe_restrictScalars'] using
    (B.restrictScalars ℝ).forall_isCompact_dsupport_sectionSchwartzKernel_inter_prod_univ_iff

end Restriction

end ContinuousLinearMap
