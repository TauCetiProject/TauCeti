/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.DoubleDual.Line
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.CompactSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.DensityTranspose
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Operator
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Restriction
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Transpose
import TauCeti.Topology.Compactness.Compact

/-!
# The Schwartz kernel of a density transpose

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models, with density lines `|Λ|_M` and `|Λ|_N`, and let `V → M` and `W → N` be finite-rank smooth
real vector bundles. A continuous linear map `A : Γ_c(W) → Γ_c(V)` between bundle tests has a
Schwartz kernel `K_A` on the tests of `Hom(V, |Λ|_M) ⊠ W` over `M × N`, with
`K_A (φ ⊠ t) = ∫ φ (A t)` (`ContinuousLinearMap.sectionSchwartzKernel`). A **density transpose**
of `A` is a continuous linear map `B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` between the
dual-density tests with

`∫ (B φ) (t) = ∫ φ (A t)`

for every dual-density test `φ` of `V` and every test `t` of `W`
(`ContinuousLinearMap.IsDensityTranspose`). It is the operator through which
`A` acts on distributional sections. Its kernel `K_B` lives on the tests of
`Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` over `N × M`.

**Transposing an operator swaps the two variables of its kernel, with dual and density
coefficients**
(`ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernel_apply_eq_transposeKernel`): read
through evaluation `W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)` on the first factor, `K_B` is the transposed
kernel `K_Aᵗ` on the tests of `W ⊠ Hom(V, |Λ|_M)` (`TauCeti.BundleTest.transposeKernel`), with
`K_Aᵗ (t ⊠ φ) = K_A (φ ⊠ t)`. Since the identification is an isomorphism, this determines each
kernel from the other. Indeed, on a product test
`ψ ⊠ φ`, with `ψ` a test of `Hom(Hom(W, |Λ|_N), |Λ|_N)` corresponding to the test `t` of `W`,
`K_B (ψ ⊠ φ) = ∫ ψ (B φ) = ∫ (B φ) (t) = ∫ φ (A t) = K_A (φ ⊠ t)`, and product tests determine
kernels.

The identification of kernel tests is the transport of bundle tests along the first factor of the
external tensor product (`TauCeti.BundleTest.externalTensorRTensorCLE`) for the inverse of
evaluation `TauCeti.bundleLineDoubleDualEquiv`, which reads as the inverse of
`NormedSpace.inclusionInDoubleDual` in frames. This is
`TauCeti.BundleTest.doubleDualExternalTensorEquiv`; on external tensor products it is
`TauCeti.DualDensityTest.doubleDualEquiv` on the first factor.

**Supports.** This identification preserves supports, so the support of `K_B` is the swap of the
support of `K_A` (`ContinuousLinearMap.IsDensityTranspose.dsupport_sectionSchwartzKernel`). Through
the comparison between the supports of operators and of their kernels
(`SchwartzKernel/Restriction.lean`, `SchwartzKernel/ProperSupport.lean`), which uses models with an
inner product, as `ℝⁿ` has, transposition is dual on supports in three ways:

* for open `O₁ ⊆ M` and `O₂ ⊆ N`, `B φ` vanishes on `O₂` for all `φ` supported in `O₁` exactly when
  `A t` vanishes on `O₁` for all `t` supported in `O₂`
  (`ContinuousLinearMap.IsDensityTranspose.forall_apply_eq_zero_iff`); in particular, if `A t`
  vanishes for all `t` supported off a closed set `K ⊆ N`, then every `B φ` is supported in `K`
  (`ContinuousLinearMap.IsDensityTranspose.tsupport_apply_subset`);
* `B` sends the dual-density tests supported in each compact set into a fixed compact set exactly
  when `A` has finite propagation: for each compact `K ⊆ M`, `A t` vanishes on `K` whenever `t`
  vanishes near a fixed compact set
  (`ContinuousLinearMap.IsDensityTranspose.forall_exists_tsupport_subset_iff`);
* symmetrically, `B` has finite propagation exactly when `A` sends the tests supported in each
  compact set into a fixed compact set
  (`ContinuousLinearMap.IsDensityTranspose.forall_exists_apply_eq_zero_iff`).

So `A` is properly supported, in the sense of both conditions, exactly when `B` is. When `A` sends
the tests supported in each compact set into a fixed compact set, `B` thus has finite propagation,
so the action `T ↦ T ∘ B` of `A` on distributional sections preserves compact supports
(`ContinuousLinearMap.isCompact_dsupport_extendBundleDistributionCLM`,
`ContinuousLinearMap.extendBundleDistributionCLM_mem_compactlySupported`).

## Main declarations

* `TauCeti.BundleTest.doubleDualExternalTensorEquiv`: the tests of
  `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ X` and of `W ⊠ X` are isomorphic topological vector spaces.
* `ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernel_apply_eq_transposeKernel`: the
  kernel of a density transpose is the transposed kernel.
* `ContinuousLinearMap.IsDensityTranspose.dsupport_sectionSchwartzKernel`: its support is the swap
  of the support of the kernel of the operator.
* `ContinuousLinearMap.IsDensityTranspose.forall_apply_eq_zero_iff`: restriction to open sets is
  dual under density transposition.
* `ContinuousLinearMap.IsDensityTranspose.tsupport_apply_subset`: a density transpose is supported
  in every closed set off which the operator vanishes.
* `ContinuousLinearMap.IsDensityTranspose.forall_exists_tsupport_subset_iff`,
  `ContinuousLinearMap.IsDensityTranspose.forall_exists_apply_eq_zero_iff`: density transposition
  exchanges the two halves of proper support.
* `ContinuousLinearMap.extendBundleDistributionCLM_mem_compactlySupported`: an operator sending the
  tests supported in each compact set into a fixed compact set preserves compactly supported
  distributional sections.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the kernel of the transpose, the support of `K u` and properly supported
  kernels) and §6.3 (kernels of operators between sections of vector bundles, with values in
  densities).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct

namespace TauCeti

namespace BundleTest

section DensityTranspose

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {X : M → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℝ (X x)] [∀ x, TopologicalSpace (X x)]
  [TopologicalSpace (TotalSpace G X)] [FiberBundle G X] [VectorBundle ℝ G X]
  [ContMDiffVectorBundle ∞ G X I]

variable (I J F' W X) in
/-- **Kernel tests of a dual-density operator.** The bundle tests of
`Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ X` and of `W ⊠ X` over `N × M` are isomorphic topological vector
spaces, through the inverse of evaluation `W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)`
(`TauCeti.bundleLineDoubleDualEquiv`) on the first factor
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv_apply`). On external tensor products it is
`TauCeti.DualDensityTest.doubleDualEquiv` on the first factor
(`TauCeti.BundleTest.doubleDualExternalTensorEquiv_externalTensor`).

Its type is left to elaboration: instance search does not find the bundle structure of the external
tensor product `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ X`, which the generic transport
`TauCeti.BundleTest.externalTensorRTensorCLE` supplies. -/
def doubleDualExternalTensorEquiv :=
  externalTensorRTensorCLE (I := J) (J := I) (F := (F' →L[ℝ] ℝ) →L[ℝ] ℝ) (F' := F')
    (V := fun y ↦ (W y →L[ℝ] DensityBundle J N y) →L[ℝ] DensityBundle J N y) (V' := W)
    (G := G) X
    (fun y ↦ (bundleLineDoubleDualEquiv (F := F') W (DensityBundle J N) y).symm.toLinearEquiv)
    (fun a ↦ ⟨fun _ ↦ ((inclusionInDoubleDualEquiv ℝ F').symm : _ →L[ℝ] F'), contMDiffOn_const,
      fun y hy u ↦ by
        have hD := hy.1
        rw [hom_trivializationAt_baseSet, hom_trivializationAt_baseSet] at hD
        have h := (trivializationAt F' W a).bundleLineDoubleDualEquiv_symm_inFrame
          (trivializationAt ℝ (DensityBundle J N) a) ⟨hy.2, hD.2⟩ u
        rw [← inclusionInDoubleDualEquiv_apply] at h
        exact (ContinuousLinearEquiv.eq_symm_apply _).2 h⟩)
    (fun a ↦ ⟨fun _ ↦ NormedSpace.inclusionInDoubleDual ℝ F', contMDiffOn_const,
      fun y hy w ↦ by
        have hD := hy.2
        rw [hom_trivializationAt_baseSet, hom_trivializationAt_baseSet] at hD
        exact (trivializationAt F' W a).bundleLineDoubleDualEquiv_inFrame
          (trivializationAt ℝ (DensityBundle J N) a) ⟨hy.1, hD.2⟩ w⟩)

omit [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- The identification of kernel tests applies the inverse of evaluation
`W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)` to the first factor of the values of a test. -/
@[simp]
theorem doubleDualExternalTensorEquiv_apply (p : N × M) :
    ∀ Φ, doubleDualExternalTensorEquiv I J F' W X (G := G) Φ p =
      ExternalTensor.rTensor X (fun y ↦
        (bundleLineDoubleDualEquiv (F := F') W (DensityBundle J N) y).symm.toLinearEquiv) p
          (Φ p) :=
  fun _ ↦ externalTensorRTensorCLE_apply ..

omit [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)] in
/-- The identification of kernel tests preserves closed supports. -/
theorem tsupport_doubleDualExternalTensorEquiv (Φ) :
    closure {p | doubleDualExternalTensorEquiv I J F' W X (G := G) Φ p ≠ 0} =
      closure {p | Φ p ≠ 0} := by
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, doubleDualExternalTensorEquiv_apply, LinearEquiv.map_ne_zero_iff]

variable [∀ x, IsTopologicalAddGroup (X x)] [∀ x, ContinuousSMul ℝ (X x)]

/-- On an external tensor product `ψ ⊠ t`, the identification of kernel tests is
`TauCeti.DualDensityTest.doubleDualEquiv` on the first factor. -/
@[simp]
theorem doubleDualExternalTensorEquiv_externalTensor
    (ψ : DualDensityTest J N (F' →L[ℝ] ℝ) fun y ↦ W y →L[ℝ] DensityBundle J N y)
    (t : BundleTest I G X) :
    doubleDualExternalTensorEquiv I J F' W X (ψ.externalTensor t) =
      (DualDensityTest.doubleDualEquiv ψ).externalTensor t := by
  refine BundleTest.ext fun p ↦ ?_
  rw [doubleDualExternalTensorEquiv_apply, externalTensor_apply (DualDensityTest.doubleDualEquiv ψ),
    DualDensityTest.doubleDualEquiv_apply]
  -- The values of `ψ ⊠ t` are `ψ p.1 ⊗ t p.2`, for the fibre instances of the double dual.
  refine (congrArg (ExternalTensor.rTensor X _ p) (externalTensor_apply ψ t p)).trans ?_
  rw [ExternalTensor.rTensor_tmul, ContinuousLinearEquiv.coe_toLinearEquiv]

end

variable [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless] [T2Space N] [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- **The kernel of a density transpose is the transposed kernel.** Let
`A : Γ_c(W) → Γ_c(V)` be a continuous linear map between bundle tests over `N` and `M`, and
`B : Γ_c(Hom(V, |Λ|_M)) → Γ_c(Hom(W, |Λ|_N))` a density transpose of it, `∫ (B φ) (t) = ∫ φ (A t)`
for all dual-density tests `φ` of `V` and tests `t` of `W`
(`ContinuousLinearMap.IsDensityTranspose`).
The Schwartz kernel of `B` lives on the tests of `Hom(Hom(W, |Λ|_N), |Λ|_N) ⊠ Hom(V, |Λ|_M)` over
`N × M`. Read on the tests of `W ⊠ Hom(V, |Λ|_M)` through evaluation
`W ≅ Hom(Hom(W, |Λ|_N), |Λ|_N)` (`TauCeti.BundleTest.doubleDualExternalTensorEquiv`), it is the
transposed kernel of `A`: the kernel of `A` with its two variables swapped
(`TauCeti.BundleTest.transposeKernel`). -/
theorem _root_.ContinuousLinearMap.IsDensityTranspose.sectionSchwartzKernel_apply_eq_transposeKernel
    {A : BundleTest J F' W →L[ℝ] BundleTest I F V}
    {B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W} (hAB : A.IsDensityTranspose B) :
    ∀ Φ, B.sectionSchwartzKernel Φ = transposeKernel A.sectionSchwartzKernel
      (doubleDualExternalTensorEquiv I J F' W (fun x ↦ V x →L[ℝ] DensityBundle I M x) Φ) := by
  refine apply_eq_apply_externalTensorRTensorCLE _ _ _ fun ψ φ ↦ ?_
  rw [transposeKernel_externalTensor,
    ContinuousLinearMap.sectionSchwartzKernel_externalTensor_eq_integralDensity,
    ContinuousLinearMap.sectionSchwartzKernel_externalTensor_eq_integralDensity,
    ← ContinuousLinearMap.isDensityTranspose_iff.1 hAB φ]
  congr 1
  funext y
  rw [mapCLM_apply]
  -- `ψ y` evaluates a density-valued functional `ℓ` at the vector `ev⁻¹ (ψ y)` of `W y`.
  exact (apply_bundleLineDoubleDualEquiv_symm (F := F') W (DensityBundle J N) y (ψ y) (B φ y)).symm

/-- **The support of the kernel of a density transpose** is the swap of the support of the kernel
of the operator: if `B` is a density transpose of `A`, then `(y, x)` lies in the support of `K_B`
exactly when `(x, y)` lies in the support of `K_A`. -/
theorem _root_.ContinuousLinearMap.IsDensityTranspose.dsupport_sectionSchwartzKernel
    {A : BundleTest J F' W →L[ℝ] BundleTest I F V}
    {B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W} (hAB : A.IsDensityTranspose B) :
    dsupport B.sectionSchwartzKernel = Prod.swap ⁻¹' dsupport A.sectionSchwartzKernel := by
  -- `K_B` is the transposed kernel of `A` precomposed with an isomorphism of kernel tests which
  -- preserves supports.
  rw [funext hAB.sectionSchwartzKernel_apply_eq_transposeKernel]
  refine (dsupport_comp_of_surjective (T := ⇑(transposeKernel A.sectionSchwartzKernel)) ?_ ?_).trans
    (dsupport_transposeKernel _)
  · exact ContinuousLinearEquiv.surjective _
  · exact fun Φ ↦ tsupport_doubleDualExternalTensorEquiv Φ

end DensityTranspose

end BundleTest

end TauCeti

/-! ### Supports and proper support of density transposes -/

namespace ContinuousLinearMap.IsDensityTranspose

open TauCeti TauCeti.BundleTest Filter Topology

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [J.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N] [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  {A : BundleTest J F' W →L[ℝ] BundleTest I F V}
  {B : DualDensityTest I M F V →L[ℝ] DualDensityTest J N F' W}

/-- **Restriction to open sets is dual under density transposition.** Let `B` be a density
transpose of `A`, and let `O₁ ⊆ M` and `O₂ ⊆ N` be open. Then `B φ` vanishes on `O₂` for every
dual-density test `φ` supported in `O₁` exactly when `A t` vanishes on `O₁` for every test `t`
supported in `O₂`. -/
theorem forall_apply_eq_zero_iff (hAB : A.IsDensityTranspose B) {O₁ : Set M} {O₂ : Set N}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) :
    (∀ φ : DualDensityTest I M F V, closure {x | φ x ≠ 0} ⊆ O₁ → ∀ y ∈ O₂, B φ y = 0) ↔
      ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ O₂ → ∀ x ∈ O₁, A t x = 0 := by
  rw [← B.disjoint_prod_dsupport_sectionSchwartzKernel_iff hO₂ hO₁,
    ← A.disjoint_prod_dsupport_sectionSchwartzKernel_iff hO₁ hO₂,
    hAB.dsupport_sectionSchwartzKernel, ← Set.preimage_swap_prod,
    Set.disjoint_preimage_iff Prod.swap_surjective]

/-- **A density transpose is supported where the operator reads its input.** Let `B` be a density
transpose of `A`, and let `K ⊆ N` be closed. If `A t = 0` for every test `t` supported off `K`,
then every `B φ` is supported in `K`. -/
theorem tsupport_apply_subset (hAB : A.IsDensityTranspose B) {K : Set N} (hK : IsClosed K)
    (h : ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ Kᶜ → A t = 0)
    (φ : DualDensityTest I M F V) : closure {y | B φ y ≠ 0} ⊆ K := by
  refine closure_minimal (fun y hy ↦ ?_) hK
  by_contra hyK
  refine hy ((hAB.forall_apply_eq_zero_iff isOpen_univ hK.isOpen_compl).2
    (fun t ht x _ ↦ ?_) φ (Set.subset_univ _) y hyK)
  rw [h t ht, BundleTest.zero_apply]

/-- **A density transpose has compactly supported outputs exactly when the operator has finite
propagation.** Let `B` be a density transpose of `A`. For every compact `K ⊆ M` there is a compact
`K' ⊆ N` containing the supports of the `B φ` for all dual-density tests `φ` supported in `K`,
exactly when for every compact `K ⊆ M` there is a compact `K' ⊆ N` such that `A t` vanishes on `K`
whenever the test `t` vanishes near `K'`. -/
theorem forall_exists_tsupport_subset_iff (hAB : A.IsDensityTranspose B) :
    (∀ K : Set M, IsCompact K → ∃ K' : Set N, IsCompact K' ∧ ∀ φ : DualDensityTest I M F V,
      closure {x | φ x ≠ 0} ⊆ K → closure {y | B φ y ≠ 0} ⊆ K') ↔
      ∀ K : Set M, IsCompact K → ∃ K' : Set N, IsCompact K' ∧
        ∀ t : BundleTest J F' W, (∀ᶠ y in 𝓝ˢ K', t y = 0) → ∀ x ∈ K, A t x = 0 := by
  rw [← B.forall_isCompact_dsupport_sectionSchwartzKernel_inter_univ_prod_iff,
    ← A.forall_isCompact_dsupport_sectionSchwartzKernel_inter_prod_univ_iff,
    hAB.dsupport_sectionSchwartzKernel]
  exact forall₂_congr fun _ _ ↦ isCompact_preimage_swap_inter_prod_iff

/-- **A density transpose has finite propagation exactly when the operator has compactly supported
outputs.** Let `B` be a density transpose of `A`. For every compact `L ⊆ N` there is a compact
`L' ⊆ M` such that `B φ` vanishes on `L` whenever the dual-density test `φ` vanishes near `L'`,
exactly when for every compact `L ⊆ N` there is a compact `L' ⊆ M` containing the supports of the
`A t` for all tests `t` supported in `L`. -/
theorem forall_exists_apply_eq_zero_iff (hAB : A.IsDensityTranspose B) :
    (∀ L : Set N, IsCompact L → ∃ L' : Set M, IsCompact L' ∧ ∀ φ : DualDensityTest I M F V,
      (∀ᶠ x in 𝓝ˢ L', φ x = 0) → ∀ y ∈ L, B φ y = 0) ↔
      ∀ L : Set N, IsCompact L → ∃ L' : Set M, IsCompact L' ∧
        ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ L → closure {x | A t x ≠ 0} ⊆ L' := by
  rw [← B.forall_isCompact_dsupport_sectionSchwartzKernel_inter_prod_univ_iff,
    ← A.forall_isCompact_dsupport_sectionSchwartzKernel_inter_univ_prod_iff,
    hAB.dsupport_sectionSchwartzKernel]
  exact forall₂_congr fun _ _ ↦ isCompact_preimage_swap_inter_prod_iff

end ContinuousLinearMap.IsDensityTranspose

section CompactlySupported

open TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {N : Type*}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J] {A : BundleTest J F' W →L[ℝ] BundleTest I F V}

/-- **Maps between bundle tests with proper outputs preserve compactly supported distributional
sections.** If the continuous linear map `A : Γ_c(W) → Γ_c(V)` has a density transpose and sends the
tests supported in each compact set to tests supported in one compact set, then its action on
distributional sections preserves compact support. -/
theorem ContinuousLinearMap.extendBundleDistributionCLM_mem_compactlySupported
    (hA : ∃ B, A.IsDensityTranspose B)
    (hAs : ∀ L : Set N, IsCompact L → ∃ L' : Set M, IsCompact L' ∧ ∀ t : BundleTest J F' W,
      closure {y | t y ≠ 0} ⊆ L → closure {x | A t x ≠ 0} ⊆ L')
    (T : BundleDistribution.compactlySupported J N F' W) :
    A.extendBundleDistributionCLM T.val ∈ BundleDistribution.compactlySupported I M F V := by
  borelize E
  borelize E'
  have (y : N) := VectorBundle.isTopologicalAddGroup ℝ F' W y
  have (y : N) := VectorBundle.continuousSMul ℝ F' W y
  exact BundleTest.mem_compactlySupportedDual.2 <|
    A.isCompact_dsupport_extendBundleDistributionCLM
      (hA.choose_spec.isDensityTranspose_densityTranspose.forall_exists_apply_eq_zero_iff.2 hAs)
      (BundleTest.mem_compactlySupportedDual.1 T.property)

end CompactlySupported
