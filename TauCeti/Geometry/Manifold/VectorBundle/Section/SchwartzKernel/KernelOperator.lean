/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.BundleDistribution
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Transpose
import TauCeti.Analysis.LocallyConvex.Barrelled.Basic

/-!
# The operator defined by a Schwartz kernel on vector bundles

Let `M` and `N` be smooth manifolds and `V → M`, `W → N` finite-rank smooth real vector bundles.
A distributional section `K` of the bundle `V ⊠ Hom(W, |Λ|_N)` over `M × N`
(`TauCeti.DensityBundle.KernelCoeff`) defines an operator from the tests of `W` to the
distributional sections of `V`, the **operator with Schwartz kernel** `K`
(`TauCeti.BundleDistribution.sectionKernelOperator`):

`⟨A_K s, φ⟩ = K (φ ⊗ s)`

for every test `s` of `W` and every test `φ` of the `V`-dual densities, where `φ ⊗ s` is the
product of `TauCeti.BundleTest.dualDensityProd`. This is the converse half of the Schwartz kernel
theorem with coefficients in vector bundles, in the form of Hörmander, Theorem 5.2.1 and §6.3:
the kernels correspond one-to-one to the operators that are continuous for the weak topology of
distributional sections, and also to the continuous linear operators for the topology of compact
convergence on distributional sections.

* The product `φ ⊗ s` is continuous in each factor (`TauCeti.BundleTest.dualDensityProdRightCLM`,
  `TauCeti.BundleTest.dualDensityProdLeftCLM`), so `A_K s` is a distributional section and `A_K`
  is continuous for the weak topology of distributional sections: `s ↦ ⟨A_K s, φ⟩` is continuous
  for every `φ` (`TauCeti.BundleDistribution.continuous_sectionKernelOperator_apply`).
* Over a Hausdorff Lindelöf base `N` (for instance a σ-compact one) the bundle tests of `W` form a
  barrelled space, so the separately continuous bilinear map `(s, φ) ↦ K (φ ⊗ s)` is
  hypocontinuous (`LinearMap.continuous_of_barrelledSpace`), and `A_K` is continuous for the
  topology of compact convergence on distributional sections
  (`TauCeti.BundleDistribution.continuous_sectionKernelOperator`). It is a continuous linear
  operator `TauCeti.BundleDistribution.sectionKernelOperatorCLM K`, linear in `K`.
* The kernel is determined by its operator
  (`TauCeti.BundleDistribution.sectionKernelOperator_injective`), since the products `φ ⊗ s`
  determine distributional sections (`TauCeti.BundleTest.ext_dualDensityProd`).
* Conversely every linear operator from the tests of `W` to the distributional sections of `V`
  which is continuous for the weak topology has exactly one kernel
  (`LinearMap.existsUnique_sectionKernelOperator_eq`); these are exactly the operators with a
  kernel (`LinearMap.exists_sectionKernelOperator_eq_iff`). This includes every continuous linear
  operator, for the topology of compact convergence on the distributional sections
  (`ContinuousLinearMap.existsUnique_sectionKernelOperator_eq`), whose kernel is the one of
  `ContinuousLinearMap.existsUnique_schwartzKernel_dualDensityProd`
  (`TauCeti.BundleDistribution.sectionKernelOperator_eq_iff`).
* Together, `K ↦ A_K` is a linear equivalence from the distributional sections of
  `V ⊠ Hom(W, |Λ|_N)` over `M × N` onto the continuous linear operators from the tests of `W` to
  the distributional sections of `V` (`TauCeti.BundleDistribution.sectionKernelOperatorEquiv`);
  the kernel of `A` takes the value `⟨A s, φ⟩` at `φ ⊗ s`
  (`TauCeti.BundleDistribution.sectionKernelOperatorEquiv_symm_apply_dualDensityProd`).
* For a continuous linear operator `A` between bundle tests, the operator with the kernel
  `K_A` of `A` (`ContinuousLinearMap.sectionSchwartzKernelDistribution`) sends `s` to the
  distributional section of `A s`
  (`ContinuousLinearMap.sectionKernelOperator_sectionSchwartzKernelDistribution_apply`): pairing
  with the kernel recovers the operator.
* The output `A_K s` is supported in the points `x` with `(x, y)` in the support of `K` for some `y`
  in the support of `s` (`TauCeti.BundleDistribution.dsupport_sectionKernelOperator_subset`), so a
  kernel whose support meets every `M × L`, `L ⊆ N` compact, in a compact set sends tests to
  compactly supported distributional sections
  (`TauCeti.BundleDistribution.isCompact_dsupport_sectionKernelOperator`).

The construction and its API follow the Euclidean operator with a Schwartz kernel,
`Distribution.kernelOperator`, with `Distribution.continuous_kernelOperator_apply`,
`Distribution.continuous_kernelOperator`, `LinearMap.existsUnique_kernelOperator_eq`,
`LinearMap.exists_kernelOperator_eq_iff`, `ContinuousLinearMap.existsUnique_kernelOperator_eq` and
`Distribution.kernelOperatorEquiv`. The proof of continuity for compact convergence follows the
operator with a kernel on the tests of `V ⊠ W`,
`ContinuousLinearMap.continuous_comp_externalTensorRightCLM` and
`ContinuousLinearMap.externalTensorKernelOperator`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.2.1 (the Schwartz kernel theorem) and §6.3 (kernels of operators
  between sections of vector bundles).
-/

public section

noncomputable section

open Bundle Set
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM

open TauCeti TauCeti.DensityBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]

local notation "PK" => ProjectiveTensor ℝ F (G →L[ℝ] ℝ)

namespace TauCeti.BundleDistribution

open BundleTest

/-- The **operator with Schwartz kernel** `K`: a distributional section `K` of
`V ⊠ Hom(W, |Λ|_N)` over `M × N` defines the linear map from the tests of `W` to the distributional
sections of `V` sending `s` to the distributional section `φ ↦ K (φ ⊗ s)`
(`TauCeti.BundleTest.dualDensityProd`). -/
def sectionKernelOperator (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    BundleTest J G W →ₗ[ℝ] BundleDistribution I M F V where
  toFun s := ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _
    ((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K ∘L dualDensityProdRightCLM s)
  map_add' s s' := by ext φ; simp [dualDensityProd_add]
  map_smul' c s := by ext φ; simp [dualDensityProd_smul]

/-- The operator with kernel `K` pairs the test `s` with the dual-density test `φ` to
`K (φ ⊗ s)`. -/
@[simp]
theorem sectionKernelOperator_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (s : BundleTest J G W) (φ : DualDensityTest I M F V) :
    sectionKernelOperator K s φ = K (φ.dualDensityProd s) := by
  simp [sectionKernelOperator]

/-- The operator with kernel `K` is the linear map `A` exactly when `K (φ ⊗ s) = ⟨A s, φ⟩` for all
tests `s` of `W` and dual-density tests `φ` of `V`. -/
theorem sectionKernelOperator_eq_iff
    {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)}
    {A : BundleTest J G W →ₗ[ℝ] BundleDistribution I M F V} :
    sectionKernelOperator K = A ↔ ∀ φ s, K (φ.dualDensityProd s) = A s φ := by
  refine ⟨fun h φ s ↦ by rw [← h, sectionKernelOperator_apply], fun h ↦ ?_⟩
  ext s φ
  rw [sectionKernelOperator_apply, h]

/-- The operator with kernel `K + K'` is the sum of the operators with kernels `K` and `K'`. -/
@[simp]
theorem sectionKernelOperator_add
    (K K' : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    sectionKernelOperator (K + K') =
      (sectionKernelOperator K + sectionKernelOperator K' :
        BundleTest J G W →ₗ[ℝ] BundleDistribution I M F V) :=
  sectionKernelOperator_eq_iff.2 fun _ _ ↦ by simp

/-- The operator with kernel `c • K` is `c` times the operator with kernel `K`. -/
@[simp]
theorem sectionKernelOperator_smul (c : ℝ)
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    sectionKernelOperator (c • K) =
      (c • sectionKernelOperator K : BundleTest J G W →ₗ[ℝ] BundleDistribution I M F V) :=
  sectionKernelOperator_eq_iff.2 fun _ _ ↦ by simp

/-- The operator with the zero kernel is zero. -/
@[simp]
theorem sectionKernelOperator_zero :
    sectionKernelOperator (0 : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) =
      (0 : BundleTest J G W →ₗ[ℝ] BundleDistribution I M F V) :=
  sectionKernelOperator_eq_iff.2 fun _ _ ↦ by simp

/-- The operator with kernel `K` is continuous for the weak topology of distributional sections:
`s ↦ ⟨sectionKernelOperator K s, φ⟩` is continuous for every dual-density test `φ`. -/
theorem continuous_sectionKernelOperator_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (φ : DualDensityTest I M F V) :
    Continuous fun s : BundleTest J G W ↦ sectionKernelOperator K s φ := by
  refine ((map_continuous K).comp (dualDensityProdLeftCLM (G := G) (W := W) φ).continuous).congr
    fun s ↦ ?_
  rw [Function.comp_apply, dualDensityProdLeftCLM_apply, sectionKernelOperator_apply]

section Support

variable [T2Space M] [T2Space N]

/-- **The support of an output.** The distributional section `sectionKernelOperator K s` is
supported in the points `x` with `(x, y)` in the support of `K` for some `y` in the support of
`s`. -/
theorem dsupport_sectionKernelOperator_subset
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) (s : BundleTest J G W) :
    dsupport (sectionKernelOperator K s) ⊆
      Prod.fst '' (dsupport K ∩ univ ×ˢ closure {y | s y ≠ 0}) :=
  dsupport_subset_image_fst_of_tsupport_subset s.isCompact_tsupport
    (fun φ ↦ tsupport_dualDensityProd_subset φ s) fun φ ↦ sectionKernelOperator_apply K s φ

/-- **Kernels with proper support over `N` give compactly supported outputs.** If the support of
`K` meets `M × L` in a compact set for every compact `L ⊆ N`, then every output
`sectionKernelOperator K s` has compact support. -/
theorem isCompact_dsupport_sectionKernelOperator
    {K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)}
    (hK : ∀ L : Set N, IsCompact L → IsCompact (dsupport K ∩ univ ×ˢ L))
    (s : BundleTest J G W) : IsCompact (dsupport (sectionKernelOperator K s)) :=
  ((hK _ s.isCompact_tsupport).image continuous_fst).of_isClosed_subset (isClosed_dsupport _)
    (dsupport_sectionKernelOperator_subset K s)

end Support

section Continuous

variable [T2Space N] [LindelofSpace N]

/-- **The operator with a Schwartz kernel is continuous.** For a distributional section `K` of
`V ⊠ Hom(W, |Λ|_N)` over `M × N`, the operator `s ↦ (φ ↦ K (φ ⊗ s))` from the tests of `W` to the
distributional sections of `V` is continuous for the topology of compact convergence on
distributional sections, not only for the weak topology
(`TauCeti.BundleDistribution.continuous_sectionKernelOperator_apply`). -/
theorem continuous_sectionKernelOperator
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    Continuous (sectionKernelOperator (G := G) (W := W) K) := by
  -- The bilinear map `(s, φ) ↦ K (φ ⊗ s)` is continuous in each variable, and the bundle tests of
  -- `W` are barrelled, so it is continuous in `s` for uniform convergence on bounded sets of `φ`,
  -- which is finer than compact convergence.
  let e := ContinuousLinearMap.toUniformConvergenceCLM (RingHom.id ℝ) ℝ
    {S : Set (DualDensityTest I M F V) | IsCompact S}
  let B : BundleTest J G W →ₗ[ℝ] DualDensityTest I M F V →L[ℝ] ℝ :=
    e.symm.toLinearMap ∘ₗ sectionKernelOperator K
  have hB : Continuous B := LinearMap.continuous_of_barrelledSpace B fun φ ↦
    (continuous_sectionKernelOperator_apply K φ).congr fun s ↦ by simp [B, e]
  -- `sectionKernelOperator K` is `B` followed by the identity `e` into compact convergence.
  have hKB : ⇑(sectionKernelOperator (G := G) (W := W) K) = e ∘ B :=
    funext fun s ↦ (e.apply_symm_apply _).symm
  rw [hKB]
  exact (ContinuousLinearMap.toUniformConvergenceCLM_continuous _ ℝ _
    fun _ hS ↦ IsCompact.isVonNBounded ℝ hS).comp hB

/-- The operator with Schwartz kernel `K`, `s ↦ (φ ↦ K (φ ⊗ s))`, as a continuous linear map from
the tests of `W` to the distributional sections of `V`
(`TauCeti.BundleDistribution.continuous_sectionKernelOperator`). It is linear in `K`. -/
def sectionKernelOperatorCLM :
    BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W) →ₗ[ℝ]
      BundleTest J G W →L[ℝ] BundleDistribution I M F V where
  toFun K := ⟨sectionKernelOperator K, continuous_sectionKernelOperator K⟩
  map_add' K K' := ContinuousLinearMap.coe_injective (sectionKernelOperator_add K K')
  map_smul' c K := ContinuousLinearMap.coe_injective (sectionKernelOperator_smul c K)

/-- As a linear map, the continuous operator with kernel `K` is `sectionKernelOperator K`. -/
@[simp]
theorem coe_sectionKernelOperatorCLM
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    (sectionKernelOperatorCLM (I := I) (J := J) (F := F) (V := V) (G := G) (W := W) K :
        BundleTest J G W →ₗ[ℝ] BundleDistribution I M F V) =
      sectionKernelOperator K :=
  (rfl)

/-- The operator with kernel `K` pairs the test `s` with the dual-density test `φ` to
`K (φ ⊗ s)`. -/
@[simp]
theorem sectionKernelOperatorCLM_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W))
    (s : BundleTest J G W) (φ : DualDensityTest I M F V) :
    sectionKernelOperatorCLM (I := I) (J := J) (F := F) (V := V) (G := G) (W := W) K s φ =
      K (φ.dualDensityProd s) :=
  sectionKernelOperator_apply K s φ

end Continuous

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]
  [SigmaCompactSpace N] [T2Space N]

/-- **A Schwartz kernel is determined by its operator**, since the products `φ ⊗ s` determine
distributional sections of `V ⊠ Hom(W, |Λ|_N)` (`TauCeti.BundleTest.ext_dualDensityProd`). -/
theorem sectionKernelOperator_injective :
    Function.Injective
      (sectionKernelOperator (I := I) (J := J) (F := F) (V := V) (G := G) (W := W)) :=
  fun K K' h ↦ (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm.injective <|
    ext_dualDensityProd fun φ s ↦ by
      simpa using sectionKernelOperator_eq_iff.1 h φ s

/-- A Schwartz kernel is determined by its continuous operator. -/
theorem sectionKernelOperatorCLM_injective :
    Function.Injective
      (sectionKernelOperatorCLM (I := I) (J := J) (F := F) (V := V) (G := G) (W := W)) :=
  fun K K' h ↦ sectionKernelOperator_injective <| by
    rw [← coe_sectionKernelOperatorCLM K, ← coe_sectionKernelOperatorCLM K', h]

end TauCeti.BundleDistribution

open TauCeti.BundleTest TauCeti.BundleDistribution

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]
  [SigmaCompactSpace N] [T2Space N]

/-- **The Schwartz kernel theorem for distributional sections, operator form.** Every linear map
`A` from the tests of `W` to the distributional sections of `V` which is continuous for the weak
topology of distributional sections, that is, with `s ↦ ⟨A s, φ⟩` continuous for every
dual-density test `φ` of `V`, is the operator with exactly one Schwartz kernel: a distributional
section `K` of `V ⊠ Hom(W, |Λ|_N)` over `M × N` with `sectionKernelOperator K = A`. -/
theorem LinearMap.existsUnique_sectionKernelOperator_eq
    (A : BundleTest J G W →ₗ[ℝ] BundleDistribution I M F V)
    (hA : ∀ φ, Continuous fun s ↦ A s φ) :
    ∃! K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W),
      sectionKernelOperator K = A := by
  -- The bilinear map `(φ, s) ↦ ⟨A s, φ⟩` is continuous in each variable.
  obtain ⟨K, hK, -⟩ := LinearMap.existsUnique_schwartzKernel_dualDensityProd_of_continuous
    (LinearMap.mk₂ ℝ (fun φ s ↦ A s φ) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    (fun s ↦ map_continuous (A s)) hA
  have hKA : sectionKernelOperator (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _ K) = A :=
    sectionKernelOperator_eq_iff.2 fun φ s ↦ by simp [hK]
  exact ⟨_, hKA, fun K' hK' ↦ sectionKernelOperator_injective (hK'.trans hKA.symm)⟩

/-- **The operators with a Schwartz kernel** are exactly the linear maps from the tests of `W` to
the distributional sections of `V` that are continuous for the weak topology of distributional
sections. -/
theorem LinearMap.exists_sectionKernelOperator_eq_iff
    (A : BundleTest J G W →ₗ[ℝ] BundleDistribution I M F V) :
    (∃ K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W),
      sectionKernelOperator K = A) ↔
      ∀ φ, Continuous fun s ↦ A s φ := by
  refine ⟨?_, fun hA ↦ (A.existsUnique_sectionKernelOperator_eq hA).exists⟩
  rintro ⟨K, rfl⟩ φ
  exact continuous_sectionKernelOperator_apply K φ

/-- **The Schwartz kernel theorem for distributional sections, continuous operator form.** Every
continuous linear map `A` from the tests of `W` to the distributional sections of `V`, for the
topology of compact convergence on distributional sections, is the operator with exactly one
Schwartz kernel. -/
theorem ContinuousLinearMap.existsUnique_sectionKernelOperator_eq
    (A : BundleTest J G W →L[ℝ] BundleDistribution I M F V) :
    ∃! K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W),
      sectionKernelOperator K = (A : BundleTest J G W →ₗ[ℝ] BundleDistribution I M F V) :=
  LinearMap.existsUnique_sectionKernelOperator_eq _
    fun φ ↦ (ContinuousEvalConst.continuous_eval_const φ).comp A.continuous

namespace TauCeti.BundleDistribution

/-- **The Schwartz kernel theorem for distributional sections, as a correspondence.** The
distributional sections `K` of `V ⊠ Hom(W, |Λ|_N)` over `M × N` correspond to the continuous linear
maps `A` from the tests of `W` to the distributional sections of `V`, for the topology of compact
convergence on distributional sections, by `⟨A s, φ⟩ = K (φ ⊗ s)`. Every kernel defines a
continuous operator (`TauCeti.BundleDistribution.continuous_sectionKernelOperator`), every
continuous operator has a kernel (`ContinuousLinearMap.existsUnique_sectionKernelOperator_eq`), and
the kernel is determined by the operator
(`TauCeti.BundleDistribution.sectionKernelOperator_injective`). The inverse sends `A` to its
Schwartz kernel, characterized by
`TauCeti.BundleDistribution.sectionKernelOperatorEquiv_symm_apply_dualDensityProd`. -/
def sectionKernelOperatorEquiv :
    BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W) ≃ₗ[ℝ]
      (BundleTest J G W →L[ℝ] BundleDistribution I M F V) :=
  LinearEquiv.ofBijective sectionKernelOperatorCLM
    ⟨sectionKernelOperatorCLM_injective, fun A ↦
      A.existsUnique_sectionKernelOperator_eq.exists.imp fun _ hK ↦
        ContinuousLinearMap.coe_injective ((coe_sectionKernelOperatorCLM _).trans hK)⟩

/-- The correspondence sends a kernel `K` to its continuous operator. -/
@[simp]
theorem sectionKernelOperatorEquiv_apply
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    sectionKernelOperatorEquiv (I := I) (J := J) (F := F) (V := V) (G := G) (W := W) K =
      sectionKernelOperatorCLM (I := I) (J := J) (F := F) (V := V) (G := G) (W := W) K :=
  (rfl)

/-- The kernel of a continuous linear map `A` from the tests of `W` to the distributional sections
of `V` takes the value `⟨A s, φ⟩` at the product `φ ⊗ s`. -/
@[simp]
theorem sectionKernelOperatorEquiv_symm_apply_dualDensityProd
    (A : BundleTest J G W →L[ℝ] BundleDistribution I M F V) (φ : DualDensityTest I M F V)
    (s : BundleTest J G W) :
    (sectionKernelOperatorEquiv (I := I) (J := J) (F := F) (V := V) (G := G) (W := W)).symm A
      (φ.dualDensityProd s) = A s φ := by
  rw [← sectionKernelOperatorCLM_apply, ← sectionKernelOperatorEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- The kernel of `A` is the distributional section `K` whose operator is `A`. -/
theorem sectionKernelOperatorEquiv_symm_eq_iff
    (A : BundleTest J G W →L[ℝ] BundleDistribution I M F V)
    (K : BundleDistribution (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    (sectionKernelOperatorEquiv (I := I) (J := J) (F := F) (V := V) (G := G) (W := W)).symm A =
      K ↔
      sectionKernelOperator K = (A : BundleTest J G W →ₗ[ℝ] BundleDistribution I M F V) := by
  rw [LinearEquiv.symm_apply_eq, sectionKernelOperatorEquiv_apply, eq_comm,
    ← ContinuousLinearMap.coe_injective.eq_iff, coe_sectionKernelOperatorCLM]

end TauCeti.BundleDistribution

/-- **Pairing with the kernel recovers the operator.** For a continuous linear operator `A` between
bundle tests, the operator with Schwartz kernel `K_A`
(`ContinuousLinearMap.sectionSchwartzKernelDistribution`) sends a test `s` to the distributional
section of `A s`. -/
@[simp]
theorem ContinuousLinearMap.sectionKernelOperator_sectionSchwartzKernelDistribution_apply
    [MeasurableSpace E] [BorelSpace E] (A : BundleTest J G W →L[ℝ] BundleTest I F V)
    (s : BundleTest J G W) :
    sectionKernelOperator A.sectionSchwartzKernelDistribution s =
      BundleDistribution.ofSection I F (⇑(A s)) := by
  ext φ
  simp
