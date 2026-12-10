/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Density.DualExternalTensor
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Map.CompactSupport
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Operator

/-!
# The Schwartz kernel theorem for distributional sections

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models, and let `V → M` and `W → N` be finite-rank smooth real vector bundles. The distributional
sections of `V` (`TauCeti.BundleDistribution`) are the functionals on the tests of the dual
densities `Hom(V, |Λ|_M)`. **The Schwartz kernel theorem** in the form of Hörmander, §6.3, says
that every continuous linear operator `A` from the tests of `W` to the distributional sections of
`V` has a unique kernel, a distributional section `K` of the bundle

`V ⊠ Hom(W, |Λ|_N) = V ⊠ (W* ⊗ |Λ|_N)`

over `M × N` (`TauCeti.DensityBundle.KernelCoeff`), such that

`K (φ ⊗ s) = A s φ`

for all dual-density tests `φ` of `V` and tests `s` of `W`
(`ContinuousLinearMap.existsUnique_schwartzKernel_dualDensityProd`). Here `φ ⊗ s` is the test
`(x, y) ↦ (v ⊗ ℓ ↦ φ x v ⊗ ℓ (s y))` of the `V ⊠ Hom(W, |Λ|_N)`-dual densities
(`TauCeti.BundleTest.dualDensityProd`), whose value at `v ⊗ ℓ` is the product of the density
`φ x v` on `M` and the density `ℓ (s y)` on `N`, a density on `M × N`
(`TauCeti.BundleTest.dualDensityProd_apply_tmul`). The only density line in the coefficient
bundle of the kernel is `|Λ|_N`, of the source manifold: `Hom(W, |Λ|_N)` turns a value of a section
of `W` into a density on `N`, which can be integrated over `N`. The factor `V` carries no density
line, since a distributional section of `V` already pairs with the `V`-dual densities on `M`.

The theorem is the kernel theorem with coefficients in vector bundles
(`ContinuousLinearMap.existsUnique_schwartzKernel_externalTensor`), whose kernel is a functional
on the tests of `Hom(V, |Λ|_M) ⊠ W`, transported along the isomorphism of topological vector
spaces between these tests and those of `Hom(V ⊠ Hom(W, |Λ|_N), |Λ|_{M × N})`
(`TauCeti.BundleTest.dualDensityExternalTensorEquiv`). That isomorphism is the native transport
of bundle tests (`TauCeti.BundleTest.mapCLE`) along the smooth bundle isomorphism
`TauCeti.DensityBundle.dualExternalTensorEquiv`, which is constant in the preferred frames.

A continuous linear map `A` from the tests of `W` to the tests of `V` sends each test to a
distributional section of `V`, so it has a kernel of this kind: the distributional section
`K_A` of `V ⊠ Hom(W, |Λ|_N)` with `K_A (φ ⊗ t) = ∫ φ (A t)`
(`ContinuousLinearMap.sectionSchwartzKernelDistribution`). It is the Schwartz kernel
`ContinuousLinearMap.sectionSchwartzKernel` of `A` on the tests of `Hom(V, |Λ|_M) ⊠ W`, read
through `TauCeti.BundleTest.dualDensityExternalTensorEquiv`. That isomorphism of test spaces acts
fibrewise by linear equivalences, so it preserves supports
(`TauCeti.BundleTest.tsupport_dualDensityExternalTensorEquiv_symm`), and the two kernels have the
same support (`ContinuousLinearMap.dsupport_sectionSchwartzKernelDistribution`).

## Main declarations

* `TauCeti.BundleTest.dualDensityExternalTensorEquiv`: the tests of `Hom(V, |Λ|_M) ⊠ W` and of
  `Hom(V ⊠ Hom(W, |Λ|_N), |Λ|_{M × N})` are isomorphic topological vector spaces.
* `TauCeti.BundleTest.dualDensityProd`: the product `φ ⊗ s` of a dual-density test of `V` and a
  test of `W`, bilinear (`TauCeti.BundleTest.dualDensityProdₗ`).
* `TauCeti.BundleTest.dualDensityProdRightCLM`, `TauCeti.BundleTest.dualDensityProdLeftCLM`: the
  product is continuous in each factor, and `TauCeti.BundleTest.tsupport_dualDensityProd_subset`:
  it is supported in the product of the supports. Multiplying it by `(x, y) ↦ f x * g y`
  multiplies `φ` by `f` and `s` by `g` (`TauCeti.BundleTest.smulLeftCLM_mulProd_dualDensityProd`).
* `TauCeti.BundleTest.ext_dualDensityProd`: distributional sections of `V ⊠ Hom(W, |Λ|_N)` are
  determined by their values on these products.
* `LinearMap.existsUnique_schwartzKernel_dualDensityProd_of_continuous`,
  `ContinuousLinearMap.existsUnique_schwartzKernel_dualDensityProd`: the Schwartz kernel
  theorem for operators from tests of `W` to distributional sections of `V`.
* `ContinuousLinearMap.sectionSchwartzKernelDistribution`: the kernel of an operator between bundle
  tests as a distributional section of `V ⊠ Hom(W, |Λ|_N)`, with its values
  `ContinuousLinearMap.sectionSchwartzKernelDistribution_dualDensityProd` on products, which
  determine it (`ContinuousLinearMap.eq_sectionSchwartzKernelDistribution_iff`), and its support
  `ContinuousLinearMap.dsupport_sectionSchwartzKernelDistribution`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.2.1 (the Schwartz kernel theorem) and §6.3 (distributions with values
  in vector bundles, and the kernels of operators between their sections).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff TensorProduct CompactConvergenceCLM

namespace TauCeti.BundleTest

open DensityBundle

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
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]

local notation "PS" => ProjectiveTensor ℝ (F →L[ℝ] ℝ) G
local notation "PK" => ProjectiveTensor ℝ F (G →L[ℝ] ℝ)
local notation "SrcB" => ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W
local notation "TgtB" =>
  fun q : M × N ↦ KernelCoeff J V W q →L[ℝ] DensityBundle (I.prod J) (M × N) q

variable (I J F V G W) in
/-- **Kernel tests.** The tests of `Hom(V, |Λ|_M) ⊠ W` over `M × N`, on which the kernels of
operators from the tests of `W` to the distributional sections of `V` act, are the tests of the
`V ⊠ Hom(W, |Λ|_N)`-dual densities, as topological vector spaces: a test `s` goes to
`p ↦ dualExternalTensorEquiv p (s p)`, which sends `φ ⊗ w` to `v ⊗ ℓ ↦ φ v ⊗ ℓ w`. In the preferred
frames this is a constant map, so the transport of tests along it is continuous in both
directions. -/
def dualDensityExternalTensorEquiv :
    BundleTest (I.prod J) PS SrcB ≃L[ℝ] DualDensityTest (I.prod J) (M × N) PK (KernelCoeff J V W) :=
  BundleTest.mapCLE (I := I.prod J)
    (fun a ↦ trivializationAt PS SrcB a) (fun a ↦ trivializationAt (PK →L[ℝ] ℝ) TgtB a)
    (fun a ↦ ⟨(trivializationAt PS SrcB a).baseSet ∩ (trivializationAt (PK →L[ℝ] ℝ) TgtB a).baseSet,
      (trivializationAt PS SrcB a).open_baseSet.inter
        (trivializationAt (PK →L[ℝ] ℝ) TgtB a).open_baseSet⟩)
    (fun _ ↦ Set.inter_subset_left) (fun _ ↦ Set.inter_subset_right)
    (fun p ↦ ⟨p, mem_baseSet_trivializationAt _ _ p, mem_baseSet_trivializationAt _ _ p⟩)
    (fun p ↦ dualExternalTensorEquiv I J F V G W p) contMDiff_dualExternalTensorEquiv
    contMDiff_dualExternalTensorEquiv_symm
    (fun _ ↦ ContMDiffMap.const (prodFrameConstant E E' •
      (ProjectiveTensor.dualTensorEquivDualTensorDual ℝ F G : PS →L[ℝ] (PK →L[ℝ] ℝ))))
    (fun _ ↦ ContMDiffMap.const ((prodFrameConstant E E')⁻¹ •
      ((ProjectiveTensor.dualTensorEquivDualTensorDual ℝ F G).symm : (PK →L[ℝ] ℝ) →L[ℝ] PS)))
    -- The frame coordinates are the readings in the preferred trivializations at `a`.
    (fun _ s x ↦ by
      simp only [Trivialization.frameCoordinates_apply, ContMDiffSection.mapEquiv_apply]
      exact dualExternalTensorEquiv_inFrame x.property _)
    (fun _ s x ↦ by
      simp only [Trivialization.frameCoordinates_apply, ContMDiffSection.mapEquiv_symm,
        ContMDiffSection.mapEquiv_apply]
      exact dualExternalTensorEquiv_symm_inFrame x.property _)

/-- A kernel test goes to the dual-density test of its values. -/
@[simp]
theorem dualDensityExternalTensorEquiv_apply (s : BundleTest (I.prod J) PS SrcB) (p : M × N) :
    dualDensityExternalTensorEquiv I J F V G W s p = dualExternalTensorEquiv I J F V G W p (s p) :=
  BundleTest.mapCLE_apply ..

/-- A dual-density test of `V ⊠ Hom(W, |Λ|_N)` goes back to the kernel test of its values. -/
@[simp]
theorem dualDensityExternalTensorEquiv_symm_apply
    (s : DualDensityTest (I.prod J) (M × N) PK (KernelCoeff J V W)) (p : M × N) :
    (dualDensityExternalTensorEquiv I J F V G W).symm s p =
      (dualExternalTensorEquiv I J F V G W p).symm (s p) :=
  BundleTest.mapCLE_symm_apply ..

/-- The identification of kernel tests preserves closed supports. -/
theorem tsupport_dualDensityExternalTensorEquiv_symm
    (s : DualDensityTest (I.prod J) (M × N) PK (KernelCoeff J V W)) :
    closure {p | (dualDensityExternalTensorEquiv I J F V G W).symm s p ≠ 0} =
      closure {p | s p ≠ 0} := by
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, dualDensityExternalTensorEquiv_symm_apply,
    LinearEquiv.map_ne_zero_iff]

variable [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]

/-- The **product** `φ ⊗ s` of a dual-density test `φ` of `V` and a test `s` of `W`: the test
`(x, y) ↦ (v ⊗ ℓ ↦ φ x v ⊗ ℓ (s y))` of the `V ⊠ Hom(W, |Λ|_N)`-dual densities over `M × N`, where
`φ x v ⊗ ℓ (s y)` is the product of the densities `φ x v` on `M` and `ℓ (s y)` on `N`. It is the
image of the external tensor product `φ ⊠ s` under
`TauCeti.BundleTest.dualDensityExternalTensorEquiv`. -/
def dualDensityProd (φ : DualDensityTest I M F V) (s : BundleTest J G W) :
    DualDensityTest (I.prod J) (M × N) PK (KernelCoeff J V W) :=
  dualDensityExternalTensorEquiv I J F V G W (φ.externalTensor s)

/-- The product `φ ⊗ s` sends `v ⊗ ℓ` at `p` to the product of the densities `φ p.1 v` and
`ℓ (s p.2)`. -/
@[simp]
theorem dualDensityProd_apply_tmul (φ : DualDensityTest I M F V) (s : BundleTest J G W)
    (p : M × N) (v : V p.1) (ℓ : W p.2 →L[ℝ] DensityBundle J N p.2) :
    φ.dualDensityProd s p (v ⊗ₜ[ℝ] ℓ : KernelCoeff J V W p) =
      externalTensorEquiv p (φ p.1 v ⊗ₜ[ℝ] ℓ (s p.2)) := by
  rw [dualDensityProd, dualDensityExternalTensorEquiv_apply, externalTensor_apply,
    dualExternalTensorEquiv_tmul_tmul]

/-- The identification of kernel tests sends `φ ⊠ s` to the product `φ ⊗ s`. -/
@[simp]
theorem dualDensityExternalTensorEquiv_externalTensor (φ : DualDensityTest I M F V)
    (s : BundleTest J G W) :
    dualDensityExternalTensorEquiv I J F V G W (φ.externalTensor s) = φ.dualDensityProd s :=
  (rfl)

/-- The inverse identification of kernel tests sends the product `φ ⊗ s` to `φ ⊠ s`. -/
@[simp]
theorem dualDensityExternalTensorEquiv_symm_dualDensityProd (φ : DualDensityTest I M F V)
    (s : BundleTest J G W) :
    (dualDensityExternalTensorEquiv I J F V G W).symm (φ.dualDensityProd s) =
      φ.externalTensor s := by
  rw [ContinuousLinearEquiv.symm_apply_eq, dualDensityExternalTensorEquiv_externalTensor]

variable (I J F V G W) in
/-- The product of a dual-density test and a test, as a bilinear map: the bilinear external tensor
product `TauCeti.BundleTest.externalTensorₗ` followed by
`TauCeti.BundleTest.dualDensityExternalTensorEquiv`. -/
def dualDensityProdₗ :
    DualDensityTest I M F V →ₗ[ℝ] BundleTest J G W →ₗ[ℝ]
      DualDensityTest (I.prod J) (M × N) PK (KernelCoeff J V W) :=
  externalTensorₗ.compr₂ (dualDensityExternalTensorEquiv I J F V G W).toLinearMap

@[simp]
theorem dualDensityProdₗ_apply (φ : DualDensityTest I M F V) (s : BundleTest J G W) :
    dualDensityProdₗ I J F V G W φ s = φ.dualDensityProd s := by
  rw [dualDensityProdₗ, LinearMap.compr₂_apply, externalTensorₗ_apply, LinearEquiv.coe_toLinearMap,
    ContinuousLinearEquiv.coe_toLinearEquiv, dualDensityExternalTensorEquiv_externalTensor]

/-- The product with the zero dual-density test on the left vanishes. -/
@[simp]
theorem zero_dualDensityProd (s : BundleTest J G W) :
    (0 : DualDensityTest I M F V).dualDensityProd s = 0 := by
  rw [← dualDensityProdₗ_apply, LinearMap.map_zero₂]

/-- The product with the zero test on the right vanishes. -/
@[simp]
theorem dualDensityProd_zero (φ : DualDensityTest I M F V) :
    φ.dualDensityProd (0 : BundleTest J G W) = 0 := by
  rw [← dualDensityProdₗ_apply, map_zero]

/-- The product `φ ⊗ s` is additive in `φ`. -/
theorem add_dualDensityProd (φ φ' : DualDensityTest I M F V) (s : BundleTest J G W) :
    (φ + φ').dualDensityProd s = φ.dualDensityProd s + φ'.dualDensityProd s := by
  simp only [← dualDensityProdₗ_apply, LinearMap.map_add₂]

/-- The product `φ ⊗ s` is additive in `s`. -/
theorem dualDensityProd_add (φ : DualDensityTest I M F V) (s s' : BundleTest J G W) :
    φ.dualDensityProd (s + s') = φ.dualDensityProd s + φ.dualDensityProd s' := by
  simp only [← dualDensityProdₗ_apply, map_add]

/-- The product `φ ⊗ s` is homogeneous in `φ`. -/
theorem smul_dualDensityProd (a : ℝ) (φ : DualDensityTest I M F V) (s : BundleTest J G W) :
    (a • φ).dualDensityProd s = a • φ.dualDensityProd s := by
  simp only [← dualDensityProdₗ_apply, LinearMap.map_smul₂]

/-- The product `φ ⊗ s` is homogeneous in `s`. -/
theorem dualDensityProd_smul (a : ℝ) (φ : DualDensityTest I M F V) (s : BundleTest J G W) :
    φ.dualDensityProd (a • s) = a • φ.dualDensityProd s := by
  simp only [← dualDensityProdₗ_apply, map_smul]

/-- The product `φ ⊗ s` of a dual-density test `φ` of `V` and a fixed test `s` of `W`
(`TauCeti.BundleTest.dualDensityProd`), as a continuous linear map in `φ`. -/
def dualDensityProdRightCLM (s : BundleTest J G W) :
    DualDensityTest I M F V →L[ℝ] DualDensityTest (I.prod J) (M × N) PK (KernelCoeff J V W) :=
  (dualDensityExternalTensorEquiv I J F V G W).toContinuousLinearMap ∘L externalTensorRightCLM s

@[simp]
theorem dualDensityProdRightCLM_apply (s : BundleTest J G W) (φ : DualDensityTest I M F V) :
    dualDensityProdRightCLM s φ = φ.dualDensityProd s := by
  simp [dualDensityProdRightCLM, externalTensorRightCLM_apply]

/-- The product `φ ⊗ s` of a fixed dual-density test `φ` of `V` and a test `s` of `W`
(`TauCeti.BundleTest.dualDensityProd`), as a continuous linear map in `s`. -/
def dualDensityProdLeftCLM (φ : DualDensityTest I M F V) :
    BundleTest J G W →L[ℝ] DualDensityTest (I.prod J) (M × N) PK (KernelCoeff J V W) :=
  (dualDensityExternalTensorEquiv I J F V G W).toContinuousLinearMap ∘L externalTensorLeftCLM φ

@[simp]
theorem dualDensityProdLeftCLM_apply (φ : DualDensityTest I M F V) (s : BundleTest J G W) :
    dualDensityProdLeftCLM φ s = φ.dualDensityProd s := by
  simp [dualDensityProdLeftCLM, externalTensorLeftCLM_apply]

/-- The product `φ ⊗ s` is supported in the product of the supports of `φ` and `s`. -/
theorem tsupport_dualDensityProd_subset (φ : DualDensityTest I M F V) (s : BundleTest J G W) :
    closure {p | φ.dualDensityProd s p ≠ 0} ⊆
      closure {x | φ x ≠ 0} ×ˢ closure {y | s y ≠ 0} := by
  rw [← tsupport_dualDensityExternalTensorEquiv_symm,
    dualDensityExternalTensorEquiv_symm_dualDensityProd]
  exact tsupport_externalTensor_subset φ s

/-- Multiplying the product `φ ⊗ s` of a dual-density test of `V` and a test of `W` by
`(x, y) ↦ f x * g y` multiplies `φ` by `f` and `s` by `g`. -/
theorem smulLeftCLM_mulProd_dualDensityProd (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯)
    (φ : DualDensityTest I M F V) (s : BundleTest J G W) :
    smulLeftCLM (f.mulProd g) (φ.dualDensityProd s) =
      (smulLeftCLM f φ).dualDensityProd (smulLeftCLM g s) := by
  rw [← dualDensityExternalTensorEquiv_externalTensor,
    ← dualDensityExternalTensorEquiv_externalTensor, ← smulLeftCLM_mulProd_externalTensor]
  refine BundleTest.ext fun p ↦ ?_
  rw [smulLeftCLM_apply, dualDensityExternalTensorEquiv_apply,
    dualDensityExternalTensorEquiv_apply, smulLeftCLM_apply, map_smul]

variable [I.Boundaryless] [SigmaCompactSpace M] [T2Space M] [J.Boundaryless]
  [SigmaCompactSpace N] [T2Space N]

/-- **Distributional sections of `V ⊠ Hom(W, |Λ|_N)` are determined by their values on products.**
Two continuous linear maps on the tests of the `V ⊠ Hom(W, |Λ|_N)`-dual densities agree once they
agree on every product `φ ⊗ s` of a dual-density test `φ` of `V` and a test `s` of `W`. -/
theorem ext_dualDensityProd {A : Type*} [AddCommGroup A] [Module ℝ A] [TopologicalSpace A]
    [T2Space A] {K K' : DualDensityTest (I.prod J) (M × N) PK (KernelCoeff J V W) →L[ℝ] A}
    (h : ∀ (φ : DualDensityTest I M F V) (s : BundleTest J G W),
      K (φ.dualDensityProd s) = K' (φ.dualDensityProd s)) : K = K' := by
  have : K.comp (dualDensityExternalTensorEquiv I J F V G W).toContinuousLinearMap =
      K'.comp (dualDensityExternalTensorEquiv I J F V G W).toContinuousLinearMap :=
    ext_externalTensor fun φ s ↦ h φ s
  ext t
  simpa using DFunLike.congr_fun this ((dualDensityExternalTensorEquiv I J F V G W).symm t)

end TauCeti.BundleTest

open TauCeti TauCeti.BundleTest TauCeti.DensityBundle

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W J]
  {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

/-- **The Schwartz kernel theorem for distributional sections, bilinear form.** Let `B` be a real
bilinear map on the dual-density tests of `V` and the tests of `W`, with values in a real Banach
space `A`, which is continuous in each variable. Then there is a unique continuous linear map `K`
on the tests of the `V ⊠ Hom(W, |Λ|_N)`-dual densities over `M × N`, the kernel of `B`, with
`K (φ ⊗ s) = B φ s` for all dual-density tests `φ` of `V` and tests `s` of `W`. -/
theorem LinearMap.existsUnique_schwartzKernel_dualDensityProd_of_continuous
    (B : DualDensityTest I M F V →ₗ[ℝ] BundleTest J G W →ₗ[ℝ] A)
    (h₁ : ∀ s, Continuous fun φ ↦ B φ s) (h₂ : ∀ φ, Continuous (B φ)) :
    ∃! K : DualDensityTest (I.prod J) (M × N) (ProjectiveTensor ℝ F (G →L[ℝ] ℝ))
        (KernelCoeff J V W) →L[ℝ] A,
      ∀ φ s, K (φ.dualDensityProd s) = B φ s := by
  -- Transport the kernel on the tests of `Hom(V, |Λ|_M) ⊠ W` to the dual-density tests.
  obtain ⟨K, hK, -⟩ := LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous B h₁ h₂
  refine ⟨K.comp (dualDensityExternalTensorEquiv I J F V G W).symm.toContinuousLinearMap,
    fun φ s ↦ ?_,
    fun K' hK' ↦ ext_dualDensityProd fun φ s ↦ (hK' φ s).trans ?_⟩
  · simp [hK]
  · simp [hK]

/-- **The Schwartz kernel theorem for distributional sections.** Every continuous linear operator
`A` from the tests of `W` to the distributional sections of `V`, with the topology of compact
convergence, has a unique kernel: a distributional section `K` of `V ⊠ Hom(W, |Λ|_N)` over
`M × N` with `K (φ ⊗ s) = A s φ` for all dual-density tests `φ` of `V` and tests `s` of `W`. -/
theorem ContinuousLinearMap.existsUnique_schwartzKernel_dualDensityProd
    (A : BundleTest J G W →L[ℝ] BundleDistribution I M F V) :
    ∃! K : BundleDistribution (I.prod J) (M × N) (ProjectiveTensor ℝ F (G →L[ℝ] ℝ))
        (KernelCoeff J V W),
      ∀ φ s, K (φ.dualDensityProd s) = A s φ := by
  obtain ⟨K, hK, hK'⟩ := LinearMap.existsUnique_schwartzKernel_dualDensityProd_of_continuous
    (LinearMap.mk₂ ℝ (fun φ s ↦ A s φ) (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp))
    (fun s ↦ map_continuous (A s))
    (fun φ ↦ (ContinuousEvalConst.continuous_eval_const φ).comp A.continuous)
  exact ⟨ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _ K, hK, fun K' h ↦
    (ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm.injective
      (hK' ((ContinuousLinearMap.toUniformConvergenceCLM _ ℝ _).symm K') h)⟩

/-! ### The kernel of an operator between bundle tests -/

namespace ContinuousLinearMap

variable [MeasurableSpace E] [BorelSpace E]

/-- The **Schwartz kernel** of a continuous linear map `A` from the bundle tests of `W` over `N` to
the bundle tests of `V` over `M`, as a distributional section of `V ⊠ Hom(W, |Λ|_N)` over `M × N`:
the distributional section taking the value `∫ φ (A t)` on every product `φ ⊗ t`
(`ContinuousLinearMap.sectionSchwartzKernelDistribution_dualDensityProd`). It is the Schwartz
kernel `ContinuousLinearMap.sectionSchwartzKernel` of `A`, a functional on the tests of
`Hom(V, |Λ|_M) ⊠ W`, read on the isomorphic tests of the `V ⊠ Hom(W, |Λ|_N)`-dual densities
(`TauCeti.BundleTest.dualDensityExternalTensorEquiv`). -/
def sectionSchwartzKernelDistribution (A : BundleTest J G W →L[ℝ] BundleTest I F V) :
    BundleDistribution (I.prod J) (M × N) (ProjectiveTensor ℝ F (G →L[ℝ] ℝ)) (KernelCoeff J V W) :=
  toUniformConvergenceCLM _ ℝ _ <| A.sectionSchwartzKernel.comp
    (dualDensityExternalTensorEquiv I J F V G W).symm.toContinuousLinearMap

/-- The kernel of `A` as a distributional section is its Schwartz kernel on the tests of
`Hom(V, |Λ|_M) ⊠ W`, read through `TauCeti.BundleTest.dualDensityExternalTensorEquiv`. -/
theorem sectionSchwartzKernelDistribution_apply (A : BundleTest J G W →L[ℝ] BundleTest I F V)
    (s : DualDensityTest (I.prod J) (M × N) (ProjectiveTensor ℝ F (G →L[ℝ] ℝ))
      (KernelCoeff J V W)) :
    A.sectionSchwartzKernelDistribution s =
      A.sectionSchwartzKernel ((dualDensityExternalTensorEquiv I J F V G W).symm s) :=
  (rfl)

/-- The defining property of the kernel of `A` as a distributional section: on the product
`φ ⊗ t` it is the distributional section `A t` evaluated on `φ`. -/
@[simp]
theorem sectionSchwartzKernelDistribution_dualDensityProd
    (A : BundleTest J G W →L[ℝ] BundleTest I F V) (φ : DualDensityTest I M F V)
    (t : BundleTest J G W) :
    A.sectionSchwartzKernelDistribution (φ.dualDensityProd t) =
      BundleDistribution.ofSection I F (⇑(A t)) φ := by
  rw [sectionSchwartzKernelDistribution_apply, dualDensityExternalTensorEquiv_symm_dualDensityProd,
    sectionSchwartzKernel_externalTensor]

/-- A distributional section of `V ⊠ Hom(W, |Λ|_N)` is the kernel of `A` exactly when it takes the
value `∫ φ (A t)` on every product `φ ⊗ t`. -/
theorem eq_sectionSchwartzKernelDistribution_iff {A : BundleTest J G W →L[ℝ] BundleTest I F V}
    {K : BundleDistribution (I.prod J) (M × N) (ProjectiveTensor ℝ F (G →L[ℝ] ℝ))
      (KernelCoeff J V W)} :
    K = A.sectionSchwartzKernelDistribution ↔
      ∀ φ t, K (φ.dualDensityProd t) = BundleDistribution.ofSection I F (⇑(A t)) φ := by
  refine ⟨fun h ↦ h ▸ sectionSchwartzKernelDistribution_dualDensityProd A, fun h ↦ ?_⟩
  refine (toUniformConvergenceCLM _ ℝ _).symm.injective (ext_dualDensityProd fun φ t ↦ ?_)
  simp [h]

/-- The kernel as a distributional section is additive in the operator. -/
theorem sectionSchwartzKernelDistribution_add (A B : BundleTest J G W →L[ℝ] BundleTest I F V) :
    (A + B).sectionSchwartzKernelDistribution =
      A.sectionSchwartzKernelDistribution + B.sectionSchwartzKernelDistribution :=
  (eq_sectionSchwartzKernelDistribution_iff.2 fun _ _ ↦ by simp).symm

/-- The kernel as a distributional section is homogeneous in the operator. -/
theorem sectionSchwartzKernelDistribution_smul (c : ℝ)
    (A : BundleTest J G W →L[ℝ] BundleTest I F V) :
    (c • A).sectionSchwartzKernelDistribution = c • A.sectionSchwartzKernelDistribution :=
  (eq_sectionSchwartzKernelDistribution_iff.2 fun _ _ ↦ by simp).symm

/-- The kernel of the zero operator is zero. -/
@[simp]
theorem sectionSchwartzKernelDistribution_zero :
    (0 : BundleTest J G W →L[ℝ] BundleTest I F V).sectionSchwartzKernelDistribution = 0 := by
  simpa using sectionSchwartzKernelDistribution_smul 0 (0 : BundleTest J G W →L[ℝ] BundleTest I F V)

/-- The support of the kernel of `A` as a distributional section is the support of its Schwartz
kernel on the tests of `Hom(V, |Λ|_M) ⊠ W`: the identification of the two spaces of kernel tests
preserves supports. -/
@[simp]
theorem dsupport_sectionSchwartzKernelDistribution
    (A : BundleTest J G W →L[ℝ] BundleTest I F V) :
    dsupport A.sectionSchwartzKernelDistribution = dsupport A.sectionSchwartzKernel := by
  have : ⇑A.sectionSchwartzKernelDistribution =
      A.sectionSchwartzKernel ∘ (dualDensityExternalTensorEquiv I J F V G W).symm :=
    funext (sectionSchwartzKernelDistribution_apply A)
  rw [this]
  exact dsupport_comp_of_surjective (dualDensityExternalTensorEquiv I J F V G W).symm.surjective
    tsupport_dualDensityExternalTensorEquiv_symm

end ContinuousLinearMap
