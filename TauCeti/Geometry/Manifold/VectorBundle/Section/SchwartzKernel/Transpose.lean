/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Pushforward
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel

/-!
# Transposes and supports of Schwartz kernels on manifolds

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models. By the Schwartz kernel theorem
(`LinearMap.existsUnique_schwartzKernel_tensor_of_continuous`) a separately continuous bilinear map
`B` on the scalar tests on `M` and `N` has a unique kernel, a continuous linear map `K` on the
scalar tests on `M × N` with `K (φ ⊗ ψ) = B φ ψ`. This file expresses the kernel of the transpose
of `B`, and the supports of the functionals `φ ↦ B φ ψ`, through `K`.

## Transpose

Composition with the swap `(x, y) ↦ (y, x)`, the diffeomorphism `Diffeomorph.prodComm`, sends the
scalar tests on `N × M` to those on `M × N` (`TauCeti.BundleTest.swapCLM`, in
`TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Pushforward`), and it swaps the
factors of a tensor product of tests: `(ψ ⊗ φ) ∘ swap = φ ⊗ ψ`
(`TauCeti.BundleTest.swapCLM_tensor`). So the kernel of the
transpose `B.flip`, a map on the scalar tests on `N × M`, is the kernel of `B` composed with the
swap (`TauCeti.BundleTest.eq_comp_swapCLM_of_tensor`): transposing an operator swaps the
two variables of its kernel. In operator form, if `A` sends scalar tests on `N` to functionals on
the scalar tests on `M`, with kernel `K`, and `Aᵗ φ ψ = A ψ φ` defines its transpose, then the
kernel of `Aᵗ` is `K ∘ swap`.

With coefficients in vector bundles `V → M` and `W → N`, a kernel is a continuous linear map `K`
on the bundle tests of the external tensor product `V ⊠ W` over `M × N`, and its transpose lives on
the bundle tests of `W ⊠ V` over `N × M`. The external tensor product of bundle tests is continuous
in each factor (`TauCeti.BundleTest.externalTensorRightCLM`,
`TauCeti.BundleTest.externalTensorLeftCLM`), so `(t, s) ↦ K (s ⊠ t)` is a separately continuous
bilinear map, and the Schwartz kernel theorem with coefficients in vector bundles gives its kernel,
the **transposed kernel** `Kᵗ` (`TauCeti.BundleTest.transposeKernel`): the unique continuous
linear map with `Kᵗ (t ⊠ s) = K (s ⊠ t)` (`TauCeti.BundleTest.existsUnique_transposeKernel`). If
`K` is the kernel of an operator `A` from the tests of `W` to functionals on the tests of `V`,
`K (s ⊠ t) = A t s`, then `Kᵗ` is the kernel of its transpose `s ↦ (t ↦ A t s)`. Transposing is
linear and involutive (`TauCeti.BundleTest.transposeKernel_transposeKernel`), and it swaps the two
variables of the support: `supp Kᵗ = {(y, x) | (x, y) ∈ supp K}`
(`TauCeti.BundleTest.dsupport_transposeKernel`). For the support, `K` vanishing on a product
`U₁ × U₂` means that `K` composed with multiplication by `(x, y) ↦ f x * g y` vanishes for cutoffs
`f` supported in `U₁` and `g` in `U₂`, and transposing this composite multiplies the tests of `Kᵗ`
by `(y, x) ↦ g y * f x` (`TauCeti.BundleTest.transposeKernel_comp_smulLeftCLM_mulProd`).

## Supports

The operator `ψ ↦ (φ ↦ K (φ ⊗ ψ))` defined by a kernel `K` spreads the support of a test `ψ` along
the support of `K`: the support of `φ ↦ K (φ ⊗ ψ)` lies in the set of points `x` such that
`(x, y) ∈ supp K` for some `y ∈ supp ψ`
(`TauCeti.BundleTest.dsupport_subset_image_fst_of_forall_eq_tensor`). Indeed, by the tube lemma, a
point `x` outside that set has a neighbourhood `U` with `U × supp ψ` disjoint from `supp K`, and for
`φ` supported in `U` the test `φ ⊗ ψ` is supported in `U × supp ψ`. In particular, if the support
of `K` meets every `M × L`, for `L ⊆ N` compact, in a compact set, then every test is sent to a
functional with compact support (`TauCeti.BundleTest.isCompact_dsupport_of_forall_eq_tensor_left`).
The same holds in the second variable, through the transpose, whose kernel is supported in the
swapped support of `K` (`TauCeti.BundleTest.dsupport_comp_swapCLM_subset`): if the support of `K`
meets every `L × N`, for `L ⊆ M` compact, in a compact set, then `ψ ↦ K (φ ⊗ ψ)` has compact support
(`TauCeti.BundleTest.isCompact_dsupport_of_forall_eq_tensor_right`). Together these are the two
halves of the proper-support condition on a kernel.

These are the manifold forms of the Euclidean statements for the kernel operators
`Distribution.kernelOperator`: `Distribution.kernelOperator_transportCLM_prodComm` (the transposed
kernel) and `Distribution.dsupport_kernelOperator_subset` (the support of an output).

## Main declarations

* `TauCeti.BundleTest.swapCLM_tensor`: `(ψ ⊗ φ) ∘ swap = φ ⊗ ψ`.
* `TauCeti.BundleTest.eq_comp_swapCLM_of_tensor`: the kernel of the transpose is the
  kernel composed with the swap.
* `TauCeti.BundleTest.transposeKernel`: the transposed kernel `Kᵗ (t ⊠ s) = K (s ⊠ t)` of a kernel
  with coefficients in vector bundles, with `TauCeti.BundleTest.eq_transposeKernel_iff`,
  `TauCeti.BundleTest.transposeKernel_transposeKernel` and its support
  `TauCeti.BundleTest.dsupport_transposeKernel`.
* `TauCeti.BundleTest.dsupport_subset_image_fst_of_forall_eq_tensor`,
  `TauCeti.BundleTest.dsupport_subset_image_snd_of_forall_eq_tensor`: the support of the image of
  a test lies in the image of the support of the kernel over the support of the test.
* `TauCeti.BundleTest.isCompact_dsupport_of_forall_eq_tensor_left`,
  `TauCeti.BundleTest.isCompact_dsupport_of_forall_eq_tensor_right`: a kernel whose support meets
  each `M × L` (each `L × N`) with `L` compact in a compact set sends tests to compactly supported
  maps.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the Schwartz kernel theorem, the kernel of the transpose, the support of
  `K u` in `supp K ∘ supp u`, and properly supported kernels).
-/

public noncomputable section

open Bundle Set Function
open scoped ContDiff Manifold

namespace TauCeti.BundleTest

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N]

/-! ### The transpose of a kernel -/

/-- Swapping a tensor product of scalar tests on `N × M` swaps its factors:
`(ψ ⊗ φ) ∘ swap = φ ⊗ ψ`. -/
@[simp]
theorem swapCLM_tensor (ψ : BundleTest J ℝ (Bundle.Trivial N ℝ))
    (φ : BundleTest I ℝ (Bundle.Trivial M ℝ)) :
    swapCLM (ψ.tensor φ) = φ.tensor ψ :=
  BundleTest.ext fun z ↦ by simp [mul_comm]

/-- **The kernel of the transpose.** If `K` is the kernel of a bilinear map `B` on the scalar tests
on `M` and `N`, `K (φ ⊗ ψ) = B φ ψ`, and `K'` is the kernel of its transpose `B.flip`,
`K' (ψ ⊗ φ) = B φ ψ`, then `K'` is `K` composed with the swap `(y, x) ↦ (x, y)`:
`K' Φ = K (Φ ∘ swap)`. -/
theorem eq_comp_swapCLM_of_tensor [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    [J.Boundaryless] [T2Space N] [SigmaCompactSpace N] {W : Type*} [AddCommGroup W] [Module ℝ W]
    [TopologicalSpace W] [T2Space W]
    {B : BundleTest I ℝ (Bundle.Trivial M ℝ) → BundleTest J ℝ (Bundle.Trivial N ℝ) → W}
    {K : BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ) →L[ℝ] W}
    {K' : BundleTest (J.prod I) ℝ (Bundle.Trivial (N × M) ℝ) →L[ℝ] W}
    (hK : ∀ φ ψ, K (φ.tensor ψ) = B φ ψ) (hK' : ∀ ψ φ, K' (ψ.tensor φ) = B φ ψ) :
    K' = K.comp swapCLM :=
  ext_tensor fun ψ φ ↦ by
    rw [hK', ContinuousLinearMap.comp_apply, swapCLM_tensor, hK]

/-! ### Supports -/

/-- **The support of the image of a test.** Let `K` be a map on the scalar tests on `M × N`
vanishing outside its support (for instance a continuous linear functional), `ψ` a scalar test on
`N`, and `T` the map `φ ↦ K (φ ⊗ ψ)` on the scalar tests on `M`. Then every point of the support of
`T` is the first coordinate of a point of the support of `K` over the support of `ψ`:
`supp T ⊆ {x | ∃ y ∈ supp ψ, (x, y) ∈ supp K}`. -/
theorem dsupport_subset_image_fst_of_forall_eq_tensor [T2Space M] [T2Space N] {W : Type*}
    [AddCommMonoid W] {𝓕 : Type*}
    [FunLike 𝓕 (BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ)) W]
    [AddMonoidHomClass 𝓕 (BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ)) W] {K : 𝓕}
    {ψ : BundleTest J ℝ (Bundle.Trivial N ℝ)} {T : BundleTest I ℝ (Bundle.Trivial M ℝ) → W}
    (hT : ∀ φ, T φ = K (φ.tensor ψ)) :
    dsupport T ⊆ Prod.fst '' (dsupport K ∩ univ ×ˢ closure {y | ψ y ≠ 0}) := by
  intro x hx
  by_contra hxK
  -- By the tube lemma, a neighbourhood `U` of `x` has `U × supp ψ` off the support of `K`.
  obtain ⟨U, V, hU, -, hxU, hψV, hUV⟩ := generalized_tube_lemma isCompact_singleton
    ψ.isCompact_tsupport (isClosed_dsupport K).isOpen_compl fun z hz hzK ↦
      hxK ⟨z, ⟨hzK, mem_univ _, hz.2⟩, (mem_singleton_iff.1 hz.1).symm ▸ rfl⟩
  refine notMem_dsupport_iff.2 ⟨U, hU, hxU (mem_singleton x), isVanishingOn_iff.2 fun φ hφU ↦ ?_⟩
    hx
  rw [hT]
  exact map_eq_zero_of_disjoint_dsupport K (disjoint_compl_left.mono_left
    ((tsupport_tensor_subset φ ψ).trans ((prod_mono hφU hψV).trans hUV)))

/-- **Kernels with proper support over `N` send tests to compactly supported maps.** If the
support of `K` meets `M × L` in a compact set for every compact `L ⊆ N`, then for every scalar test
`ψ` on `N` the map `φ ↦ K (φ ⊗ ψ)` on the scalar tests on `M` has compact support. -/
theorem isCompact_dsupport_of_forall_eq_tensor_left [T2Space M] [T2Space N] {W : Type*}
    [AddCommMonoid W] {𝓕 : Type*}
    [FunLike 𝓕 (BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ)) W]
    [AddMonoidHomClass 𝓕 (BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ)) W] {K : 𝓕}
    (hK : ∀ L : Set N, IsCompact L → IsCompact (dsupport K ∩ univ ×ˢ L))
    {ψ : BundleTest J ℝ (Bundle.Trivial N ℝ)} {T : BundleTest I ℝ (Bundle.Trivial M ℝ) → W}
    (hT : ∀ φ, T φ = K (φ.tensor ψ)) : IsCompact (dsupport T) :=
  ((hK _ ψ.isCompact_tsupport).image continuous_fst).of_isClosed_subset (isClosed_dsupport T)
    (dsupport_subset_image_fst_of_forall_eq_tensor hT)

/-- **The support of the image of a test, second variable.** Let `K` be a map on the scalar tests
on `M × N` vanishing outside its support, `φ` a scalar test on `M`, and `T` the map
`ψ ↦ K (φ ⊗ ψ)` on the scalar tests on `N`. Then every point of the support of `T` is the second
coordinate of a point of the support of `K` over the support of `φ`:
`supp T ⊆ {y | ∃ x ∈ supp φ, (x, y) ∈ supp K}`. -/
theorem dsupport_subset_image_snd_of_forall_eq_tensor [T2Space M] [T2Space N] {W : Type*}
    [AddCommMonoid W] {𝓕 : Type*}
    [FunLike 𝓕 (BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ)) W]
    [AddMonoidHomClass 𝓕 (BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ)) W] {K : 𝓕}
    {φ : BundleTest I ℝ (Bundle.Trivial M ℝ)} {T : BundleTest J ℝ (Bundle.Trivial N ℝ) → W}
    (hT : ∀ ψ, T ψ = K (φ.tensor ψ)) :
    dsupport T ⊆ Prod.snd '' (dsupport K ∩ closure {x | φ x ≠ 0} ×ˢ univ) := by
  -- `T ψ` is the transpose kernel `Φ ↦ K (Φ ∘ swap)` evaluated on `ψ ⊗ φ`.
  let K' := (K : BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ) →+ W).comp
    (swapCLM : BundleTest (J.prod I) ℝ (Bundle.Trivial (N × M) ℝ) →L[ℝ] _).toAddMonoidHom
  have h := dsupport_subset_image_fst_of_forall_eq_tensor (K := K') (ψ := φ) (T := T)
    fun ψ ↦ by simp [K', hT]
  refine h.trans ?_
  rintro y ⟨w, ⟨hwK, -, hwφ⟩, rfl⟩
  exact ⟨w.swap, ⟨dsupport_comp_swapCLM_subset (⇑K) hwK, hwφ, mem_univ _⟩, rfl⟩

/-- **Kernels with proper support over `M` send tests to compactly supported maps.** If the
support of `K` meets `L × N` in a compact set for every compact `L ⊆ M`, then for every scalar test
`φ` on `M` the map `ψ ↦ K (φ ⊗ ψ)` on the scalar tests on `N` has compact support. -/
theorem isCompact_dsupport_of_forall_eq_tensor_right [T2Space M] [T2Space N] {W : Type*}
    [AddCommMonoid W] {𝓕 : Type*}
    [FunLike 𝓕 (BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ)) W]
    [AddMonoidHomClass 𝓕 (BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ)) W] {K : 𝓕}
    (hK : ∀ L : Set M, IsCompact L → IsCompact (dsupport K ∩ L ×ˢ univ))
    {φ : BundleTest I ℝ (Bundle.Trivial M ℝ)} {T : BundleTest J ℝ (Bundle.Trivial N ℝ) → W}
    (hT : ∀ ψ, T ψ = K (φ.tensor ψ)) : IsCompact (dsupport T) :=
  ((hK _ φ.isCompact_tsupport).image continuous_snd).of_isClosed_subset (isClosed_dsupport T)
    (dsupport_subset_image_snd_of_forall_eq_tensor hT)

/-! ### The transpose of a kernel with coefficients in vector bundles -/

section ExternalTensor

open ContMDiffSection

variable [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [J.Boundaryless] [T2Space N]
  [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- **The transposed kernel exists and is unique.** For a continuous linear map `K` on the bundle
tests of `V ⊠ W` over `M × N`, there is exactly one continuous linear map `K'` on the bundle tests
of `W ⊠ V` over `N × M` with `K' (t ⊠ s) = K (s ⊠ t)`: the kernel of the bilinear map
`(t, s) ↦ K (s ⊠ t)`, which is continuous in each variable. -/
theorem existsUnique_transposeKernel
    (K : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G) :
    ∃! K' : BundleTest (J.prod I) (ProjectiveTensor ℝ F' F) (ExternalTensor ℝ W V) →L[ℝ] G,
      ∀ (t : BundleTest J F' W) (s : BundleTest I F V),
        K' (t.externalTensor s) = K (s.externalTensor t) := by
  simpa using LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous
    (externalTensorₗ.flip.compr₂ K.toLinearMap)
    (fun s ↦ (K.comp (externalTensorLeftCLM s)).continuous.congr fun t ↦ by simp)
    (fun t ↦ (K.comp (externalTensorRightCLM t)).continuous.congr fun s ↦ by simp)

/-- The **transposed kernel** of a continuous linear map `K` on the bundle tests of `V ⊠ W` over
`M × N`: the continuous linear map on the bundle tests of `W ⊠ V` over `N × M` with
`K' (t ⊠ s) = K (s ⊠ t)` (`TauCeti.BundleTest.transposeKernel_externalTensor`). If `K` is the
kernel of an operator `A` from the tests of `W` to functionals on the tests of `V`,
`K (s ⊠ t) = A t s`, then the transposed kernel is the kernel of the transpose `s ↦ (t ↦ A t s)`:
transposing an operator swaps the two variables of its kernel. -/
def transposeKernel
    (K : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G) :
    BundleTest (J.prod I) (ProjectiveTensor ℝ F' F) (ExternalTensor ℝ W V) →L[ℝ] G :=
  (existsUnique_transposeKernel K).exists.choose

/-- The transposed kernel on external tensor products: `Kᵗ (t ⊠ s) = K (s ⊠ t)`. -/
@[simp]
theorem transposeKernel_externalTensor
    (K : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G)
    (t : BundleTest J F' W) (s : BundleTest I F V) :
    transposeKernel K (t.externalTensor s) = K (s.externalTensor t) :=
  (existsUnique_transposeKernel K).exists.choose_spec t s

/-- A continuous linear map on the bundle tests of `W ⊠ V` is the transposed kernel of `K` exactly
when it takes the value `K (s ⊠ t)` on every `t ⊠ s`. -/
theorem eq_transposeKernel_iff
    {K : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G}
    {K' : BundleTest (J.prod I) (ProjectiveTensor ℝ F' F) (ExternalTensor ℝ W V) →L[ℝ] G} :
    K' = transposeKernel K ↔ ∀ (t : BundleTest J F' W) (s : BundleTest I F V),
      K' (t.externalTensor s) = K (s.externalTensor t) :=
  ⟨fun h t s ↦ h ▸ transposeKernel_externalTensor K t s,
    fun h ↦ (existsUnique_transposeKernel K).unique h (transposeKernel_externalTensor K)⟩

/-- Transposing a kernel twice gives it back. -/
@[simp]
theorem transposeKernel_transposeKernel
    (K : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G) :
    transposeKernel (transposeKernel K) = K :=
  (eq_transposeKernel_iff.2 fun s t ↦ (transposeKernel_externalTensor _ t s).symm).symm

/-- The transposed kernel of a sum is the sum of the transposed kernels. -/
@[simp]
theorem transposeKernel_add
    (K₁ K₂ : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G) :
    transposeKernel (K₁ + K₂) = transposeKernel K₁ + transposeKernel K₂ :=
  (eq_transposeKernel_iff.2 fun t s ↦ by simp).symm

/-- The transposed kernel of a multiple is the multiple of the transposed kernel. -/
@[simp]
theorem transposeKernel_smul (c : ℝ)
    (K : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G) :
    transposeKernel (c • K) = c • transposeKernel K :=
  (eq_transposeKernel_iff.2 fun t s ↦ by simp).symm

/-- The transposed kernel of zero is zero. -/
@[simp]
theorem transposeKernel_zero :
    transposeKernel
      (0 : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G) = 0 :=
  (eq_transposeKernel_iff.2 fun t s ↦ by simp).symm

/-- Multiplying the tests of the transposed kernel by `(y, x) ↦ g y * f x` transposes the
multiplication of the tests of `K` by `(x, y) ↦ f x * g y`. -/
theorem transposeKernel_comp_smulLeftCLM_mulProd
    (K : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G)
    (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯) :
    (transposeKernel K).comp (smulLeftCLM (g.mulProd f)) =
      transposeKernel (K.comp (smulLeftCLM (f.mulProd g))) :=
  eq_transposeKernel_iff.2 fun t s ↦ by simp [smulLeftCLM_mulProd_externalTensor]

/-- The support of the transposed kernel lies in the swap of the support of `K`. -/
theorem dsupport_transposeKernel_subset
    (K : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G) :
    dsupport (transposeKernel K) ⊆ Prod.swap ⁻¹' dsupport K := by
  intro z hz
  by_contra hzK
  -- `K` vanishes on a product neighbourhood `U₁ × U₂` of `(z.2, z.1)`; the transposed kernel
  -- vanishes on `U₂ × U₁`.
  obtain ⟨U, hU, hzU, hKU⟩ := notMem_dsupport_iff.1 hzK
  obtain ⟨U₁, U₂, hU₁, hU₂, hz₁, hz₂, hU₁₂⟩ := isOpen_prod_iff.1 hU z.2 z.1 hzU
  refine notMem_dsupport_iff.2 ⟨U₂ ×ˢ U₁, hU₂.prod hU₁, ⟨hz₂, hz₁⟩,
    isVanishingOn_iff.2 fun Φ hΦ ↦ ?_⟩ hz
  -- Cutoffs `g` on `N` and `f` on `M`, supported in `U₂` and `U₁` and equal to one on the
  -- projections of the support of `Φ`, so that `(y, x) ↦ g y * f x` is one on the support of `Φ`.
  obtain ⟨g, hg, hg1, -, hgU, -⟩ :=
    (Φ.isCompact_tsupport.image continuous_fst).exists_contMDiff_one_nhds_tsupport_subset J hU₂
      (image_subset_iff.2 fun _ h ↦ (hΦ h).1)
  obtain ⟨f, hf, hf1, -, hfU, -⟩ :=
    (Φ.isCompact_tsupport.image continuous_snd).exists_contMDiff_one_nhds_tsupport_subset I hU₁
      (image_subset_iff.2 fun _ h ↦ (hΦ h).2)
  let g' : C^∞⟮J, N; ℝ⟯ := ⟨g, hg⟩
  let f' : C^∞⟮I, M; ℝ⟯ := ⟨f, hf⟩
  have hΦ' : smulLeftCLM (g'.mulProd f') Φ = Φ := by
    refine BundleTest.ext fun w ↦ ?_
    rw [smulLeftCLM_apply, ContMDiffMap.mulProd_apply]
    by_cases hw : w ∈ closure {w | Φ w ≠ 0}
    · have hgw : g' w.1 = 1 := hg1.self_of_nhdsSet _ (mem_image_of_mem _ hw)
      have hfw : f' w.2 = 1 := hf1.self_of_nhdsSet _ (mem_image_of_mem _ hw)
      rw [hgw, hfw, mul_one, one_smul]
    · simp [Bundle.apply_eq_zero_of_notMem_closure hw]
  -- `K` vanishes after multiplication by `(x, y) ↦ f x * g y`, supported in `U₁ × U₂`.
  have h0 : K.comp (smulLeftCLM (f'.mulProd g')) = 0 :=
    ContinuousLinearMap.ext fun Ψ ↦ isVanishingOn_iff.1 hKU _
      ((tsupport_smulLeftCLM_subset _ Ψ).trans (inter_subset_left.trans
        ((ContMDiffMap.tsupport_mulProd_subset f' g').trans ((prod_mono hfU hgU).trans hU₁₂))))
  rw [← hΦ', ← ContinuousLinearMap.comp_apply, transposeKernel_comp_smulLeftCLM_mulProd, h0,
    transposeKernel_zero]
  rfl

/-- **The support of the transposed kernel** is the swap of the support of `K`:
`(y, x) ∈ supp Kᵗ` exactly when `(x, y) ∈ supp K`. -/
theorem dsupport_transposeKernel
    (K : BundleTest (I.prod J) (ProjectiveTensor ℝ F F') (ExternalTensor ℝ V W) →L[ℝ] G) :
    dsupport (transposeKernel K) = Prod.swap ⁻¹' dsupport K := by
  refine (dsupport_transposeKernel_subset K).antisymm fun z hz ↦ ?_
  have h := dsupport_transposeKernel_subset (transposeKernel K)
  rw [transposeKernel_transposeKernel] at h
  simpa using h hz

end ExternalTensor

end TauCeti.BundleTest
