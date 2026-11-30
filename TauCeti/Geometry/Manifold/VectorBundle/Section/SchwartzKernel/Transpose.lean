/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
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
scalar tests on `N × M` to those on `M × N` (`TauCeti.BundleTest.swapCLM`), and it swaps the
factors of a tensor product of tests: `(ψ ⊗ φ) ∘ swap = φ ⊗ ψ`
(`TauCeti.BundleTest.swapCLM_tensor`). So the kernel of the
transpose `B.flip`, a map on the scalar tests on `N × M`, is the kernel of `B` composed with the
swap (`TauCeti.BundleTest.eq_comp_swapCLM_of_tensor`): transposing an operator swaps the
two variables of its kernel. In operator form, if `A` sends scalar tests on `N` to functionals on
the scalar tests on `M`, with kernel `K`, and `Aᵗ φ ψ = A ψ φ` defines its transpose, then the
kernel of `Aᵗ` is `K ∘ swap`.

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

* `TauCeti.BundleTest.swapCLM`: the swap `Φ ↦ Φ ∘ swap` of tests, with
  `TauCeti.BundleTest.swapCLM_tensor`: `(ψ ⊗ φ) ∘ swap = φ ⊗ ψ`.
* `TauCeti.BundleTest.eq_comp_swapCLM_of_tensor`: the kernel of the transpose is the
  kernel composed with the swap.
* `TauCeti.BundleTest.dsupport_subset_image_fst_of_forall_eq_tensor`,
  `TauCeti.BundleTest.dsupport_subset_image_snd_of_forall_eq_tensor`: the support of the image of
  a test lies in the image of the support of the kernel over the support of the test.
* `TauCeti.BundleTest.dsupport_comp_swapCLM_subset`: the transposed kernel is supported in the
  swapped support.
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
  [ChartedSpace H' N] [IsManifold J ∞ N] {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

/-! ### The transpose of a kernel -/

/-- The **swap of tests** `Φ ↦ Φ ∘ swap`, from the tests on `N × M` to the tests on `M × N`,
where `swap (x, y) = (y, x)`: the composition with the diffeomorphism `Diffeomorph.prodComm`
(`TauCeti.BundleTest.compCLM`). -/
def swapCLM :
    BundleTest (J.prod I) G (Bundle.Trivial (N × M) G) →L[ℝ]
      BundleTest (I.prod J) G (Bundle.Trivial (M × N) G) :=
  compCLM (Diffeomorph.prodComm I J M N ∞).toContMDiffMap
    (Diffeomorph.prodComm I J M N ∞).toHomeomorph.isProperMap

/-- The swap of tests is the composition with the swap: `(swap Φ) (x, y) = Φ (y, x)`. -/
@[simp]
theorem swapCLM_apply (Φ : BundleTest (J.prod I) G (Bundle.Trivial (N × M) G)) (z : M × N) :
    swapCLM Φ z = Φ z.swap :=
  compCLM_apply _ _ Φ z

/-- Swapping a tensor product of scalar tests on `N × M` swaps its factors:
`(ψ ⊗ φ) ∘ swap = φ ⊗ ψ`. -/
@[simp]
theorem swapCLM_tensor (ψ : BundleTest J ℝ (Bundle.Trivial N ℝ))
    (φ : BundleTest I ℝ (Bundle.Trivial M ℝ)) :
    swapCLM (ψ.tensor φ) = φ.tensor ψ :=
  BundleTest.ext fun z ↦ by simp [mul_comm]

/-- The support of a swapped test is the swapped support. -/
theorem closure_swapCLM_ne_zero_subset (Φ : BundleTest (J.prod I) G (Bundle.Trivial (N × M) G)) :
    closure {z | swapCLM Φ z ≠ 0} ⊆ Prod.swap ⁻¹' closure {w | Φ w ≠ 0} :=
  closure_compCLM_ne_zero_subset _ _ Φ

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
    [AddCommMonoid W]
    {K : BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ) →+ W}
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
    [AddCommMonoid W]
    {K : BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ) →+ W}
    (hK : ∀ L : Set N, IsCompact L → IsCompact (dsupport K ∩ univ ×ˢ L))
    {ψ : BundleTest J ℝ (Bundle.Trivial N ℝ)} {T : BundleTest I ℝ (Bundle.Trivial M ℝ) → W}
    (hT : ∀ φ, T φ = K (φ.tensor ψ)) : IsCompact (dsupport T) :=
  ((hK _ ψ.isCompact_tsupport).image continuous_fst).of_isClosed_subset (isClosed_dsupport T)
    (dsupport_subset_image_fst_of_forall_eq_tensor hT)

/-- Composing a map `K` on the tests on `M × N` with the swap moves its support by the swap:
every point of the support of `Φ ↦ K (Φ ∘ swap)` on `N × M` has its swap in `supp K`. -/
theorem dsupport_comp_swapCLM_subset {W : Type*} [Zero W]
    (K : BundleTest (I.prod J) G (Bundle.Trivial (M × N) G) → W) :
    dsupport (K ∘ (swapCLM :
        BundleTest (J.prod I) G (Bundle.Trivial (N × M) G) → _)) ⊆
      Prod.swap ⁻¹' dsupport K := by
  intro w hw
  by_contra hwK
  obtain ⟨U, hU, hwU, hKU⟩ := notMem_dsupport_iff.1 hwK
  -- `Φ ↦ K (Φ ∘ swap)` vanishes on the open set of the points whose swap lies in `U`.
  refine notMem_dsupport_iff.2 ⟨Prod.swap ⁻¹' U, hU.preimage continuous_swap, hwU,
    isVanishingOn_iff.2 fun Φ hΦ ↦ isVanishingOn_iff.1 hKU _ ?_⟩ hw
  refine (closure_swapCLM_ne_zero_subset Φ).trans fun z hz ↦ ?_
  simpa using hΦ hz

/-- **The support of the image of a test, second variable.** Let `K` be a map on the scalar tests
on `M × N` vanishing outside its support, `φ` a scalar test on `M`, and `T` the map
`ψ ↦ K (φ ⊗ ψ)` on the scalar tests on `N`. Then every point of the support of `T` is the second
coordinate of a point of the support of `K` over the support of `φ`:
`supp T ⊆ {y | ∃ x ∈ supp φ, (x, y) ∈ supp K}`. -/
theorem dsupport_subset_image_snd_of_forall_eq_tensor [T2Space M] [T2Space N] {W : Type*}
    [AddCommMonoid W]
    {K : BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ) →+ W}
    {φ : BundleTest I ℝ (Bundle.Trivial M ℝ)} {T : BundleTest J ℝ (Bundle.Trivial N ℝ) → W}
    (hT : ∀ ψ, T ψ = K (φ.tensor ψ)) :
    dsupport T ⊆ Prod.snd '' (dsupport K ∩ closure {x | φ x ≠ 0} ×ˢ univ) := by
  -- `T ψ` is the transpose kernel `Φ ↦ K (Φ ∘ swap)` evaluated on `ψ ⊗ φ`.
  let K' := K.comp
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
    [AddCommMonoid W]
    {K : BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ) →+ W}
    (hK : ∀ L : Set M, IsCompact L → IsCompact (dsupport K ∩ L ×ˢ univ))
    {φ : BundleTest I ℝ (Bundle.Trivial M ℝ)} {T : BundleTest J ℝ (Bundle.Trivial N ℝ) → W}
    (hT : ∀ ψ, T ψ = K (φ.tensor ψ)) : IsCompact (dsupport T) :=
  ((hK _ φ.isCompact_tsupport).image continuous_snd).of_isClosed_subset (isClosed_dsupport T)
    (dsupport_subset_image_snd_of_forall_eq_tensor hT)

end TauCeti.BundleTest
