/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.ProperSupport

/-!
# Restricting operators and their Schwartz kernels to open sets

Let `A : Γ_c(W) → Γ_c(V)` be a continuous linear map between the bundle tests of vector bundles
`W → N` and `V → M`, and `K_A` its Schwartz kernel (`ContinuousLinearMap.sectionSchwartzKernel`), a
functional on the bundle tests over `M × N`. For open sets `O₁ ⊆ M` and `O₂ ⊆ N`, the restriction
of `A` to `O₂ → O₁` is the map sending a test `t` supported in `O₂` to the restriction of `A t` to
`O₁`, and the restriction of `K_A` to `O₁ × O₂` is its action on the tests supported in `O₁ × O₂`.
This file proves that each determines the other (Hörmander I, §5.2):

* `ContinuousLinearMap.disjoint_prod_dsupport_sectionSchwartzKernel_iff`: the kernel vanishes on
  `O₁ × O₂` exactly when `A t` vanishes on `O₁` for every test `t` supported in `O₂`;
* `ContinuousLinearMap.forall_sectionSchwartzKernel_eq_iff`: the kernels of two operators `A` and
  `B` agree on the tests supported in `O₁ × O₂` exactly when `A t` and `B t` agree on `O₁` for every
  test `t` supported in `O₂`.

Consequently the support of the kernel is described by the operator: a pair `(x, y)` lies outside
the support of `K_A` exactly when there are neighbourhoods `O₁` of `x` and `O₂` of `y` such that
`A t` vanishes on `O₁` for every test `t` supported in `O₂`
(`ContinuousLinearMap.notMem_dsupport_sectionSchwartzKernel_iff`).

The kernel of an operator cut off by smooth functions `f` on `M` and `g` on `N` is the kernel cut
off by `(x, y) ↦ f x * g y`
(`ContinuousLinearMap.sectionSchwartzKernel_smulLeftCLM_comp_comp_smulLeftCLM`), so its support
lies in the product of the supports of `f` and `g`, inside the support of `K_A`
(`ContinuousLinearMap.dsupport_sectionSchwartzKernel_smulLeftCLM_comp_comp_smulLeftCLM_subset`).

## The argument

From the operator to the kernel this is
`ContinuousLinearMap.disjoint_prod_dsupport_sectionSchwartzKernel`. Conversely, the support of
`A t` lies in the set of points `x` with `(x, y)` in the support of `K_A` for some `y` in the
support of `t`
(`ContinuousLinearMap.tsupport_apply_subset_image_fst_dsupport_sectionSchwartzKernel`), so if
the kernel vanishes on `O₁ × O₂` and `t` is supported in `O₂`, the support of `A t` misses `O₁`.
This direction uses a model with an inner product, as `ℝⁿ` has. The comparison of two operators
is the vanishing statement for `A - B`, whose kernel is `K_A - K_B`
(`ContinuousLinearMap.sectionSchwartzKernel_sub`).

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 (the restriction of a kernel to an open set and the support of `K u`).
-/

public section

noncomputable section

open Bundle Set Filter Topology TauCeti TauCeti.BundleTest
open scoped ContDiff Manifold

namespace ContinuousLinearMap

section ToKernel

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  (A : BundleTest J F' W →L[ℝ] BundleTest I F V)

/-- **The support of the kernel of a cut-off operator.** The support of the Schwartz kernel of
`f A g`, for smooth functions `f` on `M` and `g` on `N`, lies in the product of the supports of `f`
and `g`, and in the support of the kernel of `A`. -/
theorem dsupport_sectionSchwartzKernel_smulLeftCLM_comp_comp_smulLeftCLM_subset
    (f : C^∞⟮I, M; ℝ⟯) (g : C^∞⟮J, N; ℝ⟯) :
    dsupport (smulLeftCLM f ∘L A ∘L smulLeftCLM g).sectionSchwartzKernel ⊆
      (tsupport f ×ˢ tsupport g) ∩ dsupport A.sectionSchwartzKernel := by
  rw [sectionSchwartzKernel_smulLeftCLM_comp_comp_smulLeftCLM, coe_comp]
  exact (dsupport_comp_smulLeftCLM_subset _ _).trans
    (inter_subset_inter_left _ (ContMDiffMap.tsupport_mulProd_subset f g))

end ToKernel

section OfKernel

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SigmaCompactSpace N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {W : N → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)] [∀ y, TopologicalSpace (W y)]
  [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W J]
  (A B : BundleTest J F' W →L[ℝ] BundleTest I F V)

/-- **The operator vanishes where the kernel does.** If the support of the Schwartz kernel of `A`
misses `O₁ × O₂`, then `A t` vanishes on `O₁` for every test `t` supported in `O₂`. -/
theorem apply_eq_zero_of_disjoint_prod_dsupport_sectionSchwartzKernel {O₁ : Set M} {O₂ : Set N}
    (hA : Disjoint (O₁ ×ˢ O₂) (dsupport A.sectionSchwartzKernel))
    {t : BundleTest J F' W} (ht : closure {y | t y ≠ 0} ⊆ O₂) {x : M} (hx : x ∈ O₁) :
    A t x = 0 := by
  by_contra hAt
  obtain ⟨p, ⟨hpK, -, hpt⟩, hpx⟩ :=
    A.tsupport_apply_subset_image_fst_dsupport_sectionSchwartzKernel t (subset_closure hAt)
  -- The point `(x, y)` lies in `O₁ × O₂` and in the support of the kernel.
  have hpO : p ∈ (closure {x | A t x ≠ 0} ∩ O₁) ×ˢ O₂ :=
    ⟨⟨hpx ▸ subset_closure hAt, hpx ▸ hx⟩, ht hpt⟩
  exact disjoint_left.1 hA ⟨hpO.1.2, hpO.2⟩ hpK

/-- **The kernel vanishes on `O₁ × O₂` exactly when the restriction of the operator does.** For
open sets `O₁ ⊆ M` and `O₂ ⊆ N`, the support of the Schwartz kernel of `A` misses `O₁ × O₂` exactly
when `A t` vanishes on `O₁` for every test `t` supported in `O₂`. -/
theorem disjoint_prod_dsupport_sectionSchwartzKernel_iff {O₁ : Set M} {O₂ : Set N}
    (hO₁ : IsOpen O₁) (hO₂ : IsOpen O₂) :
    Disjoint (O₁ ×ˢ O₂) (dsupport A.sectionSchwartzKernel) ↔
      ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ O₂ → ∀ x ∈ O₁, A t x = 0 :=
  ⟨fun hA _ ht _ hx ↦ A.apply_eq_zero_of_disjoint_prod_dsupport_sectionSchwartzKernel hA ht hx,
    A.disjoint_prod_dsupport_sectionSchwartzKernel hO₁ hO₂⟩

/-- **The support of the kernel.** A pair `(x, y)` lies outside the support of the Schwartz kernel
of `A` exactly when there are neighbourhoods `O₁` of `x` and `O₂` of `y` such that `A t` vanishes
on `O₁` for every test `t` supported in `O₂`. -/
theorem notMem_dsupport_sectionSchwartzKernel_iff {x : M} {y : N} :
    (x, y) ∉ dsupport A.sectionSchwartzKernel ↔ ∃ O₁ ∈ 𝓝 x, ∃ O₂ ∈ 𝓝 y,
      ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ O₂ → ∀ z ∈ O₁, A t z = 0 := by
  constructor
  · intro hp
    obtain ⟨O₁, O₂, hO₁, hO₂, hxO₁, hyO₂, hO⟩ := isOpen_prod_iff.1
      (isClosed_dsupport A.sectionSchwartzKernel).isOpen_compl x y hp
    exact ⟨O₁, hO₁.mem_nhds hxO₁, O₂, hO₂.mem_nhds hyO₂,
      (disjoint_prod_dsupport_sectionSchwartzKernel_iff A hO₁ hO₂).1
        (subset_compl_iff_disjoint_right.1 hO)⟩
  · rintro ⟨O₁, hO₁, O₂, hO₂, hA⟩
    refine disjoint_left.1 (A.disjoint_prod_dsupport_sectionSchwartzKernel isOpen_interior
      isOpen_interior fun t ht z hz ↦ hA t (ht.trans interior_subset) z (interior_subset hz))
      ⟨mem_interior_iff_mem_nhds.2 hO₁, mem_interior_iff_mem_nhds.2 hO₂⟩

/-- **The restriction of the kernel to `O₁ × O₂` is determined by the restriction of the
operator, and conversely.** For open sets `O₁ ⊆ M` and `O₂ ⊆ N`, the Schwartz kernels of `A` and
`B` agree on the tests supported in `O₁ × O₂` exactly when `A t` and `B t` agree on `O₁` for every
test `t` supported in `O₂`. -/
theorem forall_sectionSchwartzKernel_eq_iff {O₁ : Set M} {O₂ : Set N} (hO₁ : IsOpen O₁)
    (hO₂ : IsOpen O₂) :
    (∀ Φ : BundleTest (I.prod J) (ProjectiveTensor ℝ (F →L[ℝ] ℝ) F')
        (ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W),
        closure {p | Φ p ≠ 0} ⊆ O₁ ×ˢ O₂ →
          A.sectionSchwartzKernel Φ = B.sectionSchwartzKernel Φ) ↔
      ∀ t : BundleTest J F' W, closure {y | t y ≠ 0} ⊆ O₂ → ∀ x ∈ O₁, A t x = B t x := by
  have h := (isVanishingOn_iff_disjoint_dsupport (A - B).sectionSchwartzKernel
    (hO₁.prod hO₂)).trans ((A - B).disjoint_prod_dsupport_sectionSchwartzKernel_iff hO₁ hO₂)
  rw [isVanishingOn_iff, sectionSchwartzKernel_sub] at h
  refine (forall_congr' fun Φ ↦ forall_congr' fun _ ↦ ?_).trans (h.trans
    (forall_congr' fun t ↦ forall_congr' fun _ ↦ forall₂_congr fun x _ ↦ ?_))
  · rw [_root_.sub_apply, sub_eq_zero]
  · rw [_root_.sub_apply, BundleTest.sub_apply, sub_eq_zero]

end OfKernel

end ContinuousLinearMap
