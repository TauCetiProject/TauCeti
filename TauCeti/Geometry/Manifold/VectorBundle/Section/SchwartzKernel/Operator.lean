/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.DoubleDual
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.Support
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SmulLeft
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Schwartz kernels of operators between bundle tests

Let `M` and `N` be boundaryless Hausdorff `σ`-compact smooth manifolds with finite-dimensional
models, let `W → N` and `V → M` be finite-rank smooth real vector bundles, and let
`A : Γ_c(W) → Γ_c(V)` be a continuous linear map between their bundle tests. Each output `A t` is
a distributional section of `V` (`TauCeti.BundleDistribution.ofSection`), a functional on the
tests `φ` of the `V`-dual densities `Hom(V, |Λ|)`. The pairing `(φ, t) ↦ ∫ φ (A t)` is continuous
in each variable (`TauCeti.BundleTest.ofSectionApplyCLM`), so by the Schwartz kernel theorem with
coefficients in vector bundles
(`LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous`) `A` has a distribution
kernel that needs no choice of measure: the continuous linear map `K_A` on the bundle tests of
the external tensor product `Hom(V, |Λ|) ⊠ W` over `M × N`
(`ContinuousLinearMap.sectionSchwartzKernel`), such that

`K_A (φ ⊠ t) = ∫ φ (A t)`

for every dual-density test `φ` of `V` and every bundle test `t` of `W`
(`ContinuousLinearMap.sectionSchwartzKernel_externalTensor`). These values determine `K_A`
(`ContinuousLinearMap.eq_sectionSchwartzKernel_iff`), and `K_A` is real-linear in `A`. Formally
`A t (x) = ∫ K_A(x, y) t(y)`.

Near a product of cutoffs the kernel only sees the operator cut off around them: if `f₁ = 1` on
the support of `f` and `g₁ = 1` on the support of `g`, then `f A g = f (f₁ A g₁) g`, so the kernels
of `A` and `f₁ A g₁` agree on the tests `(f ⊗ g) Φ`
(`ContinuousLinearMap.sectionSchwartzKernel_comp_smulLeftCLM_mulProd`). For an operator on the
bundle tests over a single manifold `M`, each point `(x, y)` off the diagonal then has a
neighbourhood on which `K_A` is the kernel of `f₁ A g₁` for cutoffs `f₁`, `g₁` with disjoint
supports (`ContinuousLinearMap.exists_sectionSchwartzKernel_eq_of_ne`). If `A` is local, as
differential operators are, then `f₁ A g₁ = 0`, so `K_A` is supported on the diagonal
(`ContinuousLinearMap.dsupport_sectionSchwartzKernel_subset_diagonal`).

## Main declarations

* `ContinuousLinearMap.sectionSchwartzKernel`: the Schwartz kernel of an operator between bundle
  tests, with its values `ContinuousLinearMap.sectionSchwartzKernel_externalTensor` on external
  tensor products, which determine it (`ContinuousLinearMap.eq_sectionSchwartzKernel_iff`).
* `ContinuousLinearMap.sectionSchwartzKernel_comp_smulLeftCLM_mulProd`: the kernel near a product
  of cutoffs depends only on the operator cut off around them.
* `ContinuousLinearMap.exists_sectionSchwartzKernel_eq_of_ne`: off the diagonal, the kernel is the
  kernel of an operator cut off to disjoint supports.
* `ContinuousLinearMap.dsupport_sectionSchwartzKernel_subset_diagonal`: the kernel of a local
  operator is supported on the diagonal.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, §5.2 and §6.3 (the Schwartz kernel theorem, with coefficients in vector bundles
  and densities).
-/

public section

noncomputable section

open Bundle Set Filter Topology TauCeti TauCeti.BundleTest
open scoped ContDiff Manifold

namespace ContinuousLinearMap

section SmulLeft

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-- Multiplying by `g₁` does not change a test supported where `g₁ = 1`. -/
private theorem smulLeftCLM_smulLeftCLM_of_eq_one {g g₁ : C^∞⟮I, M; ℝ⟯}
    (hgg₁ : ∀ z ∈ tsupport g, g₁ z = 1) (s : BundleTest I F V) :
    smulLeftCLM g₁ (smulLeftCLM g s) = smulLeftCLM g s :=
  BundleTest.ext fun z ↦ by
    by_cases hz : g z = 0
    · simp [hz]
    · simp [hgg₁ z (subset_tsupport _ hz)]

end SmulLeft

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

/-- The pairing `(φ, t) ↦ ∫ φ (A t)` of the dual-density tests of `V` with the bundle tests of
`W`, as a bilinear map. -/
private def sectionSchwartzKernelPairing (A : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    DualDensityTest I M F V →ₗ[ℝ] BundleTest J F' W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun φ t ↦ BundleDistribution.ofSection I F (⇑(A t)) φ)
    (fun _ _ _ ↦ map_add _ _ _) (fun _ _ _ ↦ map_smul _ _ _)
    (fun φ t t' ↦ by
      rw [← ofSectionApplyCLM_apply, map_add, map_add, ofSectionApplyCLM_apply,
        ofSectionApplyCLM_apply])
    (fun a φ t ↦ by rw [← ofSectionApplyCLM_apply, map_smul, map_smul, ofSectionApplyCLM_apply])

/-- The pairing `∫ φ (A t)` has a kernel. -/
private theorem existsUnique_sectionSchwartzKernel
    (A : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    ∃! K : BundleTest (I.prod J) (ProjectiveTensor ℝ (F →L[ℝ] ℝ) F')
        (ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W) →L[ℝ] ℝ,
      ∀ φ t, K (φ.externalTensor t) = sectionSchwartzKernelPairing A φ t :=
  LinearMap.existsUnique_schwartzKernel_externalTensor_of_continuous _
    (fun _ ↦ map_continuous (BundleDistribution.ofSection _ F _))
    (fun φ ↦ ((ofSectionApplyCLM φ).continuous.comp A.continuous).congr fun t ↦
      ofSectionApplyCLM_apply φ (A t))

/-- The **Schwartz kernel** of a continuous linear map `A` from the bundle tests of `W` over `N`
to the bundle tests of `V` over `M`: the continuous linear map on the bundle tests of
`Hom(V, |Λ|) ⊠ W` over `M × N` taking the value `∫ φ (A t)` on `φ ⊠ t`
(`ContinuousLinearMap.sectionSchwartzKernel_externalTensor`). Formally
`A t (x) = ∫ K_A(x, y) t(y)`. -/
def sectionSchwartzKernel (A : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    BundleTest (I.prod J) (ProjectiveTensor ℝ (F →L[ℝ] ℝ) F')
      (ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W) →L[ℝ] ℝ :=
  (existsUnique_sectionSchwartzKernel A).exists.choose

/-- The defining property of the Schwartz kernel of `A`: on `φ ⊠ t` it is the distributional
section `A t` evaluated on `φ`. -/
@[simp]
theorem sectionSchwartzKernel_externalTensor (A : BundleTest J F' W →L[ℝ] BundleTest I F V)
    (φ : DualDensityTest I M F V) (t : BundleTest J F' W) :
    A.sectionSchwartzKernel (φ.externalTensor t) = BundleDistribution.ofSection I F (⇑(A t)) φ :=
  (existsUnique_sectionSchwartzKernel A).exists.choose_spec φ t

/-- The Schwartz kernel of `A` on `φ ⊠ t` is the integral of the density `x ↦ φ x (A t x)`. -/
theorem sectionSchwartzKernel_externalTensor_eq_integralDensity
    (A : BundleTest J F' W →L[ℝ] BundleTest I F V) (φ : DualDensityTest I M F V)
    (t : BundleTest J F' W) :
    A.sectionSchwartzKernel (φ.externalTensor t) = integralDensity fun x ↦ φ x (A t x) := by
  rw [sectionSchwartzKernel_externalTensor, BundleDistribution.ofSection_apply
    ((A t).contMDiff.continuous.locallyIntegrableSection I)]

/-- A continuous linear map on the tests of `Hom(V, |Λ|) ⊠ W` is the Schwartz kernel of `A`
exactly when it takes the value `∫ φ (A t)` on every `φ ⊠ t`. -/
theorem eq_sectionSchwartzKernel_iff {A : BundleTest J F' W →L[ℝ] BundleTest I F V}
    {K : BundleTest (I.prod J) (ProjectiveTensor ℝ (F →L[ℝ] ℝ) F')
      (ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W) →L[ℝ] ℝ} :
    K = A.sectionSchwartzKernel ↔
      ∀ φ t, K (φ.externalTensor t) = BundleDistribution.ofSection I F (⇑(A t)) φ :=
  ⟨fun h ↦ h ▸ sectionSchwartzKernel_externalTensor A, fun h ↦
    (existsUnique_sectionSchwartzKernel A).unique h (sectionSchwartzKernel_externalTensor A)⟩

/-- The Schwartz kernel is additive in the operator. -/
theorem sectionSchwartzKernel_add (A B : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    (A + B).sectionSchwartzKernel = A.sectionSchwartzKernel + B.sectionSchwartzKernel :=
  (eq_sectionSchwartzKernel_iff.2 fun φ t ↦ by
    rw [_root_.add_apply, sectionSchwartzKernel_externalTensor,
      sectionSchwartzKernel_externalTensor, ← ofSectionApplyCLM_apply φ ((A + B) t),
      _root_.add_apply, map_add, ofSectionApplyCLM_apply, ofSectionApplyCLM_apply]).symm

/-- The Schwartz kernel of the zero operator is zero. -/
@[simp]
theorem sectionSchwartzKernel_zero :
    (0 : BundleTest J F' W →L[ℝ] BundleTest I F V).sectionSchwartzKernel = 0 :=
  (eq_sectionSchwartzKernel_iff.2 fun φ t ↦ by
    rw [_root_.zero_apply, ← ofSectionApplyCLM_apply φ ((0 : _ →L[ℝ] _) t),
      _root_.zero_apply, map_zero]).symm

/-- The Schwartz kernel is homogeneous in the operator. -/
theorem sectionSchwartzKernel_smul (c : ℝ) (A : BundleTest J F' W →L[ℝ] BundleTest I F V) :
    (c • A).sectionSchwartzKernel = c • A.sectionSchwartzKernel :=
  (eq_sectionSchwartzKernel_iff.2 fun φ t ↦ by
    rw [_root_.smul_apply, sectionSchwartzKernel_externalTensor,
      ← ofSectionApplyCLM_apply φ ((c • A) t), _root_.smul_apply, map_smul,
      ofSectionApplyCLM_apply]).symm

/-! ### Localization and the diagonal -/

/-- **Localizing the kernel.** If `f₁ = 1` on the support of `f` and `g₁ = 1` on the support of
`g`, then `f A g = f (f₁ A g₁) g`, so the kernels of `A` and of the cut-off operator `f₁ A g₁`
agree on the tests `(f ⊗ g) Φ`. -/
theorem sectionSchwartzKernel_comp_smulLeftCLM_mulProd
    (A : BundleTest J F' W →L[ℝ] BundleTest I F V) {f f₁ : C^∞⟮I, M; ℝ⟯} {g g₁ : C^∞⟮J, N; ℝ⟯}
    (hff₁ : ∀ z ∈ tsupport f, f₁ z = 1) (hgg₁ : ∀ z ∈ tsupport g, g₁ z = 1) :
    A.sectionSchwartzKernel ∘L smulLeftCLM (F := ProjectiveTensor ℝ (F →L[ℝ] ℝ) F')
        (V := ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W) (f.mulProd g) =
      (smulLeftCLM f₁ ∘L A ∘L smulLeftCLM g₁).sectionSchwartzKernel ∘L
        smulLeftCLM (F := ProjectiveTensor ℝ (F →L[ℝ] ℝ) F')
          (V := ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W) (f.mulProd g) := by
  refine ext_externalTensor fun φ t ↦ ?_
  rw [comp_apply, comp_apply, smulLeftCLM_mulProd_externalTensor,
    sectionSchwartzKernel_externalTensor_eq_integralDensity,
    sectionSchwartzKernel_externalTensor_eq_integralDensity, comp_apply, comp_apply,
    smulLeftCLM_smulLeftCLM_of_eq_one hgg₁]
  congr 1
  funext z
  by_cases hz : f z = 0
  · simp [hz]
  · simp [hff₁ z (subset_tsupport _ hz)]

section Diagonal

variable {W : M → Type*} [∀ y, AddCommGroup (W y)] [∀ y, Module ℝ (W y)]
  [∀ y, TopologicalSpace (W y)] [∀ y, IsTopologicalAddGroup (W y)] [∀ y, ContinuousSMul ℝ (W y)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W I]

/-- **The kernel off the diagonal.** For an operator `A` on the bundle tests over `M`, every pair
`(x, y)` with `x ≠ y` has a neighbourhood `U` on which the Schwartz kernel of `A` is the kernel of
the cut-off operator `f₁ A g₁`, for smooth cutoffs `f₁` and `g₁` with disjoint supports:
`K_A Φ = K_{f₁ A g₁} Φ` for every test `Φ` supported in `U`. -/
theorem exists_sectionSchwartzKernel_eq_of_ne (A : BundleTest I F' W →L[ℝ] BundleTest I F V)
    {x y : M} (hxy : x ≠ y) :
    ∃ f₁ g₁ : C^∞⟮I, M; ℝ⟯, Disjoint (tsupport f₁) (tsupport g₁) ∧ ∃ U ∈ 𝓝 (x, y),
      ∀ Φ : BundleTest (I.prod I) (ProjectiveTensor ℝ (F →L[ℝ] ℝ) F')
          (ExternalTensor ℝ (fun x ↦ V x →L[ℝ] DensityBundle I M x) W),
        closure {p | Φ p ≠ 0} ⊆ U → A.sectionSchwartzKernel Φ =
          (smulLeftCLM f₁ ∘L A ∘L smulLeftCLM g₁).sectionSchwartzKernel Φ := by
  obtain ⟨O₁, O₂, hO₁, hO₂, hxO₁, hyO₂, hO⟩ := t2_separation hxy
  obtain ⟨f, f₁, hf, hff₁, hf₁⟩ := isCompact_singleton.exists_nested_contMDiffMap_cutoffs
    I hO₁ (singleton_subset_iff.2 hxO₁)
  obtain ⟨g, g₁, hg, hgg₁, hg₁⟩ := isCompact_singleton.exists_nested_contMDiffMap_cutoffs
    I hO₂ (singleton_subset_iff.2 hyO₂)
  rw [nhdsSet_singleton] at hf hg
  refine ⟨f₁, g₁, hO.mono hf₁ hg₁, {p | f p.1 = 1 ∧ g p.2 = 1}, prod_mem_nhds hf hg,
    fun Φ hΦ ↦ ?_⟩
  -- On tests supported where `f ⊗ g = 1`, multiplication by `f ⊗ g` is the identity.
  have hΦ' : smulLeftCLM (f.mulProd g) Φ = Φ := BundleTest.ext fun p ↦ by
    by_cases hp : Φ p = 0
    · simp [hp]
    · obtain ⟨h₁, h₂⟩ := hΦ (subset_closure hp)
      simp [h₁, h₂]
  rw [← hΦ', ← comp_apply, sectionSchwartzKernel_comp_smulLeftCLM_mulProd A hff₁ hgg₁,
    comp_apply]

/-- **The kernel of a local operator is supported on the diagonal.** If `A` is local, as
differential operators are, so that `A t` vanishes at every point near which `t` vanishes, then
the Schwartz kernel of `A` vanishes on the tests supported off the diagonal of `M × M`. -/
theorem dsupport_sectionSchwartzKernel_subset_diagonal
    (A : BundleTest I F' W →L[ℝ] BundleTest I F V)
    (hloc : ∀ (t : BundleTest I F' W) (x : M), (∀ᶠ y in 𝓝 x, t y = 0) → A t x = 0) :
    BundleTest.dsupport A.sectionSchwartzKernel ⊆ diagonal M := by
  rintro ⟨x, y⟩ hp
  by_contra hxy
  obtain ⟨f₁, g₁, hfg, U, hU, hK⟩ := exists_sectionSchwartzKernel_eq_of_ne A hxy
  -- The cut-off operator `f₁ A g₁` is zero, since `f₁` and `g₁` have disjoint supports.
  have hA0 : smulLeftCLM f₁ ∘L A ∘L smulLeftCLM g₁ = 0 := by
    refine ContinuousLinearMap.ext fun t ↦ BundleTest.ext fun z ↦ ?_
    rw [comp_apply, comp_apply, smulLeftCLM_apply, _root_.zero_apply,
      BundleTest.zero_apply]
    by_cases hz : z ∈ tsupport f₁
    · refine (congrArg _ (hloc _ z ?_)).trans (smul_zero _)
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds
        (hfg.notMem_of_mem_left hz)] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  refine notMem_dsupport_iff.2 ⟨interior U, isOpen_interior,
    mem_interior_iff_mem_nhds.2 hU, isVanishingOn_iff.2 fun Φ hΦ ↦ ?_⟩ hp
  rw [hK Φ (hΦ.trans interior_subset), hA0, sectionSchwartzKernel_zero,
    _root_.zero_apply]

end Diagonal

end ContinuousLinearMap
