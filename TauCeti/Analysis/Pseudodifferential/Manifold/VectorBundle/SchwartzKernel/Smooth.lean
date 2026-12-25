/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Atlas
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.SchwartzKernel
import TauCeti.Analysis.Normed.Operator.ComplexLinearPart
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Gluing
import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.OfSection.Support
import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.Localization
import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel.SmoothKernel
import TauCeti.MeasureTheory.Integral.Pettis.Convex

/-!
# Pseudodifferential operators between bundles through their Schwartz kernels

Let `M` be a `σ`-compact manifold of positive dimension modelled on `ℝⁿ`, and `E`, `F` smooth
complex vector bundles of finite rank over `M`. An operator `P : Γ(E) → Γ(F)` that acts on
compactly supported sections as a continuous linear map `A` of bundle tests has a Schwartz kernel
`K_P`, a distributional section of `F ⊠ Hom(E, |Λ|)` over `M × M`
(`ContinuousLinearMap.sectionSchwartzKernelDistribution`). This file describes the
pseudodifferential operators by the smoothness of `K_P`. The kernel is *smooth near* `(x, y)` when
it agrees near `(x, y)` with the distributional section of a smooth section `k` of
`F ⊠ Hom(E, |Λ|)`, that is, when `(x, y)` lies outside the support of `K_P - k`.

* **Order `-∞`.** The operators of order `-∞` are the properly supported operators whose Schwartz
  kernel is a smooth section
  (`TauCeti.mem_sectionSmoothingPseudodifferentialOperators_iff_sectionSchwartzKernelDistribution`).
* **Off the diagonal.** The Schwartz kernel of a classical pseudodifferential operator is smooth
  near every point off the diagonal
  (`TauCeti.BundleTest.exists_notMem_dsupport_sectionPseudodifferentialKernelDistribution_sub`).
* **The classical class.** An operator is a classical pseudodifferential operator of order `m`
  exactly when it is properly supported, its Schwartz kernel is smooth off the diagonal, and its
  compressions in one covering family of trivializing charts are quantizations of classical symbols
  of order `m`
  (`TauCeti.mem_sectionClassicalPseudodifferentialOperators_iff_atlas_of_notMem_dsupport`).

The last statement is the definition of the class by a properly supported distribution kernel. It
involves no measure and no smooth kernels of cut-off operators, in contrast to
`TauCeti.mem_sectionClassicalPseudodifferentialOperators_iff_atlas_of_apply_eq_integral`.

## The argument

A smooth Schwartz kernel is the kernel of an integral operator `∫ K(x, y) (s y) dV(y)` with a smooth
family `K(x, y) : E_y → F_x` of real-linear maps, for the volume `dV` of a Riemannian metric
(`ContinuousLinearMap.exists_sectionSchwartzKernelDistribution_eq_ofSection_iff`), and `dV` has a
smooth positive density in every chart.

If `K_P` is smooth and `P` is properly supported, then, since `P` is complex-linear, the
complex-linear parts of the maps `K(x, y)` are also a smooth kernel of `P`, so `P` has order `-∞`
(`IsSectionProperlySupported.mem_sectionSmoothingPseudodifferentialOperators_of_apply_eq_integral`).
Conversely, if `P` has order `-∞`, then `f P g`, for compactly supported cutoffs `f` and `g`, has a
smooth compactly supported kernel
(`TauCeti.exists_forall_smul_apply_smul_eq_integral_of_hasCompactSupport`), so
`K_{f P g} = (f ⊗ g) K_P` is smooth. Hence `K_P` is smooth near every point, and the local
representatives glue.

Off the diagonal, the kernel of a classical operator is that of an operator of order `-∞`, by
pseudolocality. Conversely, if `K_P` is smooth off the diagonal and `f`, `g` have disjoint supports,
then `(f ⊗ g) K_P` is smooth everywhere, so `f P g` has order `-∞`; with the chart compressions this
is the criterion `TauCeti.mem_sectionClassicalPseudodifferentialOperators_of_atlas`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (Definition 18.1.20, and operators of order `-∞` as those with smooth kernels).
* R. Melrose, *Introduction to Microlocal Analysis*, §5.3.
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §8.
-/

public section

noncomputable section

open Bundle Set Filter MeasureTheory Topology
open scoped ContDiff Manifold Distributions SchwartzMap CompactConvergenceCLM

namespace TauCeti

open BundleTest BundleDistribution

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)]
  [∀ x, TopologicalSpace (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)
local notation "I₀₂" => ModelWithCorners.prod 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n)

section KernelIntegral

variable {K : ∀ x y : M, E y →ₗ[ℝ] F x}

variable [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]

omit [∀ x, Module ℝ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F I₀] in
/-- Let `u(x, y) ∈ F_x` be a smooth family. If `y ↦ u(x, y)` vanishes off a compact set `C`, then
its complex functionals are integrable. -/
private theorem integrable_apply_of_contMDiff {u : ∀ x : M, M → F x}
    (hu : ContMDiff I₀₂ ((I₀).prod 𝓘(ℝ, W)) ∞ fun p : M × M ↦ TotalSpace.mk' W p.1 (u p.1 p.2))
    {x : M} {C : Set M} (hC : IsCompact C) (h0 : ∀ y ∉ C, u x y = 0) (φ : F x →L[ℂ] ℂ) :
    Integrable (fun y ↦ φ (u x y)) μ :=
  (φ.continuous.comp ((FiberBundle.totalSpaceMk_isInducing W F x).continuous_iff.2
    (hu.continuous.comp (Continuous.prodMk_right x)))).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hC fun y hy ↦ by simp [h0 y hy])

omit [∀ x, IsScalarTower ℝ ℂ (E x)] [ContMDiffVectorBundle ∞ V E I₀]
  [ContMDiffVectorBundle ∞ W F I₀] in
/-- If the real functionals of `P s x` are given by the integrals of `K(x, y) (s y)`, for a smooth
family `K` of real-linear maps and a compactly supported section `s`, then so are the complex
functionals, and the integrands are integrable. -/
private theorem integrable_and_apply_eq_integral {s : Cₛ^∞⟮I₀; V, E⟯} (hs : IsCompact s.tsupport)
    (hK : ContMDiff I₀₂ ((I₀).prod 𝓘(ℝ, W)) ∞
      fun p : M × M ↦ TotalSpace.mk' W p.1 (K p.1 p.2 (s p.2))) {x : M}
    (hKP : ∀ φ : F x →L[ℝ] ℝ, φ (P s x) = ∫ y, φ (K x y (s y)) ∂μ) (φ : F x →L[ℂ] ℂ) :
    Integrable (fun y ↦ φ (K x y (s y))) μ ∧ φ (P s x) = ∫ y, φ (K x y (s y)) ∂μ := by
  have hi : Integrable (fun y ↦ φ (K x y (s y))) μ :=
    integrable_apply_of_contMDiff (u := fun x y ↦ K x y (s y)) hK hs
      (fun y hy ↦ by simp [s.eq_zero_of_notMem_tsupport hy]) φ
  -- Compare real and imaginary parts.
  have key (ℓ : ℂ →L[ℝ] ℝ) : ℓ (φ (P s x)) = ℓ (∫ y, φ (K x y (s y)) ∂μ) := by
    rw [← ℓ.integral_comp_comm hi]
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars'] using
      hKP (ℓ.comp (φ.restrictScalars ℝ))
  exact ⟨hi, Complex.ext (key Complex.reCLM) (key Complex.imCLM)⟩

/-- A properly supported operator that acts on compactly supported sections as the integral operator
of a smooth family of real-linear maps `K(x, y) : E_y → F_x` has order `-∞`: the complex-linear
parts of the maps `K(x, y)` are a smooth kernel of the same operator, since `P` is complex-linear.
-/
private theorem mem_sectionSmoothing_of_real_apply_eq_integral [IsManifold I₀ ∞ M]
    [FiniteDimensional ℂ V] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hP : IsSectionProperlySupported P)
    (hK : ∀ s : Cₛ^∞⟮I₀; V, E⟯, ContMDiff I₀₂ ((I₀).prod 𝓘(ℝ, W)) ∞
      fun p : M × M ↦ TotalSpace.mk' W p.1 (K p.1 p.2 (s p.2)))
    (hKP : ∀ s : Cₛ^∞⟮I₀; V, E⟯, IsCompact s.tsupport →
      ∀ (x : M) (φ : F x →L[ℝ] ℝ), φ (P s x) = ∫ y, φ (K x y (s y)) ∂μ) :
    P ∈ sectionSmoothingPseudodifferentialOperators := by
  have := FiniteDimensional.complexToReal V
  have (y : M) := VectorBundle.finiteDimensional ℝ V E y
  have (y : M) := FiberBundle.t2Space V E y
  have (y : M) := VectorBundle.isTopologicalAddGroup ℂ V E y
  have (y : M) := VectorBundle.continuousSMul ℝ V E y
  have (y : M) := VectorBundle.continuousSMul ℂ V E y
  have (x : M) := VectorBundle.isTopologicalAddGroup ℂ W F x
  have (x : M) := VectorBundle.continuousSMul ℝ W F x
  have (x : M) := VectorBundle.continuousSMul ℂ W F x
  refine hP.mem_sectionSmoothingPseudodifferentialOperators_of_apply_eq_integral (μ := μ)
    (K := fun x y ↦ (K x y).toContinuousLinearMap.complexLinearPart)
    (fun _ he ↦ hμ.exists_contDiffOn_integral_eq he) (fun t _ t' _ v ↦ ?_) fun s hs x φ ↦ ?_
  · let L : W × W →L[ℝ] W := (2⁻¹ : ℝ) • (ContinuousLinearMap.fst ℝ W W -
      (Complex.smulIEquiv W : W →L[ℝ] W).comp (ContinuousLinearMap.snd ℝ W W))
    have hK' := contMDiffOn_continuousLinearMapAt_kernel_symmL (K := fun x y ↦ K x y) hK t t'
    refine (L.contMDiff.comp_contMDiffOn ((hK' v).prodMk_space (hK' (Complex.I • v)))).congr
      fun p _ ↦ ?_
    simp [L, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  · have hs' : IsCompact (Complex.I • s).tsupport := by
      rwa [ContMDiffSection.tsupport_smul_of_normedAlgebra _ _ Complex.I_ne_zero]
    obtain ⟨hi, h⟩ := integrable_and_apply_eq_integral hs (hK s) (hKP s hs x) φ
    obtain ⟨hi', h'⟩ := integrable_and_apply_eq_integral hs' (hK _) (hKP _ hs' x) φ
    simp only [map_smul, ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply] at h' hi'
    have hi'' : Integrable (fun y ↦ Complex.I • φ (K x y (Complex.I • s y))) μ := hi'.smul Complex.I
    simp only [ContinuousLinearMap.complexLinearPart_apply, LinearMap.coe_toContinuousLinearMap',
      RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, map_sub]
    rw [integral_smul, integral_sub hi hi'', integral_smul, ← h, ← h', smul_smul,
      Complex.I_mul_I]
    module

end KernelIntegral

variable [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [FiniteDimensional ℂ W] [∀ x, IsTopologicalAddGroup (E x)] [∀ x, ContinuousSMul ℝ (E x)]
  {A : BundleTest 𝓘(ℝ, CoordinateSpace n) V E →L[ℝ] BundleTest 𝓘(ℝ, CoordinateSpace n) W F}

-- The smooth sections of `F ⊠ Hom(E, |Λ|)`, the coefficient bundle of the Schwartz kernels of
-- operators from sections of `E` to sections of `F`.
local notation "KernelSection" =>
  Cₛ^∞⟮I₀₂; ProjectiveTensor ℝ W (V →L[ℝ] ℝ), DensityBundle.KernelCoeff I₀ F E⟯

omit [∀ x, Module ℂ (E x)] [∀ x, IsScalarTower ℝ ℂ (E x)] [VectorBundle ℂ V E]
  [∀ x, Module ℂ (F x)] [∀ x, IsScalarTower ℝ ℂ (F x)] [VectorBundle ℂ W F] in
/-- For a measure with a smooth positive density, the volume of a Riemannian metric, the Schwartz
kernel of an operator between bundle tests is smooth exactly when the operator is an integral
operator with a smooth kernel. -/
private theorem exists_measure_forall_exists_eq_ofSection_iff [MeasurableSpace M] [BorelSpace M] :
    ∃ μ : Measure M, IsFiniteMeasureOnCompacts μ ∧ HasSmoothPositiveDensity (CoordinateSpace n) μ ∧
      ∀ A : BundleTest I₀ V E →L[ℝ]
          BundleTest I₀ W F,
        (∃ k : KernelSection,
          A.sectionSchwartzKernelDistribution =
            ofSection I₀₂ (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) k) ↔
        ∃ K : ∀ x y : M, E y →ₗ[ℝ] F x,
          (∀ s : Cₛ^∞⟮I₀; V, E⟯,
            ContMDiff I₀₂
              ((I₀).prod 𝓘(ℝ, W)) ∞
              fun p : M × M ↦ TotalSpace.mk' W p.1 (K p.1 p.2 (s p.2))) ∧
          ∀ (s : BundleTest I₀ V E) (x : M) (φ : F x →L[ℝ] ℝ),
            φ (A s x) = ∫ y, φ (K x y (s y)) ∂μ := by
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := I₀) (n := ⊤)
    (F := CoordinateSpace n) (E := fun x : M ↦ TangentSpace I₀ x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace I₀ x) :=
    ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle I₀ ∞ (CoordinateSpace n)
      (fun x : M ↦ TangentSpace I₀ x) :=
    Bundle.instIsContMDiffRiemannianBundle g
  have : IsContinuousRiemannianBundle (CoordinateSpace n)
      (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I₀) (n := ∞)
  exact ⟨riemannianVolume I₀ M, inferInstance,
    hasSmoothPositiveDensity_riemannianVolume,
    fun A ↦ A.exists_sectionSchwartzKernelDistribution_eq_ofSection_iff⟩

/-- If `P` has order `-∞` and acts on bundle tests as `A`, the Schwartz kernel of `A` is smooth. -/
private theorem exists_eq_ofSection_of_mem_sectionSmoothing [NeZero n]
    (hA : ∀ (s : BundleTest I₀ V E) (x : M),
      A s x = P ((ofCompactlySupported I₀ V E).symm s).val x)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    ∃ k : KernelSection,
      A.sectionSchwartzKernelDistribution = ofSection I₀₂ (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) k := by
  borelize M
  obtain ⟨μ, _, hμ, hiff⟩ := exists_measure_forall_exists_eq_ofSection_iff (M := M) (E := E)
    (F := F) (V := V) (W := W) (n := n)
  refine exists_eq_ofSection_iff_forall_exists_notMem_dsupport_sub.2 fun p₀ ↦ ?_
  -- Near `p₀`, the kernel of `P` is that of `f P g` for compactly supported cutoffs.
  obtain ⟨f, hfc, hf⟩ := (isCompact_singleton
    (x := p₀.1)).exists_contMDiffMap_one_nhds_hasCompactSupport I₀
  obtain ⟨g, hgc, hg⟩ := (isCompact_singleton
    (x := p₀.2)).exists_contMDiffMap_one_nhds_hasCompactSupport I₀
  rw [nhdsSet_singleton] at hf hg
  obtain ⟨K, hK, ⟨C, hC, hKC⟩, hKP⟩ :=
    exists_forall_smul_apply_smul_eq_integral_of_hasCompactSupport (μ := μ)
      (fun e he ↦ (hasSmoothPositiveDensity_iff.1 hμ e he).imp fun _ h ↦
        ⟨h.1, fun y hy ↦ (h.2.1 y hy).ne', h.2.2⟩) hP
      (ContMDiffMap.hasCompactSupport_ofReal.2 hfc) (ContMDiffMap.hasCompactSupport_ofReal.2 hgc)
  have hKs := contMDiff_kernel_apply hK
  have hint (s : BundleTest I₀ V E) (x : M) (φ : F x →L[ℝ] ℝ) :
      φ ((smulLeftCLM f ∘L A ∘L smulLeftCLM g) s x) = ∫ y, φ (K x y (s y)) ∂μ := by
    have := VectorBundle.continuousSMul ℂ W F x
    rw [smulLeftCLM_comp_comp_apply_eq hA]
    set s' := ((ofCompactlySupported I₀ V E).symm s).val
    refine strongDual_real_apply_eq_integral (𝕜 := ℂ) (f := fun y ↦ K x y (s' y))
      (integrable_apply_of_contMDiff (u := fun x y ↦ K x y (s' y)) (hKs s')
        (hC.image continuous_snd) fun y hy ↦ by simp [hKC x y fun h ↦ hy ⟨_, h, rfl⟩])
      (fun ψ ↦ ?_) φ
    simpa using hKP s' x ψ
  obtain ⟨k, hk⟩ := (hiff (smulLeftCLM f ∘L A ∘L smulLeftCLM g)).2
    ⟨fun x y ↦ ((K x y).restrictScalars ℝ).toLinearMap, hKs, hint⟩
  rw [ContinuousLinearMap.sectionSchwartzKernelDistribution_smulLeftCLM_comp_comp] at hk
  refine ⟨k, ?_⟩
  rw [← hk]
  refine notMem_dsupport_sub_smulLeftDualCLM ?_ _
  filter_upwards [prod_mem_nhds hf hg] with p hp
  rw [ContMDiffMap.mulProd_apply, show f p.1 = 1 from hp.1, show g p.2 = 1 from hp.2, mul_one]

/-- A properly supported operator with a smooth Schwartz kernel has order `-∞`. -/
private theorem mem_sectionSmoothing_of_eq_ofSection
    (hP : IsSectionProperlySupported P)
    (hA : ∀ (s : BundleTest I₀ V E) (x : M),
      A s x = P ((ofCompactlySupported I₀ V E).symm s).val x)
    {k : KernelSection}
    (hk : A.sectionSchwartzKernelDistribution =
      ofSection I₀₂ (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) k) :
    P ∈ sectionSmoothingPseudodifferentialOperators := by
  borelize M
  obtain ⟨μ, _, hμ, hiff⟩ := exists_measure_forall_exists_eq_ofSection_iff (M := M) (E := E)
    (F := F) (V := V) (W := W) (n := n)
  obtain ⟨K, hK, hKA⟩ := (hiff A).1 ⟨k, hk⟩
  refine mem_sectionSmoothing_of_real_apply_eq_integral hμ hP hK fun s hs x φ ↦ ?_
  have h := hKA (ofCompactlySupported I₀ V E
    ⟨s, ContMDiffSection.mem_compactlySupported.2 hs⟩) x φ
  rw [hA] at h
  simpa using h

/-- **Order `-∞` is smoothness of the Schwartz kernel.** Let `P : Γ(E) → Γ(F)` act on compactly
supported sections as the continuous linear map `A` of bundle tests. On a manifold of positive
dimension, `P` has order `-∞` exactly when it is properly supported and its Schwartz kernel is the
distributional section of a smooth section of `F ⊠ Hom(E, |Λ|)`. -/
theorem mem_sectionSmoothingPseudodifferentialOperators_iff_sectionSchwartzKernelDistribution
    [NeZero n]
    (hA : ∀ (s : BundleTest I₀ V E) (x : M),
      A s x = P ((ofCompactlySupported I₀ V E).symm s).val x) :
    P ∈ sectionSmoothingPseudodifferentialOperators ↔ IsSectionProperlySupported P ∧
      ∃ k : KernelSection,
        A.sectionSchwartzKernelDistribution = ofSection I₀₂ (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) k :=
  ⟨fun hP ↦ ⟨(mem_sectionSmoothingPseudodifferentialOperators_iff_sectionEntry.1 hP).1,
      exists_eq_ofSection_of_mem_sectionSmoothing hA hP⟩,
    fun ⟨hP, _, hk⟩ ↦ mem_sectionSmoothing_of_eq_ofSection hP hA hk⟩

namespace BundleTest

/-- **The kernel of an operator of order `-∞` is smooth**: on a manifold of positive dimension, it
is the distributional section of a smooth section of `F ⊠ Hom(E, |Λ|)`. -/
theorem exists_sectionPseudodifferentialKernelDistribution_eq_ofSection [NeZero n] {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hP' : P ∈ sectionSmoothingPseudodifferentialOperators) :
    ∃ k : KernelSection, sectionPseudodifferentialKernelDistribution hP =
      ofSection I₀₂ (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) k := by
  rw [sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution]
  exact exists_eq_ofSection_of_mem_sectionSmoothing (sectionPseudodifferentialCLM_apply hP) hP'

/-- **The kernel of a pseudodifferential operator is smooth off the diagonal.** On a manifold of
positive dimension, for `x ≠ y`, the Schwartz kernel of a classical pseudodifferential operator
agrees near `(x, y)` with the distributional section of a smooth section `k` of
`F ⊠ Hom(E, |Λ|)`. -/
theorem exists_notMem_dsupport_sectionPseudodifferentialKernelDistribution_sub [NeZero n] {m : ℝ}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) {x y : M} (hxy : x ≠ y) :
    ∃ k : KernelSection, (x, y) ∉ dsupport ⇑(sectionPseudodifferentialKernelDistribution hP -
      ofSection I₀₂ (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) k) := by
  -- Near `(x, y)` the kernel of `P` is the kernel of an operator `Q` of order `-∞`.
  obtain ⟨U, hU, Q, hQ, hPQ⟩ := exists_sectionPseudodifferentialKernelDistribution_eq_of_ne hP hxy
  obtain ⟨k, hk⟩ := exists_sectionPseudodifferentialKernelDistribution_eq_ofSection
    (mem_sectionSmoothingPseudodifferentialOperators_iff.1 hQ m) hQ
  obtain ⟨O, hOU, hO, hxO⟩ := mem_nhds_iff.1 hU
  refine ⟨k, notMem_dsupport_iff.2 ⟨O, hO, hxO, isVanishingOn_iff.2 fun Φ hΦ ↦ ?_⟩⟩
  rw [_root_.sub_apply, hPQ Φ (hΦ.trans hOU), hk, sub_self]

end BundleTest

/-- If the kernel of `P` is smooth near every point off the diagonal, `f P g` has order `-∞` for
compactly supported smooth `f` and `g` with disjoint supports. -/
private theorem smul_comp_smul_mem_sectionSmoothing_of_notMem_dsupport
    (hA : ∀ (s : BundleTest I₀ V E) (x : M),
      A s x = P ((ofCompactlySupported I₀ V E).symm s).val x)
    (hoff : ∀ x y : M, x ≠ y →
      ∃ k : KernelSection,
        (x, y) ∉ dsupport ⇑(A.sectionSchwartzKernelDistribution -
          ofSection I₀₂ (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) k))
    {f g : C^∞⟮I₀, M; 𝓘(ℝ, ℂ), ℂ⟯} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (hfg : Disjoint (tsupport f) (tsupport g)) :
    f • (P ∘ₗ (g • LinearMap.id)) ∈ sectionSmoothingPseudodifferentialOperators := by
  -- Real compactly supported cutoffs `f₁`, `g₁` with disjoint supports, equal to `1` on the
  -- supports of `f` and `g`.
  obtain ⟨O₁, O₂, hO₁, hO₂, hfO, hgO, hO⟩ := SeparatedNhds.of_isCompact_isCompact hf hg hfg
  have hcut {C O : Set M} (hC : IsCompact C) (hO : IsOpen O) (hCO : C ⊆ O) :
      ∃ χ : C^∞⟮I₀, M; ℝ⟯, EqOn χ 1 C ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O := by
    obtain ⟨χ, hχ, hχ1, hχc, hχO, -⟩ := hC.exists_contMDiff_one_nhds_tsupport_subset I₀ hO hCO
    exact ⟨⟨χ, hχ⟩, hχ1.self_of_nhdsSet, hχc, hχO⟩
  obtain ⟨f₁, hf₁, hf₁c, hf₁O⟩ := hcut hf.isCompact hO₁ hfO
  obtain ⟨g₁, hg₁, hg₁c, hg₁O⟩ := hcut hg.isCompact hO₂ hgO
  -- The kernel of `f₁ P g₁` is `(f₁ ⊗ g₁) K_P`, which is smooth near every point.
  have hQ : ContMDiffMap.ofReal f₁ • (P ∘ₗ (ContMDiffMap.ofReal g₁ • LinearMap.id)) ∈
      sectionSmoothingPseudodifferentialOperators := by
    have hsmooth : ∃ k : KernelSection,
        (smulLeftCLM f₁ ∘L A ∘L smulLeftCLM g₁).sectionSchwartzKernelDistribution =
          ofSection I₀₂ (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) k := by
      refine exists_eq_ofSection_iff_forall_exists_notMem_dsupport_sub.2 fun p ↦ ?_
      rw [ContinuousLinearMap.sectionSchwartzKernelDistribution_smulLeftCLM_comp_comp]
      by_cases hp : p.1 = p.2
      · refine ⟨0, fun h ↦ ?_⟩
        rw [show ofSection I₀₂ (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) ⇑(0 : KernelSection) = 0 from
          (congrArg _ ContMDiffSection.coe_zero).trans ofSection_zero, sub_zero] at h
        have h' := ContMDiffMap.tsupport_mulProd_subset f₁ g₁
          (dsupport_smulLeftDualCLM_subset _ _ h).2
        exact disjoint_left.1 hO (hf₁O h'.1) (hp ▸ hg₁O h'.2)
      · obtain ⟨k, hk⟩ := hoff p.1 p.2 hp
        exact ⟨_, notMem_dsupport_smulLeftDualCLM_sub_ofSection hk _⟩
    obtain ⟨k, hk⟩ := hsmooth
    exact mem_sectionSmoothing_of_eq_ofSection (isSectionProperlySupported_smul_comp_comp_smul
      (ContMDiffMap.hasCompactSupport_ofReal.2 hf₁c) (ContMDiffMap.hasCompactSupport_ofReal.2 hg₁c)
      P) (smulLeftCLM_comp_comp_apply_eq hA f₁ g₁) hk
  convert smul_mem_sectionSmoothingPseudodifferentialOperators
    (comp_smul_mem_sectionSmoothingPseudodifferentialOperators hQ g) f using 1
  -- `f f₁ = f` and `g₁ g = g`.
  ext s x
  have hf' : f * ContMDiffMap.ofReal f₁ = f := by
    rw [mul_comm, ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one (hf₁.mono (subset_tsupport f))]
  have hg' : ContMDiffMap.ofReal g₁ • g • s = g • s := by
    rw [smul_smul, ContMDiffMap.ofReal_mul_eq_self_of_eqOn_one (hg₁.mono (subset_tsupport g))]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, hg',
    ContMDiffSection.smul_apply_of_normedAlgebra, smul_smul, hf']

/-- **Classical pseudodifferential operators through their Schwartz kernels.** Let `eᵢ` be charts of
the maximal atlas of a manifold of positive dimension whose sources cover `M`, the source of each
`eᵢ` lying in the base sets of trivializations `tᵢ` of `E` and `t'ᵢ` of `F`. An operator
`P : Γ(E) → Γ(F)` is a classical pseudodifferential operator of order `m` exactly when

* it is properly supported;
* it acts on compactly supported sections as a continuous linear map `A` of bundle tests whose
  Schwartz kernel, a distributional section of `F ⊠ Hom(E, |Λ|)` over `M × M`, is smooth off the
  diagonal: near every `(x, y)` with `x ≠ y` it agrees with a smooth section `k`;
* for every `i` and all cutoffs `φ`, `ψ` in the target of `eᵢ`, the chart compression
  `u ↦ φ · t'ᵢ (P (tᵢ⁻¹ ((ψ u) ∘ eᵢ))) ∘ eᵢ⁻¹` of `P` is the quantization of a classical symbol of
  order `m` with values in `V →L[ℂ] W`. -/
theorem mem_sectionClassicalPseudodifferentialOperators_iff_atlas_of_notMem_dsupport
    [NeZero n] {m : ℝ}
    {ι : Type*} {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas I₀ ∞ M)
    {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
    {t' : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t' i)]
    (hE : ∀ i, (e i).source ⊆ (t i).baseSet) (hF : ∀ i, (e i).source ⊆ (t' i).baseSet)
    (hcover : ∀ x : M, ∃ i, x ∈ (e i).source) :
    P ∈ sectionClassicalPseudodifferentialOperators m ↔ IsSectionProperlySupported P ∧
      (∃ A : BundleTest I₀ V E →L[ℝ] BundleTest I₀ W F,
        (∀ s x, A s x = P ((ofCompactlySupported I₀ V E).symm s).val x) ∧
        ∀ x y : M, x ≠ y → ∃ k : KernelSection, (x, y) ∉ dsupport
          ⇑(A.sectionSchwartzKernelDistribution -
            ofSection I₀₂ (ProjectiveTensor ℝ W (V →L[ℝ] ℝ)) k)) ∧
      ∀ (i : ι) (φ ψ : 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)),
        ∃ a : ClassicalSymbol n V W m, ∀ (u : 𝓢(CoordinateSpace n, V)) (y : CoordinateSpace n),
          quantizeSchwartzValue a.toSymbol.coefficient u y =
            φ y • (t' i).continuousLinearMapAt ℂ ((e i).symm y)
              (P ((t i).chartCutoffSection (he i) (hE i) ψ u) ((e i).symm y)) := by
  constructor
  · intro hP
    obtain ⟨hP', -, hchart⟩ :=
      (mem_sectionClassicalPseudodifferentialOperators_iff_atlas he hE hF hcover).1 hP
    refine ⟨hP', ⟨sectionPseudodifferentialCLM P hP, sectionPseudodifferentialCLM_apply hP,
      fun x y hxy ↦ ?_⟩, hchart⟩
    rw [← sectionPseudodifferentialKernelDistribution_eq_sectionSchwartzKernelDistribution]
    exact exists_notMem_dsupport_sectionPseudodifferentialKernelDistribution_sub hP hxy
  · rintro ⟨hP, ⟨A, hA, hoff⟩, hchart⟩
    exact mem_sectionClassicalPseudodifferentialOperators_of_atlas he hE hF hcover hP
      (fun f g hf hg hfg ↦
        smul_comp_smul_mem_sectionSmoothing_of_notMem_dsupport hA hoff hf hg hfg) hchart

end TauCeti
