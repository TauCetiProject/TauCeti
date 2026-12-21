/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Dense
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor

/-!
# Classes of smooth pure tensors in `L²` sections of an external tensor product

Let `V → M` and `W → N` be smooth complex vector bundles with Hermitian fibres and continuous fibre
norms over compact manifolds, with finite measures `μ` and `ν`. A smooth section `σ` of the complex
external tensor product `V ⊠ W` over `M × N` whose values are the pure tensors
`σ (x, y) = u x ⊗ v y` of smooth sections `u` of `V` and `v` of `W` has as class in
`L²(V ⊠ W, μ ⊗ ν)` the pointwise tensor `TauCeti.LpSection.prodTmul [u] [v]` of the classes of `u`
and `v` (`ContMDiffSection.toLp_eq_prodTmul`).

The statement allows any charts on `M × N` for which `σ` is smooth: the product model, or the
Euclidean charts `TauCeti.prodEuclideanChartedSpace` for which pseudodifferential operators on
`M × N` are defined. Examples of such sections are `ContMDiffSection.externalTensorComplex`, and
its reading `ContMDiffSection.prodEuclideanChartedSpace` in Euclidean charts.

The classes `[u] ⊠ [v]` span a dense subspace of `L²(V ⊠ W, μ ⊗ ν)`
(`ContMDiffSection.dense_span_prodTmul_toLp`), since smooth sections are dense in `L²(V, μ)` and
`L²(W, ν)` and `L²(V ⊠ W, μ ⊗ ν)` is their completed Hilbert tensor product
(`TauCeti.LpSection.completedTensorProdEquiv`). So a bounded operator out of
`L²(V ⊠ W, μ ⊗ ν)` is determined by its values on these classes, and those of its properties that
pass to closed spans can be checked on them.
-/

public section

noncomputable section

open Bundle MeasureTheory TauCeti
open scoped ContDiff Manifold TensorProduct

namespace ContMDiffSection

variable {EM HM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {μ : Measure M} [IsFiniteMeasure μ]
  {EN HN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  {J : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [T2Space N] [CompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {ν : Measure N} [IsFiniteMeasure ν]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {K : ModelWithCorners ℝ EK HK} [ChartedSpace HK (M × N)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, FiniteDimensional ℂ (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContinuousFiberNorm F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, NormedAddCommGroup (W y)]
  [∀ y, InnerProductSpace ℂ (W y)] [∀ y, FiniteDimensional ℂ (W y)] [FiberBundle G W]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContinuousFiberNorm G W]

/-- **Classes of smooth pure tensors.** If a smooth section `σ` of the complex external tensor
product `V ⊠ W`, for any charts on `M × N`, is the pure tensor `σ (x, y) = u x ⊗ v y` of smooth
sections `u` of `V` and `v` of `W`, then its class in `L²(V ⊠ W, μ ⊗ ν)` is the pointwise tensor
`TauCeti.LpSection.prodTmul [u] [v]` of the classes of `u` and `v`. -/
theorem toLp_eq_prodTmul
    (u : Cₛ^∞⟮I; F, V⟯) (v : Cₛ^∞⟮J; G, W⟯)
    (σ : Cₛ^∞⟮K; ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
    (hσ : ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    toLp 2 (μ.prod ν) σ = LpSection.prodTmul (toLp 2 μ u) (toLp 2 ν v) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  rw [LpSection.ext_iff]
  filter_upwards [coeFn_toLp 2 (μ.prod ν) σ, LpSection.coeFn_prodTmul (toLp 2 μ u) (toLp 2 ν v),
    Measure.quasiMeasurePreserving_fst.ae (coeFn_toLp 2 μ u),
    Measure.quasiMeasurePreserving_snd.ae (coeFn_toLp 2 ν v)] with p h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, hσ]

/-- **Smooth pure tensors are dense.** The classes `[u] ⊠ [v]`
(`TauCeti.LpSection.prodTmul`) of the pointwise tensors of smooth sections `u` of `V` and `v` of
`W` span a dense subspace of `L²(V ⊠ W, μ ⊗ ν)`. -/
theorem dense_span_prodTmul_toLp [FiniteDimensional ℝ EM] [IsManifold I ∞ M]
    [ContMDiffVectorBundle ∞ F V I] [FiniteDimensional ℝ EN] [IsManifold J ∞ N]
    [ContMDiffVectorBundle ∞ G W J] :
    Dense (Submodule.span ℂ (Set.range fun p : Cₛ^∞⟮I; F, V⟯ × Cₛ^∞⟮J; G, W⟯ ↦
      LpSection.prodTmul (toLp 2 μ p.1) (toLp 2 ν p.2)) :
        Set (LpSection ℂ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) 2 (μ.prod ν))) := by
  -- The span is the image under the unitary `U` of the span of the pure tensors `[u] ⊗ [v]` in
  -- the completed tensor product, which is dense.
  have h := TensorProduct.dense_span_coe_tmul_of_dense_span (𝕜 := ℂ)
    (Submodule.dense_iff_topologicalClosure_eq_top.1 <|
      (denseRange_toLp 2 μ (I := I) (F := F) (E := V) ENNReal.ofNat_ne_top).mono
        Submodule.subset_span)
    (Submodule.dense_iff_topologicalClosure_eq_top.1 <|
      (denseRange_toLp 2 ν (I := J) (F := G) (E := W) ENNReal.ofNat_ne_top).mono
        Submodule.subset_span)
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at h
  set U := LpSection.completedTensorProdEquiv (𝕜 := ℂ) (F := F) (V := V) (G := G) (W := W)
    (μ := μ) (ν := ν)
  have hspan : Submodule.span ℂ (Set.range fun p : Cₛ^∞⟮I; F, V⟯ × Cₛ^∞⟮J; G, W⟯ ↦
      LpSection.prodTmul (toLp 2 μ p.1) (toLp 2 ν p.2)) =
      (Submodule.span ℂ (Set.range fun p : Cₛ^∞⟮I; F, V⟯ × Cₛ^∞⟮J; G, W⟯ ↦
        ((toLp 2 μ p.1 ⊗ₜ[ℂ] toLp 2 ν p.2 : _ ⊗[ℂ] _) : UniformSpace.Completion _))).map
        U.toLinearEquiv.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext p
    simp [U]
  rw [hspan, Submodule.map_coe]
  exact U.toHomeomorph.surjective.denseRange.dense_image U.continuous h

end ContMDiffSection
