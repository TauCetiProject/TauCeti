/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion
import TauCeti.Analysis.Distribution.SchwartzSpace.LinearEquiv
import TauCeti.Analysis.Distribution.SchwartzSpace.TensorDensity
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Topology.Algebra.Module.Span
import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Density of external tensor products in the Sobolev spaces of a product

Let `V → M` and `W → N` be smooth complex vector bundles over compact manifolds modelled on `ℝⁿ`
and `ℝᵐ`, and chart `M × N` on `ℝⁿ⁺ᵐ` by products of charts (`TauCeti.prodEuclideanChartedSpace`).
This file shows that the smooth sections of the external tensor product `V ⊠ W` with pure tensor
values `(x, y) ↦ u x ⊗ v y` span a dense subspace of the Sobolev space `H^s(M × N; V ⊠ W)` of any
chart and frame data, for every real `s`
(`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`). So a continuous linear map
on `H^s(M × N; V ⊠ W)` is determined by its values on these sections
(`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`), a bound on its values on their
finite sums bounds its operator norm
(`TauCeti.opNorm_le_of_forall_sum_toSectionChartSobolevSpace_eq_tmul`), and an operator `A ⊗ B`
given on these sections by linear maps `A` and `B` of the factors extends to
`H^s(M × N; V ⊠ W)` as soon as it is bounded on their finite sums
(`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul`).

This is how statements about operators on `M × N` that are first proved on pure tensors `u ⊠ v`
reach all of `H^s(M × N; V ⊠ W)`. For instance the amplifications `P ⊗ 1` and `1 ⊗ Q` of operators
on the factors act on pure tensors factor by factor, and the norm of `H¹(M × N)` is computed on
finite sums of pure tensors from the norms of `H¹` and `L²` of the factors.

## The argument

Smooth sections are dense in `H^s(M × N; V ⊠ W)`, so it suffices to approximate the class of one
smooth section `w`. Take chart and frame data of `V` and `W` whose chart cutoffs `ψᵢ` and `φⱼ` add
up to `1` on `M` and on `N`, and the product data of `V ⊠ W` built from them, whose product
cutoffs again add up to `1`
(`OpenPartialHomeomorph.sum_cutoffPullback_prodEuclideanCutoff_one_apply`,
`ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one`). For these data `w` is the sum of its
pieces `((χ fₐ) ∘ c) σₐ`, where `c` runs through the product charts, `χ = 1` on the support of the
product cutoff, `fₐ` is a frame coefficient of `w` read in `c` and `σₐ` is a cut-off frame section
of the product frame. The reading of the pieces in the
given data is continuous in the Schwartz function `fₐ` (`TauCeti.sectionChartSobolevPullback`),
and tensor products `g ⊗ h` of Schwartz functions span a dense subspace of the Schwartz space of
`ℝⁿ⁺ᵐ = ℝⁿ × ℝᵐ` (`SchwartzMap.dense_span_prodSMul`). For `fₐ = g ⊗ h` and a product cutoff `χ` the
piece is a pure tensor: the pullback is the product of the pullbacks of `g` and `h` to `M` and `N`
(`OpenPartialHomeomorph.complexCutoffPullback_prodEuclideanCutoff_apply`), and the cut-off frame
section of a product frame at a pure tensor `v ⊗ w` of model vectors is the tensor product of the
cut-off frame sections of the factors
(`Bundle.Trivialization.cutoffFrameSection_externalTensor_apply`).

## Main results

* `TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`: the smooth sections with
  pure tensor values span a dense subspace of `H^s(M × N; V ⊠ W)`.
* `TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`: continuous linear maps on
  `H^s(M × N; V ⊠ W)` that agree on these sections are equal.
* `TauCeti.exists_eq_sum_toSectionChartSobolevSpace_of_mem_span`: the elements of the span of
  these sections are their finite sums.
* `TauCeti.opNorm_le_of_forall_sum_toSectionChartSobolevSpace_eq_tmul`: a bound for a continuous
  linear map on `H^s(M × N; V ⊠ W)` on the finite sums of these sections bounds its operator
  norm.
* `TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul`: linear maps `A`, `B` of
  the smooth sections of the factors define a continuous linear map
  `H^s(M × N; V ⊠ W) → H^q(M × N; V' ⊠ W')`, `u ⊠ v ↦ A u ⊠ B v`, as soon as `σ ↦ ∑ₖ A uₖ ⊠ B vₖ`
  is bounded on the finite sums `σ = ∑ₖ uₖ ⊠ vₖ`.

## References

* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Chapter 51
  (`𝓢(ℝⁿ) ⊗̂ 𝓢(ℝᵐ) = 𝓢(ℝⁿ⁺ᵐ)`, so tensor products are dense in `𝓢(ℝⁿ⁺ᵐ)`).
* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds, defined through charts,
  local frames and a partition of unity).
-/

public section

noncomputable section

open Bundle Set Function TauCeti
open scoped ContDiff Manifold TensorProduct Distributions SchwartzMap BesselPotentialSpace

namespace TauCeti

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace m) N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
  [VectorBundle ℝ F V] [VectorBundle ℂ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, AddCommGroup (W y)]
  [∀ y, Module ℝ (W y)] [∀ y, Module ℂ (W y)] [∀ y, TopologicalSpace (W y)] [FiberBundle G W]
  [VectorBundle ℝ G W] [VectorBundle ℂ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + m))]
  {ι κ : Type*} [Fintype ι] [Fintype κ]
  {e : ι → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + m))}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + m)) ∞ (M × N))
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization (ProjectiveTensor ℂ F G)
    (π (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W))) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace (n + m)), M × N; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ (ProjectiveTensor ℂ F G))

omit [CompactSpace M] [CompactSpace N] in
/-- A piece `((χ₁ ⊠ χ₂) f ∘ c) σ` of a section, for a product chart `c`, a product cutoff, a
Schwartz function `f` on `ℝⁿ⁺ᵐ` and a cut-off frame section `σ` of a product frame at a pure tensor
of model vectors, lies in the closed span of the sections with pure tensor values. For `f` a tensor
product of Schwartz functions the piece has pure tensor values, and these `f` span a dense subspace
of the Schwartz space. -/
private theorem sectionChartSobolevPullback_mem_topologicalClosure_span
    {e₁ : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {e₂ : OpenPartialHomeomorph N (CoordinateSpace m)}
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N)
    (χ₁ : 𝓓(⟨e₁.target, e₁.open_target⟩, ℝ)) (χ₂ : 𝓓(⟨e₂.target, e₂.open_target⟩, ℝ))
    (t₁ : Trivialization F (π F V)) [MemTrivializationAtlas t₁]
    (t₂ : Trivialization G (π G W)) [MemTrivializationAtlas t₂]
    {ρ₁ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} (hρ₁ : tsupport ρ₁ ⊆ t₁.baseSet)
    {ρ₂ : C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯} (hρ₂ : tsupport ρ₂ ⊆ t₂.baseSet) (v : F) (w : G)
    (s : ℝ) (f : 𝓢(CoordinateSpace (n + m), ℂ)) :
    sectionChartSobolevPullback he ψ t ρ hρ b
        (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he₁ he₂)
        (e₁.prodEuclideanCutoff e₂ χ₁ χ₂)
        ((t₁.externalTensor ℂ t₂).cutoffFrameSection (ρ₁.prodEuclideanMul ρ₂)
          (Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor hρ₁ hρ₂)
          (ProjectiveTensor.mk (v ⊗ₜ[ℂ] w))) s (SchwartzMap.toBesselPotentialSpaceCLM s 2 f) ∈
      (Submodule.span ℂ (toSectionChartSobolevSpace he ψ t ρ hρ b s ''
        {σ | ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
          (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
            ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)})).topologicalClosure := by
  -- The tensor products `(g ⊗ h) ∘ Φ`, `Φ = EuclideanSpace.finAddEquivProd`, span a dense subspace.
  have hd := (SchwartzMap.compCLMOfContinuousLinearEquiv_surjective ℂ
      (EuclideanSpace.finAddEquivProd (𝕜 := ℝ) (n := n) (m := m)) (F := ℂ)).denseRange
    |>.dense_span_range_comp (ContinuousLinearMap.continuous _) SchwartzMap.dense_span_prodSMul
  refine (sectionChartSobolevPullback he ψ t ρ hρ b _ _ _ s ∘L
    SchwartzMap.toBesselPotentialSpaceCLM s 2).continuous.apply_mem_of_dense_span hd
      (Submodule.isClosed_topologicalClosure _) ?_ f
  rintro _ ⟨q, rfl⟩
  rw [ContinuousLinearMap.comp_apply, sectionChartSobolevPullback_toBesselPotentialSpaceCLM]
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, ⟨e₁.complexCutoffPullback he₁
    χ₁ (ContMDiffMap.ofContDiff q.1 (q.1.smooth ⊤)) • t₁.cutoffFrameSection ρ₁ hρ₁ v,
    e₂.complexCutoffPullback he₂ χ₂ (ContMDiffMap.ofContDiff q.2 (q.2.smooth ⊤)) •
      t₂.cutoffFrameSection ρ₂ hρ₂ w, fun p ↦ ?_⟩, rfl⟩)
  simp only [ContMDiffSection.smul_apply_of_normedAlgebra, ExternalTensor.smul_tmul_smul]
  rw [OpenPartialHomeomorph.complexCutoffPullback_prodEuclideanCutoff_apply he₁ he₂ χ₁ χ₂
    (ContMDiffMap.ofContDiff q.1 (q.1.smooth ⊤)) (ContMDiffMap.ofContDiff q.2 (q.2.smooth ⊤)) _
    fun z ↦ by simp [SchwartzMap.prodSMul_apply],
    Trivialization.cutoffFrameSection_externalTensor_apply hρ₁ hρ₂]

/-- **External tensor products are dense in the Sobolev spaces of a product.** On compact `M` and
`N`, the smooth sections `σ` of `V ⊠ W` with pure tensor values `σ (x, y) = u x ⊗ v y`, for smooth
sections `u` of `V` and `v` of `W`, span a dense subspace of the Sobolev space `H^s(M × N; V ⊠ W)`
of any chart and frame data, for every real `s`. -/
theorem dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul (s : ℝ) :
    Dense (Submodule.span ℂ (toSectionChartSobolevSpace he ψ t ρ hρ b s ''
      {σ | ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
        ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)}) :
      Set (sectionChartSobolevSpace he ψ t ρ hρ b s)) := by
  -- Chart and frame data of `V` and of `W` whose chart cutoffs add up to `1`, and cutoffs `χ₁ i`,
  -- `χ₂ j` equal to `1` on the supports of the chart cutoffs.
  obtain ⟨N₁, c₁, ψ₁, ρ₁, hψ₁, hρ₁, hρψ₁⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M) (F := F)
      (V := V)
  obtain ⟨N₂, c₂, ψ₂, ρ₂, hψ₂, hρ₂, hρψ₂⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace m) (M := N) (F := G)
      (V := W)
  obtain ⟨χ₁, hχ₁⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ₁
  obtain ⟨χ₂, hχ₂⟩ := TestFunction.exists_forall_eq_one_of_mem_tsupport (n := ⊤) ψ₂
  have he₁ (i : Fin N₁) : chartAt (CoordinateSpace n) (c₁ i) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M := IsManifold.chart_mem_maximalAtlas _
  have he₂ (j : Fin N₂) : chartAt (CoordinateSpace m) (c₂ j) ∈
      IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N := IsManifold.chart_mem_maximalAtlas _
  -- The product data of `V ⊠ W` built from them.
  have hψ (p : M × N) := OpenPartialHomeomorph.sum_cutoffPullback_prodEuclideanCutoff_one_apply he₁
    he₂ hψ₁ hψ₂ p
  have hρψ (ij : Fin N₁ × Fin N₂) :=
    ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψ₁ ij.1) (hρψ₂ ij.2)
  have hχ (ij : Fin N₁ × Fin N₂) : ∀ z ∈ tsupport
      ((chartAt (CoordinateSpace n) (c₁ ij.1)).prodEuclideanCutoff
        (chartAt (CoordinateSpace m) (c₂ ij.2)) (ψ₁ ij.1) (ψ₂ ij.2)),
      (chartAt (CoordinateSpace n) (c₁ ij.1)).prodEuclideanCutoff
        (chartAt (CoordinateSpace m) (c₂ ij.2)) (χ₁ ij.1) (χ₂ ij.2) z = 1 := fun z hz ↦ by
    have h := OpenPartialHomeomorph.tsupport_prodEuclideanCutoff_subset _ _ hz
    rw [OpenPartialHomeomorph.prodEuclideanCutoff_apply, hχ₁ _ _ h.1, hχ₂ _ _ h.2, mul_one]
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  rintro x -
  refine (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b s).induction_on x
    (Submodule.isClosed_topologicalClosure _) fun w ↦ ?_
  -- In the product data, `w` is the sum of the pieces `((χ fₐ) ∘ c) σₐ` of its chart readings `fₐ`.
  have h := sectionChartSobolevReconstruction_sectionChartReading _ _
    (fun ij ↦ (trivializationAt F V (c₁ ij.1)).externalTensor ℂ (trivializationAt G W (c₂ ij.2))) _
    (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor (hρ₁ ij.1)
      (hρ₂ ij.2))
    (ProjectiveTensor.basis (Module.finBasis ℂ F) (Module.finBasis ℂ G)) _ hψ hρψ hχ s w
  rw [sectionChartSobolevReconstruction_apply] at h
  simp only [sectionChartReading_apply, sectionChartSobolevPullback_toBesselPotentialSpaceCLM,
    ← map_sum] at h
  rw [← toSectionChartSobolevSpace_injective _ _ _ _ _ _ hψ hρψ s h, map_sum]
  refine Submodule.sum_mem _ fun ik _ ↦ ?_
  rw [← sectionChartSobolevPullback_toBesselPotentialSpaceCLM, ProjectiveTensor.basis_apply]
  exact sectionChartSobolevPullback_mem_topologicalClosure_span he ψ t ρ hρ b (he₁ ik.1.1)
    (he₂ ik.1.2) _ _ _ _ (hρ₁ ik.1.1) (hρ₂ ik.1.2) _ _ s _

/-- **Continuous linear maps on `H^s(M × N; V ⊠ W)` are determined on external tensor products.**
On compact `M` and `N`, two continuous linear maps from the Sobolev space `H^s(M × N; V ⊠ W)` into
a Hausdorff space that agree on the smooth sections `σ` with pure tensor values
`σ (x, y) = u x ⊗ v y` are equal. -/
theorem ext_toSectionChartSobolevSpace_of_forall_eq_tmul {s : ℝ} {X : Type*} [AddCommMonoid X]
    [Module ℂ X] [TopologicalSpace X] [T2Space X]
    {f g : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] X}
    (h : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
      (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
      (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) →
        f (toSectionChartSobolevSpace he ψ t ρ hρ b s σ) =
          g (toSectionChartSobolevSpace he ψ t ρ hρ b s σ)) :
    f = g :=
  ContinuousLinearMap.ext_on
    (dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul he ψ t ρ hρ b s)
    (by rintro _ ⟨σ, ⟨u, v, hσ⟩, rfl⟩; exact h σ u v hσ)

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [∀ y, Module ℝ (W y)]
  [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)] [T2Space M]
  [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space N] [CompactSpace N]
  [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N] in
/-- An element of the span of the smooth sections with pure tensor values in `H^s(M × N; V ⊠ W)`
is a finite sum `∑ₗ σₗ` of smooth sections with pure tensor values `σₗ (x, y) = uₗ x ⊗ vₗ y`. -/
theorem exists_eq_sum_toSectionChartSobolevSpace_of_mem_span {s : ℝ}
    {x : sectionChartSobolevSpace he ψ t ρ hρ b s}
    (hx : x ∈ Submodule.span ℂ (toSectionChartSobolevSpace he ψ t ρ hρ b s ''
      {σ | ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
        ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)})) :
    ∃ (k : ℕ)
      (σ : Fin k →
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
      (u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
      (v : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
      (∀ l p, σ l p = (u l p.1 ⊗ₜ[ℂ] v l p.2 : ExternalTensor ℂ V W p)) ∧
        x = ∑ l, toSectionChartSobolevSpace he ψ t ρ hρ b s (σ l) := by
  -- An element of the span is `∑ₗ cₗ σₗ`, and each `cₗ σₗ = (cₗ uₗ) ⊠ vₗ` is again a pure tensor.
  obtain ⟨k, c, g, rfl⟩ := Submodule.mem_span_set'.1 hx
  choose σ hσ hσx using fun l ↦ (g l).property
  choose u v huv using hσ
  refine ⟨k, fun l ↦ c l • σ l, fun l ↦ c l • u l, v, fun l p ↦ ?_, by simp only [map_smul, hσx]⟩
  rw [ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, huv l p,
    ContMDiffSection.coe_smul_of_normedAlgebra, Pi.smul_apply, ExternalTensor.smul_tmul']

/-- **Operator norms on `H^s(M × N; V ⊠ W)` are bounded on sums of external tensor products.**
On compact `M` and `N`, a continuous linear map `L` from the Sobolev space `H^s(M × N; V ⊠ W)` into
a seminormed space has operator norm at most `K ≥ 0` as soon as `‖L σ‖ ≤ K ‖σ‖` for every finite
sum `σ = ∑ₗ σₗ` of smooth sections `σₗ` with pure tensor values `σₗ (x, y) = uₗ x ⊗ vₗ y`. -/
theorem opNorm_le_of_forall_sum_toSectionChartSobolevSpace_eq_tmul {s : ℝ} {X : Type*}
    [SeminormedAddCommGroup X] [NormedSpace ℂ X]
    (L : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ] X) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ (k : ℕ)
      (σ : Fin k →
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
      (u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
      (v : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
      (∀ l p, σ l p = (u l p.1 ⊗ₜ[ℂ] v l p.2 : ExternalTensor ℂ V W p)) →
        ‖L (∑ l, toSectionChartSobolevSpace he ψ t ρ hρ b s (σ l))‖ ≤
          K * ‖∑ l, toSectionChartSobolevSpace he ψ t ρ hρ b s (σ l)‖) :
    ‖L‖ ≤ K := by
  refine L.opNorm_le_bound hK fun x ↦
    (dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul he ψ t ρ hρ b s).induction
      (fun x hx ↦ ?_) (isClosed_le (by fun_prop) (by fun_prop)) x
  obtain ⟨k, σ, u, v, huv, rfl⟩ :=
    exists_eq_sum_toSectionChartSobolevSpace_of_mem_span he ψ t ρ hρ b hx
  exact h k σ u v huv

/-! ### Maps of the factors on the Sobolev spaces of a product -/

section TensorMap

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)]
  [∀ x, Module ℝ (V' x)] [∀ x, Module ℂ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [VectorBundle ℂ F' V']
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  {W' : N → Type*} [TopologicalSpace (TotalSpace G' W')] [∀ y, AddCommGroup (W' y)]
  [∀ y, Module ℝ (W' y)] [∀ y, Module ℂ (W' y)] [∀ y, TopologicalSpace (W' y)]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [VectorBundle ℂ G' W']
  [VectorBundle ℝ (ProjectiveTensor ℂ F' G') (ExternalTensor ℂ V' W')]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F' G') (ExternalTensor ℂ V' W')
    𝓘(ℝ, CoordinateSpace (n + m))]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  {e' : ι' → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + m))}
  {he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + m)) ∞ (M × N)}
  {ψ' : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)}
  {t' : ι' → Trivialization (ProjectiveTensor ℂ F' G')
    (π (ProjectiveTensor ℂ F' G') (ExternalTensor ℂ V' W'))} [∀ i, MemTrivializationAtlas (t' i)]
  {ρ' : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace (n + m)), M × N; ℝ⟯}
  {hρ' : ∀ i, tsupport (ρ' i) ⊆ (t' i).baseSet} {b' : Module.Basis κ' ℂ (ProjectiveTensor ℂ F' G')}

variable {he ψ t ρ hρ b}

/-- **Maps of the factors extend to the Sobolev spaces of a product.** Let `A : Γ(V) → Γ(V')` and
`B : Γ(W) → Γ(W')` be linear maps of smooth sections over compact `M` and `N`. If, for every
finite sum of pure tensors `σ = ∑ᵢ uᵢ ⊠ vᵢ`, the section `σ' = ∑ᵢ A uᵢ ⊠ B vᵢ` satisfies

`‖σ'‖_{H^q(M × N; V' ⊠ W')} ≤ K ‖σ‖_{H^s(M × N; V ⊠ W)}`,

then there is a continuous linear map `T : H^s(M × N; V ⊠ W) → H^q(M × N; V' ⊠ W')` with
`‖T x‖ ≤ K ‖x‖` which sends every pure tensor `u ⊠ v` to `A u ⊠ B v`. It is unique
(`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`), so this is the operator `A ⊗ B` on
the Sobolev spaces. The hypothesis is only asked of finite sums: on a single pure tensor it would
not bound the operator, since the norm of a sum of pure tensors can be much smaller than the sum
of their norms. -/
theorem exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul {s q K : ℝ}
    (A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F', V'⟯)
    (B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G', W'⟯)
    (hK : ∀ (k : ℕ) (u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
      (v : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
      (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
      (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F' G',
        ExternalTensor ℂ V' W'⟯),
      (∀ p, σ p = ∑ i, (u i p.1 ⊗ₜ[ℂ] v i p.2 : ExternalTensor ℂ V W p)) →
      (∀ p, σ' p = ∑ i, (A (u i) p.1 ⊗ₜ[ℂ] B (v i) p.2 : ExternalTensor ℂ V' W' p)) →
      ‖sectionChartReading he' ψ' t' ρ' hρ' b' q σ'‖ ≤
        K * ‖sectionChartReading he ψ t ρ hρ b s σ‖) :
    ∃ T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
        sectionChartSobolevSpace he' ψ' t' ρ' hρ' b' q,
      (∀ x, ‖T x‖ ≤ K * ‖x‖) ∧
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F' G',
          ExternalTensor ℂ V' W'⟯)
        (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) →
        (∀ p, σ' p = (A u p.1 ⊗ₜ[ℂ] B v p.2 : ExternalTensor ℂ V' W' p)) →
        T (toSectionChartSobolevSpace he ψ t ρ hρ b s σ) =
          toSectionChartSobolevSpace he' ψ' t' ρ' hρ' b' q σ' := by
  classical
  -- The pure tensors `u ⊠ v` and `A u ⊠ B v` indexed by the pairs `(u, v)`, and the linear maps
  -- `e`, `f` sending a finitely supported family of coefficients to the corresponding sums.
  let τ (a : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯ :=
    (a.1.externalTensorComplex a.2).prodEuclideanChartedSpace
  let τ' (a : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) :
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F' G', ExternalTensor ℂ V' W'⟯ :=
    ((A a.1).externalTensorComplex (B a.2)).prodEuclideanChartedSpace
  let e := Finsupp.linearCombination ℂ fun a ↦ toSectionChartSobolevSpace he ψ t ρ hρ b s (τ a)
  let f := Finsupp.linearCombination ℂ fun a ↦
    toSectionChartSobolevSpace he' ψ' t' ρ' hρ' b' q (τ' a)
  have hdense : DenseRange e := by
    have hrange : Set.range e = (Submodule.span ℂ (Set.range fun a ↦
        toSectionChartSobolevSpace he ψ t ρ hρ b s (τ a)) : Set _) := by
      rw [← Finsupp.range_linearCombination, LinearMap.coe_range]
    rw [DenseRange, hrange]
    refine (dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul he ψ t ρ hρ b s).mono
      (Submodule.span_mono ?_)
    rintro _ ⟨σ, ⟨u, v, hσ⟩, rfl⟩
    refine ⟨(u, v), congrArg _ ?_⟩
    ext p
    simp [τ, hσ]
  have hbound (x) : ‖f x‖ ≤ K * ‖e x‖ := by
    let i := x.support.equivFin.symm
    simp only [e, f, Finsupp.linearCombination_apply, Finsupp.sum, ← map_smul, ← map_sum,
      LinearMap.norm_toRangeClosure]
    refine hK _ (fun j ↦ x (i j).val • (i j).val.1) (fun j ↦ (i j).val.2) _ _
      (fun p ↦ ?_) (fun p ↦ ?_)
    · rw [ContMDiffSection.coe_sum, Finset.sum_apply, ← Finset.sum_coe_sort,
        ← i.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [τ, ExternalTensor.smul_tmul']
    · rw [ContMDiffSection.coe_sum, Finset.sum_apply, ← Finset.sum_coe_sort,
        ← i.sum_comp]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [τ', ExternalTensor.smul_tmul']
  refine ⟨f.extendOfNorm e, LinearMap.norm_extendOfNorm_apply_le hdense K hbound,
    fun σ σ' u v hσ hσ' ↦ ?_⟩
  have heσ : e (Finsupp.single (u, v) 1) = toSectionChartSobolevSpace he ψ t ρ hρ b s σ := by
    simp only [e, Finsupp.linearCombination_single, one_smul]
    exact congrArg _ (ContMDiffSection.ext fun p ↦ by simp [τ, hσ])
  have hfσ : f (Finsupp.single (u, v) 1) = toSectionChartSobolevSpace he' ψ' t' ρ' hρ' b' q σ' := by
    simp only [f, Finsupp.linearCombination_single, one_smul]
    exact congrArg _ (ContMDiffSection.ext fun p ↦ by simp [τ', hσ'])
  rw [← heσ, LinearMap.extendOfNorm_eq hdense ⟨K, hbound⟩, hfσ]

end TensorMap

end TauCeti
