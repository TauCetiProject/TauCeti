/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor
import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor.Norm

/-!
# `H¹` of a product inside the partial Sobolev spaces

Let `V → M` and `W → N` be smooth complex vector bundles over compact manifolds modelled on `ℝⁿ`
and `ℝᵐ`, chart `M × N` on `ℝⁿ⁺ᵐ` by products of charts (`TauCeti.prodEuclideanChartedSpace`), and
read sections of the external tensor product `V ⊠ W` with the product data built from chart data
`(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` of `V` and `(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` of `W`. Write `Rˢ` for the chart
readings of order `s` (`TauCeti.sectionChartReading`), with values in the Hilbert sums
`⨁ᵢₖ Hˢ(ℝⁿ)` and `⨁ⱼₗ Hˢ(ℝᵐ)`, and `⊗̂` for the completed Hilbert tensor product.

On a finite sum `w = ∑ₐ uₐ ⊠ vₐ` of external tensor products of smooth sections, the norm of the
Sobolev space `H¹(M × N; V ⊠ W)` satisfies

`‖w‖²_{H¹} + ‖w‖²_{H⁰} = ‖∑ₐ R¹ uₐ ⊗ R⁰ vₐ‖² + ‖∑ₐ R⁰ uₐ ⊗ R¹ vₐ‖²`

(`TauCeti.norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul`). Such sums
are dense in `H¹(M × N; V ⊠ W)`
(`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`), so the two partial
readings `∑ₐ uₐ ⊠ vₐ ↦ ∑ₐ R¹ uₐ ⊗ R⁰ vₐ` and `∑ₐ uₐ ⊠ vₐ ↦ ∑ₐ R⁰ uₐ ⊗ R¹ vₐ` extend to
continuous linear maps

`J₁ : H¹(M × N; V ⊠ W) → (⨁ᵢₖ H¹(ℝⁿ)) ⊗̂ (⨁ⱼₗ H⁰(ℝᵐ))` and
`J₂ : H¹(M × N; V ⊠ W) → (⨁ᵢₖ H⁰(ℝⁿ)) ⊗̂ (⨁ⱼₗ H¹(ℝᵐ))`

(`TauCeti.sectionChartSobolevToPartialFst`, `TauCeti.sectionChartSobolevToPartialSnd`). This file
shows:

* **Values.** On an external tensor product `u ⊠ v` of smooth sections, `J₁` and `J₂` are
  `R¹ u ⊗ R⁰ v` and `R⁰ u ⊗ R¹ v`
  (`TauCeti.sectionChartSobolevToPartialFst_toSectionChartSobolevSpace`,
  `TauCeti.sectionChartSobolevToPartialSnd_toSectionChartSobolevSpace`).
* **Compatibility.** Followed by the inclusions `H¹ ⊆ H⁰` in the first and in the second factor,
  `J₁` and `J₂` give the same vector of `(⨁ᵢₖ H⁰(ℝⁿ)) ⊗̂ (⨁ⱼₗ H⁰(ℝᵐ))`
  (`TauCeti.rTensorCompletion_comp_sectionChartSobolevToPartialFst`). So `J₁ w` and `J₂ w` are
  the two partial readings of one vector, which lies in both partial Sobolev spaces.
* **The norm identity.** For every `w ∈ H¹(M × N; V ⊠ W)`,
  `‖J₁ w‖² + ‖J₂ w‖² = ‖w‖²_{H¹} + ‖w‖²_{H⁰}`
  (`norm_sectionChartSobolevToPartialFst_sq_add_norm_sectionChartSobolevToPartialSnd_sq` in the
  namespace `TauCeti`).
* **Closed embedding.** Hence `w ↦ (J₁ w, J₂ w)` is a closed embedding
  (`TauCeti.isClosedEmbedding_sectionChartSobolevToPartialFst_prod`).

Read in the Hilbert sums of chart readings, this embeds `H¹(M × N; V ⊠ W)` as a closed subspace of
the intersection `(H¹ ⊗̂ L²) ∩ (L² ⊗̂ H¹)` of the two partial Sobolev spaces built from these
Hilbert sums, with the norm of the intersection up to the `L²` norm. It is a step towards comparing
the `H¹` space of a product, on which the classical pseudodifferential operators of `M × N` act,
with the domain of an external product `D_P ⊗ 1 + Γ ⊗ D_Q` of first-order elliptic operators
(`TauCeti.IsSectionClassicalElliptic.mem_domain_gradedTensorSum_hermitianDilation_iff`). That domain
is an intersection of partial Sobolev spaces in a different space: the completed tensor product of
the sums `L²(E) ⊕ L²(F)` and `L²(E₂) ⊕ L²(F₂)` of the `L²` spaces of sections of the bundles of the
two operators, into which the Sobolev spaces of sections such as `H¹(M; E)` map. This file does not
identify the intersection in the Hilbert sums of chart readings with that domain, and does not show
that every vector of the intersection comes from `H¹(M × N; V ⊠ W)`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the external product of elliptic operators on `V ⊠ W` over `M × N`).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §II.4 (tensor products of Hilbert spaces).
-/

public section

noncomputable section

open Bundle Set TauCeti UniformSpace
open scoped ContDiff Manifold TensorProduct Distributions BesselPotentialSpace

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
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + m))]

/-- The external tensor product `u ⊗ v ↦ ((x, y) ↦ u x ⊗ v y)` of smooth sections
(`ContMDiffSection.externalTensorComplexₗ`), read in the Euclidean charts of `M × N`. -/
private def externalTensorLinearMap :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ ⊗[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯ where
  toFun z := (ContMDiffSection.externalTensorComplexₗ z).prodEuclideanChartedSpace
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + m))] in
private theorem externalTensorLinearMap_tmul_apply (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) (p : M × N) :
    externalTensorLinearMap (u ⊗ₜ[ℂ] v) p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p) := by
  simp [externalTensorLinearMap]

variable {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
  {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ F)
  {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace m)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace m) ∞ N)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization G (π G W)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace m), N; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ G)

/-- The element `∑ₐ uₐ ⊠ vₐ` of `H^s(M × N; V ⊠ W)`, for the product data, of an element
`∑ₐ uₐ ⊗ vₐ` of the algebraic tensor product of the spaces of smooth sections. -/
private def prodReading (s : ℝ) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ ⊗[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →ₗ[ℂ]
      sectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') s :=
  toSectionChartSobolevSpace _ _ _ _ _ _ s ∘ₗ externalTensorLinearMap

/-- The first partial reading `∑ₐ uₐ ⊗ vₐ ↦ ∑ₐ R¹ uₐ ⊗ R⁰ vₐ`. -/
private def partialFst :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ ⊗[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →ₗ[ℂ]
      Completion ((PiLp 2 fun _ : ι × κ ↦ H^{(1 : ℝ)}(CoordinateSpace n)) ⊗[ℂ]
        (PiLp 2 fun _ : ι' × κ' ↦ H^{(0 : ℝ)}(CoordinateSpace m))) :=
  Completion.toComplₗᵢ.toLinearMap ∘ₗ
    TensorProduct.map (sectionChartReading he ψ t ρ hρ b 1) (sectionChartReading he' φ t' χ hχ b' 0)

/-- The second partial reading `∑ₐ uₐ ⊗ vₐ ↦ ∑ₐ R⁰ uₐ ⊗ R¹ vₐ`. -/
private def partialSnd :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ ⊗[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →ₗ[ℂ]
      Completion ((PiLp 2 fun _ : ι × κ ↦ H^{(0 : ℝ)}(CoordinateSpace n)) ⊗[ℂ]
        (PiLp 2 fun _ : ι' × κ' ↦ H^{(1 : ℝ)}(CoordinateSpace m))) :=
  Completion.toComplₗᵢ.toLinearMap ∘ₗ
    TensorProduct.map (sectionChartReading he ψ t ρ hρ b 0) (sectionChartReading he' φ t' χ hχ b' 1)

/-- The norm identity `‖w‖²_{H¹} + ‖w‖²_{H⁰} = ‖∑ₐ R¹ uₐ ⊗ R⁰ vₐ‖² + ‖∑ₐ R⁰ uₐ ⊗ R¹ vₐ‖²` of
`TauCeti.norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul`, for an element
`∑ₐ uₐ ⊗ vₐ` of the algebraic tensor product and `w = ∑ₐ uₐ ⊠ vₐ`. -/
private theorem norm_partialFst_sq_add_norm_partialSnd_sq
    (z : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ ⊗[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) :
    ‖partialFst he ψ t ρ hρ b he' φ t' χ hχ b' z‖ ^ 2 +
        ‖partialSnd he ψ t ρ hρ b he' φ t' χ hχ b' z‖ ^ 2 =
      ‖prodReading he ψ t ρ hρ b he' φ t' χ hχ b' 1 z‖ ^ 2 +
        ‖prodReading he ψ t ρ hρ b he' φ t' χ hχ b' 0 z‖ ^ 2 := by
  obtain ⟨k, u, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  have h := norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul he ψ t ρ hρ b
    he' φ t' χ hχ b' Finset.univ u v (fun a ↦ externalTensorLinearMap (u a ⊗ₜ[ℂ] v a))
    fun a _ p ↦ externalTensorLinearMap_tmul_apply (u a) (v a) p
  simp only [partialFst, partialSnd, prodReading, LinearMap.comp_apply,
    LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map, LinearMap.norm_toRangeClosure]
  simp only [map_sum, TensorProduct.map_tmul] at h ⊢
  exact h.symm

/-- Both partial readings are bounded by twice the `H¹` norm on `M × N`. -/
private theorem norm_partialFst_le_and_norm_partialSnd_le
    (z : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ ⊗[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) :
    ‖partialFst he ψ t ρ hρ b he' φ t' χ hχ b' z‖ ≤
        2 * ‖prodReading he ψ t ρ hρ b he' φ t' χ hχ b' 1 z‖ ∧
      ‖partialSnd he ψ t ρ hρ b he' φ t' χ hχ b' z‖ ≤
        2 * ‖prodReading he ψ t ρ hρ b he' φ t' χ hχ b' 1 z‖ := by
  obtain ⟨k, u, v, rfl⟩ := TensorProduct.exists_sum_tmul_eq z
  have hσ : ∀ p, externalTensorLinearMap (∑ a, u a ⊗ₜ[ℂ] v a) p =
      ∑ a, (u a p.1 ⊗ₜ[ℂ] v a p.2 : ExternalTensor ℂ V W p) := fun p ↦ by
    simp only [map_sum, ContMDiffSection.coe_sum, Finset.sum_apply,
      externalTensorLinearMap_tmul_apply]
  simp only [partialFst, partialSnd, prodReading, LinearMap.comp_apply,
    LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map, LinearMap.norm_toRangeClosure]
  generalize externalTensorLinearMap (∑ a, u a ⊗ₜ[ℂ] v a) = σ at hσ ⊢
  simp only [map_sum, TensorProduct.map_tmul]
  exact ⟨norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_left he ψ t ρ hρ b he' φ t' χ hχ b'
      Finset.univ u v hσ,
    norm_sum_tmul_le_two_mul_norm_sectionChartReading_one_right he ψ t ρ hρ b he' φ t' χ hχ b'
      Finset.univ u v hσ⟩

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

/-- The elements `∑ₐ uₐ ⊠ vₐ` are dense in `H^s(M × N; V ⊠ W)`
(`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`). -/
private theorem denseRange_prodReading (s : ℝ) :
    DenseRange (prodReading he ψ t ρ hρ b he' φ t' χ hχ b' s) := by
  refine (dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul _ _ _ _ _ _ s).mono ?_
  rintro _ hx
  obtain ⟨z, rfl⟩ := LinearMap.mem_range.1 <|
    (Submodule.span_le (p := LinearMap.range (prodReading he ψ t ρ hρ b he' φ t' χ hχ b' s))).2 (by
      rintro _ ⟨σ, ⟨u, v, hσ⟩, rfl⟩
      refine ⟨u ⊗ₜ[ℂ] v, ?_⟩
      simp only [prodReading, LinearMap.comp_apply]
      congr 1
      ext p
      rw [externalTensorLinearMap_tmul_apply, hσ]) hx
  exact Set.mem_range_self z

/-- **The first partial reading of `H¹(M × N; V ⊠ W)`.** On compact `M` and `N`, read sections of
`V ⊠ W` with the product data of chart data `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` of `V` and
`(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` of `W`. The continuous linear map
`J₁ : H¹(M × N; V ⊠ W) → (⨁ᵢₖ H¹(ℝⁿ)) ⊗̂ (⨁ⱼₗ H⁰(ℝᵐ))` sending every finite sum
`∑ₐ uₐ ⊠ vₐ` of external tensor products of smooth sections to `∑ₐ R¹ uₐ ⊗ R⁰ vₐ`, where `Rˢ` are
the chart readings of order `s` (`TauCeti.sectionChartReading`). It is the extension by continuity
from these sums, which are dense; its values on them are
`TauCeti.sectionChartSobolevToPartialFst_toSectionChartSobolevSpace`. -/
def sectionChartSobolevToPartialFst :
    sectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 1 →L[ℂ]
    Completion ((PiLp 2 fun _ : ι × κ ↦ H^{(1 : ℝ)}(CoordinateSpace n)) ⊗[ℂ]
      (PiLp 2 fun _ : ι' × κ' ↦ H^{(0 : ℝ)}(CoordinateSpace m))) :=
  (partialFst he ψ t ρ hρ b he' φ t' χ hχ b').extendOfNorm
    (prodReading he ψ t ρ hρ b he' φ t' χ hχ b' 1)

/-- **The second partial reading of `H¹(M × N; V ⊠ W)`.** On compact `M` and `N`, read sections of
`V ⊠ W` with the product data of chart data `(eᵢ, ψᵢ, tᵢ, ρᵢ, b)` of `V` and
`(e'ⱼ, φⱼ, t'ⱼ, χⱼ, b')` of `W`. The continuous linear map
`J₂ : H¹(M × N; V ⊠ W) → (⨁ᵢₖ H⁰(ℝⁿ)) ⊗̂ (⨁ⱼₗ H¹(ℝᵐ))` sending every finite sum
`∑ₐ uₐ ⊠ vₐ` of external tensor products of smooth sections to `∑ₐ R⁰ uₐ ⊗ R¹ vₐ`, where `Rˢ` are
the chart readings of order `s` (`TauCeti.sectionChartReading`). It is the extension by continuity
from these sums, which are dense; its values on them are
`TauCeti.sectionChartSobolevToPartialSnd_toSectionChartSobolevSpace`. -/
def sectionChartSobolevToPartialSnd :
    sectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 1 →L[ℂ]
    Completion ((PiLp 2 fun _ : ι × κ ↦ H^{(0 : ℝ)}(CoordinateSpace n)) ⊗[ℂ]
      (PiLp 2 fun _ : ι' × κ' ↦ H^{(1 : ℝ)}(CoordinateSpace m))) :=
  (partialSnd he ψ t ρ hρ b he' φ t' χ hχ b').extendOfNorm
    (prodReading he ψ t ρ hρ b he' φ t' χ hχ b' 1)

private theorem sectionChartSobolevToPartialFst_prodReading
    (z : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ ⊗[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) :
    sectionChartSobolevToPartialFst he ψ t ρ hρ b he' φ t' χ hχ b'
        (prodReading he ψ t ρ hρ b he' φ t' χ hχ b' 1 z) =
      partialFst he ψ t ρ hρ b he' φ t' χ hχ b' z :=
  LinearMap.extendOfNorm_eq (denseRange_prodReading he ψ t ρ hρ b he' φ t' χ hχ b' 1)
    ⟨2, fun z ↦ (norm_partialFst_le_and_norm_partialSnd_le he ψ t ρ hρ b he' φ t' χ hχ b' z).1⟩ z

private theorem sectionChartSobolevToPartialSnd_prodReading
    (z : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ ⊗[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) :
    sectionChartSobolevToPartialSnd he ψ t ρ hρ b he' φ t' χ hχ b'
        (prodReading he ψ t ρ hρ b he' φ t' χ hχ b' 1 z) =
      partialSnd he ψ t ρ hρ b he' φ t' χ hχ b' z :=
  LinearMap.extendOfNorm_eq (denseRange_prodReading he ψ t ρ hρ b he' φ t' χ hχ b' 1)
    ⟨2, fun z ↦ (norm_partialFst_le_and_norm_partialSnd_le he ψ t ρ hρ b he' φ t' χ hχ b' z).2⟩ z

/-- **The first partial reading of an external tensor product.** If a smooth section `σ` of
`V ⊠ W` is `σ (x, y) = u x ⊗ v y`, the first partial reading of its element of
`H¹(M × N; V ⊠ W)` is `R¹ u ⊗ R⁰ v`. -/
theorem sectionChartSobolevToPartialFst_toSectionChartSobolevSpace
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    (hσ : ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) :
    sectionChartSobolevToPartialFst he ψ t ρ hρ b he' φ t' χ hχ b'
        (toSectionChartSobolevSpace (fun ij : ι × ι' ↦
            OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hχ ij.2))
          (ProjectiveTensor.basis b b') 1 σ) =
      ↑(sectionChartReading he ψ t ρ hρ b 1 u ⊗ₜ[ℂ] sectionChartReading he' φ t' χ hχ b' 0 v) := by
  obtain rfl : σ = externalTensorLinearMap (u ⊗ₜ[ℂ] v) := by
    ext p
    rw [hσ, externalTensorLinearMap_tmul_apply]
  exact (sectionChartSobolevToPartialFst_prodReading he ψ t ρ hρ b he' φ t' χ hχ b' _).trans
    (by simp [partialFst])

/-- **The second partial reading of an external tensor product.** If a smooth section `σ` of
`V ⊠ W` is `σ (x, y) = u x ⊗ v y`, the second partial reading of its element of
`H¹(M × N; V ⊠ W)` is `R⁰ u ⊗ R¹ v`. -/
theorem sectionChartSobolevToPartialSnd_toSectionChartSobolevSpace
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯} {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    (hσ : ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) :
    sectionChartSobolevToPartialSnd he ψ t ρ hρ b he' φ t' χ hχ b'
        (toSectionChartSobolevSpace (fun ij : ι × ι' ↦
            OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hχ ij.2))
          (ProjectiveTensor.basis b b') 1 σ) =
      ↑(sectionChartReading he ψ t ρ hρ b 0 u ⊗ₜ[ℂ] sectionChartReading he' φ t' χ hχ b' 1 v) := by
  obtain rfl : σ = externalTensorLinearMap (u ⊗ₜ[ℂ] v) := by
    ext p
    rw [hσ, externalTensorLinearMap_tmul_apply]
  exact (sectionChartSobolevToPartialSnd_prodReading he ψ t ρ hρ b he' φ t' χ hχ b' _).trans
    (by simp [partialSnd])

/-- **The first partial reading is determined by its values on external tensor products.** A
continuous linear map on `H¹(M × N; V ⊠ W)` is the first partial reading if and only if it sends
the element of every smooth section `σ (x, y) = u x ⊗ v y` to `R¹ u ⊗ R⁰ v`. -/
theorem eq_sectionChartSobolevToPartialFst_iff
    {L : sectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 1 →L[ℂ]
      Completion ((PiLp 2 fun _ : ι × κ ↦ H^{(1 : ℝ)}(CoordinateSpace n)) ⊗[ℂ]
        (PiLp 2 fun _ : ι' × κ' ↦ H^{(0 : ℝ)}(CoordinateSpace m)))} :
    L = sectionChartSobolevToPartialFst he ψ t ρ hρ b he' φ t' χ hχ b' ↔
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
        (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) →
          L (toSectionChartSobolevSpace (fun ij : ι × ι' ↦
              OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
            (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
            (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
            (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
            (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
              (hρ ij.1) (hχ ij.2))
            (ProjectiveTensor.basis b b') 1 σ) =
            ↑(sectionChartReading he ψ t ρ hρ b 1 u ⊗ₜ[ℂ]
              sectionChartReading he' φ t' χ hχ b' 0 v) :=
  ⟨fun h _ _ _ hσ ↦
      h ▸ sectionChartSobolevToPartialFst_toSectionChartSobolevSpace he ψ t ρ hρ b he' φ t' χ hχ b'
        hσ,
    fun h ↦ ext_toSectionChartSobolevSpace_of_forall_eq_tmul _ _ _ _ _ _ fun σ _ _ hσ ↦
      (h σ _ _ hσ).trans <|
        (sectionChartSobolevToPartialFst_toSectionChartSobolevSpace he ψ t ρ hρ b he' φ t' χ hχ b'
          hσ).symm⟩

/-- **The second partial reading is determined by its values on external tensor products.** A
continuous linear map on `H¹(M × N; V ⊠ W)` is the second partial reading if and only if it sends
the element of every smooth section `σ (x, y) = u x ⊗ v y` to `R⁰ u ⊗ R¹ v`. -/
theorem eq_sectionChartSobolevToPartialSnd_iff
    {L : sectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 1 →L[ℂ]
      Completion ((PiLp 2 fun _ : ι × κ ↦ H^{(0 : ℝ)}(CoordinateSpace n)) ⊗[ℂ]
        (PiLp 2 fun _ : ι' × κ' ↦ H^{(1 : ℝ)}(CoordinateSpace m)))} :
    L = sectionChartSobolevToPartialSnd he ψ t ρ hρ b he' φ t' χ hχ b' ↔
      ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯)
        (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
        (∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) →
          L (toSectionChartSobolevSpace (fun ij : ι × ι' ↦
              OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
            (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
            (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
            (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
            (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
              (hρ ij.1) (hχ ij.2))
            (ProjectiveTensor.basis b b') 1 σ) =
            ↑(sectionChartReading he ψ t ρ hρ b 0 u ⊗ₜ[ℂ]
              sectionChartReading he' φ t' χ hχ b' 1 v) :=
  ⟨fun h _ _ _ hσ ↦
      h ▸ sectionChartSobolevToPartialSnd_toSectionChartSobolevSpace he ψ t ρ hρ b he' φ t' χ hχ b'
        hσ,
    fun h ↦ ext_toSectionChartSobolevSpace_of_forall_eq_tmul _ _ _ _ _ _ fun σ _ _ hσ ↦
      (h σ _ _ hσ).trans <|
        (sectionChartSobolevToPartialSnd_toSectionChartSobolevSpace he ψ t ρ hρ b he' φ t' χ hχ b'
          hσ).symm⟩

/-- **The two partial readings read the same vector.** Followed by the inclusion `H¹ ⊆ H⁰` in its
first factor, the first partial reading of `H¹(M × N; V ⊠ W)` is the second partial reading
followed by the inclusion `H¹ ⊆ H⁰` in its second factor: both send `∑ₐ uₐ ⊠ vₐ` to
`∑ₐ R⁰ uₐ ⊗ R⁰ vₐ` in `(⨁ᵢₖ H⁰(ℝⁿ)) ⊗̂ (⨁ⱼₗ H⁰(ℝᵐ))`. -/
theorem rTensorCompletion_comp_sectionChartSobolevToPartialFst :
    (PiLp.piMap 2 fun _ : ι × κ ↦ BesselPotentialSpace.inclusion
        (zero_le_one' ℝ) (E := CoordinateSpace n)).rTensorCompletion
          (PiLp 2 fun _ : ι' × κ' ↦ H^{(0 : ℝ)}(CoordinateSpace m)) ∘L
        sectionChartSobolevToPartialFst he ψ t ρ hρ b he' φ t' χ hχ b' =
      (PiLp.piMap 2 fun _ : ι' × κ' ↦ BesselPotentialSpace.inclusion
        (zero_le_one' ℝ) (E := CoordinateSpace m)).lTensorCompletion
          (PiLp 2 fun _ : ι × κ ↦ H^{(0 : ℝ)}(CoordinateSpace n)) ∘L
        sectionChartSobolevToPartialSnd he ψ t ρ hρ b he' φ t' χ hχ b' :=
  ext_toSectionChartSobolevSpace_of_forall_eq_tmul _ _ _ _ _ _ fun _ _ _ hσ ↦ by
    simp only [ContinuousLinearMap.comp_apply,
      sectionChartSobolevToPartialFst_toSectionChartSobolevSpace he ψ t ρ hρ b he' φ t' χ hχ b' hσ,
      sectionChartSobolevToPartialSnd_toSectionChartSobolevSpace he ψ t ρ hρ b he' φ t' χ hχ b' hσ,
      ContinuousLinearMap.rTensorCompletion_tmul, ContinuousLinearMap.lTensorCompletion_tmul,
      piMap_inclusion_sectionChartReading]

/-- **The norm identity for the partial readings.** On compact `M` and `N`, for every `w` of
`H¹(M × N; V ⊠ W)`, read with the product data,

`‖J₁ w‖² + ‖J₂ w‖² = ‖w‖²_{H¹} + ‖w‖²_{H⁰}`

for the first and second partial readings `J₁` and `J₂` and the inclusion `H¹ ⊆ H⁰`. On finite sums
of external tensor products of smooth sections this is
`TauCeti.norm_sectionChartReading_one_sq_add_norm_zero_sq_of_forall_apply_eq_tmul`. -/
theorem norm_sectionChartSobolevToPartialFst_sq_add_norm_sectionChartSobolevToPartialSnd_sq
    (w : sectionChartSobolevSpace (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2))
      (ProjectiveTensor.basis b b') 1) :
    ‖sectionChartSobolevToPartialFst he ψ t ρ hρ b he' φ t' χ hχ b' w‖ ^ 2 +
        ‖sectionChartSobolevToPartialSnd he ψ t ρ hρ b he' φ t' χ hχ b' w‖ ^ 2 =
      ‖w‖ ^ 2 + ‖sectionChartSobolevInclusion _ _ _ _ _ _ zero_le_one w‖ ^ 2 := by
  refine (denseRange_prodReading he ψ t ρ hρ b he' φ t' χ hχ b' 1).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun z ↦ ?_
  rw [sectionChartSobolevToPartialFst_prodReading, sectionChartSobolevToPartialSnd_prodReading,
    norm_partialFst_sq_add_norm_partialSnd_sq]
  simp [prodReading]

/-- **`H¹(M × N; V ⊠ W)` is a closed subspace of the pairs of partial readings.** On compact `M` and
`N`, the map `w ↦ (J₁ w, J₂ w)` sending an element of `H¹(M × N; V ⊠ W)`, read with the product
data, to its first and second partial readings is a closed embedding: by the norm identity
`‖J₁ w‖² + ‖J₂ w‖² = ‖w‖²_{H¹} + ‖w‖²_{H⁰}`, it does not decrease norms by more than a fixed
factor. -/
theorem isClosedEmbedding_sectionChartSobolevToPartialFst_prod :
    Topology.IsClosedEmbedding
      ((sectionChartSobolevToPartialFst he ψ t ρ hρ b he' φ t' χ hχ b').prod
        (sectionChartSobolevToPartialSnd he ψ t ρ hρ b he' φ t' χ hχ b')) := by
  set J₁ := sectionChartSobolevToPartialFst he ψ t ρ hρ b he' φ t' χ hχ b'
  set J₂ := sectionChartSobolevToPartialSnd he ψ t ρ hρ b he' φ t' χ hχ b'
  refine ((J₁.prod J₂).antilipschitz_of_bound (K := 2) fun w ↦ ?_).isClosedEmbedding
    (J₁.prod J₂).uniformContinuous
  have h := norm_sectionChartSobolevToPartialFst_sq_add_norm_sectionChartSobolevToPartialSnd_sq
    he ψ t ρ hρ b he' φ t' χ hχ b' w
  have h₁ : ‖J₁ w‖ ≤ ‖(J₁ w, J₂ w)‖ := norm_fst_le (J₁ w, J₂ w)
  have h₂ : ‖J₂ w‖ ≤ ‖(J₁ w, J₂ w)‖ := norm_snd_le (J₁ w, J₂ w)
  have ha := norm_nonneg (J₁ w)
  have hb := norm_nonneg (J₂ w)
  have hx := norm_nonneg w
  rw [ContinuousLinearMap.prod_apply, NNReal.coe_ofNat]
  -- The norms are atoms for `nlinarith`.
  generalize ‖J₁ w‖ = a at *
  generalize ‖J₂ w‖ = a' at *
  generalize ‖(J₁ w, J₂ w)‖ = c at *
  generalize ‖w‖ = x at *
  generalize ‖sectionChartSobolevInclusion _ _ _ _ _ _ zero_le_one w‖ = d at *
  nlinarith [mul_le_mul h₁ h₁ ha (ha.trans h₁), mul_le_mul h₂ h₂ hb (hb.trans h₂), sq_nonneg d]

end TauCeti
