/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Extend
public import
  TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum.ProductSobolev
import TauCeti.Analysis.InnerProductSpace.Spectral.BlockSum
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor

/-!
# The graph space of `D_P ⊗ 1 + Γ ⊗ D_Q` is `H¹(M × N)`

Let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators
of order `1` between Hermitian bundles over compact manifolds `M` and `N`, with elliptic classical
formal adjoints `P'` and `Q'`, and let `D = D_P ⊗ 1 + Γ ⊗ D_Q` be the graded tensor sum of the
Hermitian dilations of their realizations on `(L²(E) ⊕ L²(F)) ⊗̂ (L²(E₂) ⊕ L²(F₂))`
(`HilbertBasis.gradedTensorSum`). This file identifies the graph space of `D`, its domain with the
graph norm, with the product of the Sobolev spaces `H¹(M × N)` of the four blocks `E ⊠ E₂`,
`F ⊠ F₂`, `F ⊠ E₂` and `E ⊠ F₂`, read in the product charts of `M × N`. The continuous linear
equivalence `graphSpaceGradedTensorSumEquivSectionChartSobolevSpace` (in the namespace
`TauCeti.IsSectionClassicalElliptic`) sends the graph vector of a pure tensor `(f₀, f₁) ⊗ (g₀, g₁)`
of smooth sections to its four blocks `(f₀ ⊠ g₀, f₁ ⊠ g₁, f₁ ⊠ g₀, f₀ ⊠ g₁)`
(`graphSpaceGradedTensorSumEquivSectionChartSobolevSpace_toGraphSpace`, and
`graphSpaceGradedTensorSumEquivSectionChartSobolevSpace_symm_apply` for its inverse). Since these
pure tensors span a core of `D`, this determines the equivalence. Composed with its inverse, an
operator bounded from `H¹(M × N)` to `L²`, such as a classical operator of order `1` on `M × N`,
becomes bounded on the graph space of `D`.

## The argument

On the finite sums of pure tensors of smooth sections, which form a core of `D`
(`TauCeti.IsSectionClassicalElliptic.hasCore_gradedTensorSum_hermitianDilation`), the graph norm
of `D` and the norm of the four blocks in `H¹(M × N)` bound each other
(`exists_pos_forall_norm_sectionChartReading_sq_le_and_le_gradedTensorSum_hermitianDilation` in
the namespace `TauCeti.IsSectionClassicalElliptic`). Both families are dense: the first in the
graph space, because it is a core, and the second in the product of the four Sobolev spaces,
because each block alone contains the sections of the external tensor product with pure tensor
values, which span a dense subspace
(`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`). The two-sided bound then
extends to an isomorphism (Mathlib's `LinearEquiv.extend`, applied to the identity of the
combinations). Formally, both families are indexed by the finitely supported combinations of
quadruples `((f₀, f₁), (g₀, g₁))` of smooth sections.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the product `D_P ⊗ 1 + Γ ⊗ D_Q` of two elliptic operators on `M × N`).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics I: Functional Analysis*, Academic
  Press, 1980, §VIII.10 (tensor products of unbounded operators).
-/

public section

noncomputable section

open Bundle MeasureTheory OpenPartialHomeomorph UniformSpace
open scoped ContDiff Manifold Distributions InnerProductSpace LinearPMap TensorProduct
  BesselPotentialSpace

namespace TauCeti

/-! ### External tensor products of pairs of sections in `H¹(M × N)` -/

section Pair

variable {n m : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace m) N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, NormedAddCommGroup (W y)]
  [∀ y, InnerProductSpace ℂ (W y)] [FiberBundle G W] [VectorBundle ℂ G W]

attribute [local instance] prodEuclideanChartedSpace

/-- The external tensor product `(x, y) ↦ u x ⊗ v y` of smooth sections, a smooth section of
`V ⊠ W` for the product charts. -/
private def extTensor (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) :
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯ :=
  (u.externalTensorComplex v).prodEuclideanChartedSpace

private theorem extTensor_apply (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) (p : M × N) :
    extTensor u v p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p) := by
  rw [extTensor, ContMDiffSection.prodEuclideanChartedSpace_apply,
    ContMDiffSection.externalTensorComplex_apply]

/-- A section with pure tensor values `σ (x, y) = u x ⊗ v y` is `extTensor u v`. -/
private theorem eq_extTensor {u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯}
    {v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯}
    {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯}
    (hσ : ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)) : σ = extTensor u v := by
  ext p
  rw [hσ, extTensor_apply]

variable [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)]
  [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)] in
private theorem smul_extTensor (r : ℂ) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) : r • extTensor u v = extTensor (r • u) v := by
  ext p
  simp [extTensor_apply, ExternalTensor.smul_tmul']

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)] in
private theorem extTensor_zero_left (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) :
    extTensor (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) v = 0 := by
  ext p
  simp [extTensor_apply, ExternalTensor.zero_tmul]

omit [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)] in
private theorem extTensor_zero_right (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) :
    extTensor u (0 : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) = 0 := by
  ext p
  simp [extTensor_apply, ExternalTensor.tmul_zero]

variable [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + m))]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace m) ∞ N]
  {ι κ ι' κ' : Type*} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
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

/-- The combinations `∑ c_q u_q ⊠ v_q` of the external tensor products of finitely many pairs of
smooth sections, read in `H¹(M × N; V ⊠ W)` with the product data. -/
private def pairSobolev :
    (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯ →₀ ℂ) →ₗ[ℂ]
      sectionChartSobolevSpace (fun ij : ι × ι' ↦
          OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hχ ij.2))
        (ProjectiveTensor.basis b b') 1 :=
  toSectionChartSobolevSpace _ _ _ _ _ _ 1 ∘ₗ
    Finsupp.linearCombination ℂ fun q ↦ extTensor q.1 q.2

omit [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)] in
private theorem pairSobolev_single (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯)
    (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯) :
    pairSobolev he ψ t ρ hρ b he' φ t' χ hχ b' (Finsupp.single (u, v) 1) =
      toSectionChartSobolevSpace _ _ _ _ _ _ 1 (extTensor u v) := by
  rw [pairSobolev, LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul]

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace m)] in
/-- The norm of the combination of the pairs `(f a, g a)` with coefficients `c a` is the norm of
the chart readings of `∑ₐ (c a • f a) ⊠ g a`. -/
private theorem norm_pairSobolev_mapDomain {α : Type*}
    (f : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (g : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯)
    (c : α →₀ ℂ) :
    ‖pairSobolev he ψ t ρ hρ b he' φ t' χ hχ b' (Finsupp.mapDomain (fun a ↦ (f a, g a)) c)‖ =
      ‖sectionChartReading (fun ij : ι × ι' ↦
          OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hχ ij.2))
        (ProjectiveTensor.basis b b') 1 (∑ a ∈ c.support, extTensor (c a • f a) (g a))‖ := by
  rw [pairSobolev, LinearMap.comp_apply, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply, LinearMap.norm_toRangeClosure, Finsupp.sum]
  simp only [Function.comp_apply, smul_extTensor]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

/-- The sections of `V ⊠ W` with pure tensor values span a dense subspace of `H¹(M × N; V ⊠ W)`
(`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`, read with the real
structure on the fibres of `V ⊠ W` obtained by restricting scalars from `ℂ`). -/
private theorem dense_span_toSectionChartSobolevSpace_extTensor :
    Dense (Submodule.span ℂ (toSectionChartSobolevSpace (fun ij : ι × ι' ↦
          OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hχ ij.2))
        (ProjectiveTensor.basis b b') 1 ''
      {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + m)); ProjectiveTensor ℂ F G, ExternalTensor ℂ V W⟯ |
        ∃ (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace m); G, W⟯),
          ∀ p, σ p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ V W p)}) :
      Set (sectionChartSobolevSpace (fun ij : ι × ι' ↦
          OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hχ ij.2))
        (ProjectiveTensor.basis b b') 1)) := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ V W p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
      𝓘(ℝ, CoordinateSpace (n + m)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  exact dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul _ _ _ _ _ _ 1

end Pair

/-- If the sum of the squares of four nonnegative reals and the square of `g` bound each other up to
the factor `C`, then their maximum and `g` bound each other up to the factor `2 C + 1`. -/
private theorem max_le_mul_and_le_mul_max {x₁ x₂ x₃ x₄ g C : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄) (hg : 0 ≤ g) (hC : 0 ≤ C)
    (h₁ : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 ≤ C * g ^ 2)
    (h₂ : g ^ 2 ≤ C * (x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2)) :
    max x₁ (max x₂ (max x₃ x₄)) ≤ (2 * C + 1) * g ∧
      g ≤ (2 * C + 1) * max x₁ (max x₂ (max x₃ x₄)) := by
  have hC' : C ≤ (2 * C + 1) ^ 2 := by nlinarith
  have hle (x : ℝ) (hx : 0 ≤ x) (h : x ^ 2 ≤ C * g ^ 2) : x ≤ (2 * C + 1) * g :=
    (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 <| by
      rw [mul_pow]; nlinarith [sq_nonneg g]
  refine ⟨max_le (hle _ hx₁ (by nlinarith)) (max_le (hle _ hx₂ (by nlinarith))
    (max_le (hle _ hx₃ (by nlinarith)) (hle _ hx₄ (by nlinarith)))), ?_⟩
  set B := max x₁ (max x₂ (max x₃ x₄))
  have h1 : x₁ ≤ B := le_max_left _ _
  have h2 : x₂ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : x₃ ≤ B := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h4 : x₄ ≤ B := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hB : 0 ≤ B := hx₁.trans h1
  refine (pow_le_pow_iff_left₀ hg (by positivity) two_ne_zero).1 ?_
  rw [mul_pow]
  have : x₁ ^ 2 + x₂ ^ 2 + x₃ ^ 2 + x₄ ^ 2 ≤ 4 * B ^ 2 := by
    nlinarith [mul_le_mul h1 h1 hx₁ hB, mul_le_mul h2 h2 hx₂ hB, mul_le_mul h3 h3 hx₃ hB,
      mul_le_mul h4 h4 hx₄ hB]
  nlinarith [sq_nonneg B]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t i)]
  {ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {b : Module.Basis κ ℂ V}
  {hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1}
  {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1}
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : ι' → Trivialization W (π W F)} [∀ j, MemTrivializationAtlas (t' j)]
  {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯} {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet}
  {b' : Module.Basis κ' ℂ W}
  {hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1}
  {hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}

variable {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] {ν : Measure N}
  [IsFiniteMeasure ν] {hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν}
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, NormedAddCommGroup (F₂ x)]
  [∀ x, InnerProductSpace ℂ (F₂ x)] [FiberBundle W₂ F₂] [VectorBundle ℝ W₂ F₂]
  [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₂ F₂]
  {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂]
  {e₂ : ι₂ → OpenPartialHomeomorph N (CoordinateSpace n₂)}
  {he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N}
  {ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)}
  {t₂ : ι₂ → Trivialization V₂ (π V₂ E₂)} [∀ i, MemTrivializationAtlas (t₂ i)]
  {ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯} {hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet}
  {b₂ : Module.Basis κ₂ ℂ V₂}
  {hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1}
  {hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1}
  {ι₂' κ₂' : Type*} [Fintype ι₂'] [Fintype κ₂']
  {e₂' : ι₂' → OpenPartialHomeomorph N (CoordinateSpace n₂)}
  {he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N}
  {φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ)}
  {t₂' : ι₂' → Trivialization W₂ (π W₂ F₂)} [∀ j, MemTrivializationAtlas (t₂' j)]
  {χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), N; ℝ⟯} {hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet}
  {b₂' : Module.Basis κ₂' ℂ W₂}
  {hφ₂ : ∀ x, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 x = 1}
  {hχφ₂ : ∀ j, ∀ y ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm y) = 1}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}

-- Hilbert bases `v` and `w` of eigenvectors of the Hermitian dilations `D_P` and `D_Q`, with real
-- eigenvalues `λ` and `μ`.
variable {ιv ιw : Type*}
  {v : HilbertBasis ιv ℂ (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))} {lam : ιv → ℝ}
  (hv : ∀ i, ∃ hi : v i ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ P zero_le_one).hermitianDilation.domain,
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      zero_le_one).hermitianDilation ⟨v i, hi⟩ = (lam i : ℂ) • v i)
  {w : HilbertBasis ιw ℂ (WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))}
  {mu : ιw → ℝ}
  (hw : ∀ j, ∃ hj : w j ∈ (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂'
      φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q zero_le_one).hermitianDilation.domain,
    (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂
      hχφ₂ Q zero_le_one).hermitianDilation ⟨w j, hj⟩ = (mu j : ℂ) • w j)


attribute [local instance] prodEuclideanChartedSpace

namespace IsSectionClassicalElliptic

/-! ### The core of `D_P ⊗ 1 + Γ ⊗ D_Q` in its graph space -/

variable (n n₂ V E W F V₂ E₂ W₂ F₂) in
/-- The quadruples `((f₀, f₁), (g₀, g₁))` of smooth sections of `E`, `F`, `E₂` and `F₂`, indexing
the pure tensors `(f₀, f₁) ⊗ (g₀, g₁)` that span the core of `D_P ⊗ 1 + Γ ⊗ D_Q`. -/
private abbrev Quad :=
  (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) ×
    (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ × Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯)

variable (μ ν) in
/-- The pure tensor `(f₀, f₁) ⊗ (g₀, g₁)` of the `L²` classes of a quadruple. -/
private def quadTensor (q : Quad n V E W F n₂ V₂ E₂ W₂ F₂) :
    WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
      WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν) :=
  WithLp.toLp 2 (ContMDiffSection.toLp 2 μ q.1.1, ContMDiffSection.toLp 2 μ q.1.2) ⊗ₜ[ℂ]
    WithLp.toLp 2 (ContMDiffSection.toLp 2 ν q.2.1, ContMDiffSection.toLp 2 ν q.2.2)

/-- The span of the pure tensors `(f₀, f₁) ⊗ (g₀, g₁)` of pairs of classes of smooth sections, the
core of `D_P ⊗ 1 + Γ ⊗ D_Q` (`hasCore_gradedTensorSum_hermitianDilation`). -/
private abbrev core :
    Submodule ℂ (Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
      WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))) :=
  Submodule.span ℂ (Set.image2 (fun x y ↦ ((x ⊗ₜ[ℂ] y : _ ⊗[ℂ] _) : Completion _))
    (((LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := V)
        (E := E) 2 μ)).prod
      (LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n)) (F := W)
        (E := F) 2 μ))).comap (WithLp.linearEquiv 2 ℂ _).toLinearMap :
      Set (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ)))
    (((LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n₂)) (F := V₂)
        (E := E₂) 2 ν)).prod
      (LinearMap.range (ContMDiffSection.toLp (I := 𝓘(ℝ, CoordinateSpace n₂)) (F := W₂)
        (E := F₂) 2 ν))).comap (WithLp.linearEquiv 2 ℂ _).toLinearMap :
      Set (WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))))

/-- The combinations `∑ c_q (f₀, f₁) ⊗ (g₀, g₁)` of the pure tensors of finitely many
quadruples. -/
private def quadCombination :
    (Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ) →ₗ[ℂ]
      Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
        WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν)) :=
  (Completion.toComplL : _ →L[ℂ] Completion _).toLinearMap ∘ₗ
    Finsupp.linearCombination ℂ (quadTensor μ ν)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N]
  [FiniteDimensional ℂ V₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  [FiniteDimensional ℂ W₂] [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] in
/-- The combinations of the pure tensors of quadruples are exactly the core. -/
private theorem range_quadCombination :
    LinearMap.range (quadCombination (μ := μ) (ν := ν) (n := n) (V := V) (E := E) (W := W)
      (F := F) (n₂ := n₂) (V₂ := V₂) (E₂ := E₂) (W₂ := W₂) (F₂ := F₂)) =
      core (μ := μ) (ν := ν) (n := n) (V := V) (E := E) (W := W) (F := F) (n₂ := n₂) (V₂ := V₂)
        (E₂ := E₂) (W₂ := W₂) (F₂ := F₂) := by
  rw [quadCombination, LinearMap.range_comp, Finsupp.range_linearCombination, Submodule.map_span]
  congr 1
  ext z
  simp only [Set.mem_image, Set.mem_range, Set.mem_image2, SetLike.mem_coe, Submodule.mem_comap,
    Submodule.mem_prod, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨q.1.1, rfl⟩, ⟨q.1.2, rfl⟩⟩, _, ⟨⟨q.2.1, rfl⟩, ⟨q.2.2, rfl⟩⟩, rfl⟩
  · rintro ⟨⟨x₀, x₁⟩, ⟨⟨f₀, rfl⟩, ⟨f₁, rfl⟩⟩, ⟨y₀, y₁⟩, ⟨⟨g₀, rfl⟩, ⟨g₁, rfl⟩⟩, rfl⟩
    exact ⟨_, ⟨((f₀, f₁), (g₀, g₁)), rfl⟩, rfl⟩

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N]
  [FiniteDimensional ℂ V₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  [FiniteDimensional ℂ W₂] [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] in
/-- `quadCombination c` is the finite sum `∑ₐ (c a • f₀ₐ, c a • f₁ₐ) ⊗ (g₀ₐ, g₁ₐ)`. -/
private theorem quadCombination_apply (c : Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ) :
    quadCombination (μ := μ) (ν := ν) c = Completion.coe' (∑ a ∈ c.support,
      WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (c a • a.1.1),
        ContMDiffSection.toLp 2 μ (c a • a.1.2)) ⊗ₜ[ℂ]
      WithLp.toLp 2 (ContMDiffSection.toLp 2 ν a.2.1, ContMDiffSection.toLp 2 ν a.2.2)) := by
  rw [quadCombination, LinearMap.comp_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    ContinuousLinearMap.coe_coe, Completion.coe_toComplL]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [quadTensor, TensorProduct.smul_tmul', ← WithLp.toLp_smul, Prod.smul_mk, map_smul, map_smul]

/-- The combinations of quadruples, read in the graph space of a partial map `T` whose domain
contains the core. -/
private def quadGraph
    (T : Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
        WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν)) →ₗ.[ℂ]
      Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
        WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν)))
    (hS : core (μ := μ) (ν := ν) (n := n) (V := V) (E := E) (W := W) (F := F) (n₂ := n₂)
      (V₂ := V₂) (E₂ := E₂) (W₂ := W₂) (F₂ := F₂) ≤ T.domain) :
    (Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ) →ₗ[ℂ] T.graphSpace :=
  (T.toGraphSpace : T.domain →ₗ[ℂ] T.graphSpace) ∘ₗ
    quadCombination.codRestrict T.domain fun c ↦ hS <| by
      rw [← range_quadCombination]
      exact LinearMap.mem_range_self _ c

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N]
  [FiniteDimensional ℂ V₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  [FiniteDimensional ℂ W₂] [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] in
private theorem quadGraph_apply
    (T : Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
        WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν)) →ₗ.[ℂ]
      Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
        WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν)))
    (hS : core (μ := μ) (ν := ν) (n := n) (V := V) (E := E) (W := W) (F := F) (n₂ := n₂)
      (V₂ := V₂) (E₂ := E₂) (W₂ := W₂) (F₂ := F₂) ≤ T.domain)
    (c : Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ) :
    quadGraph T hS c = T.toGraphSpace ⟨quadCombination c, hS <| by
      rw [← range_quadCombination]
      exact LinearMap.mem_range_self _ c⟩ :=
  (rfl)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N]
  [FiniteDimensional ℂ V₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  [FiniteDimensional ℂ W₂] [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] in
/-- For a partial map with the core `core`, the combinations of quadruples are dense in its graph
space. -/
private theorem denseRange_quadGraph
    {T : Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
        WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν)) →ₗ.[ℂ]
      Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
        WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))}
    (hT : T.HasCore (core (μ := μ) (ν := ν) (n := n) (V := V) (E := E) (W := W) (F := F)
      (n₂ := n₂) (V₂ := V₂) (E₂ := E₂) (W₂ := W₂) (F₂ := F₂))) :
    DenseRange (quadGraph T hT.le_domain) := by
  intro z
  obtain ⟨x, rfl⟩ := T.toGraphSpace.surjective z
  obtain ⟨u, hu, h₁, h₂⟩ := hT.exists_seq_tendsto x
  refine mem_closure_of_tendsto (LinearPMap.tendsto_toGraphSpace_iff.2 ⟨h₁, h₂⟩)
    (Filter.Eventually.of_forall fun k ↦ ?_)
  have hk := hu k
  rw [← range_quadCombination] at hk
  obtain ⟨c, hc⟩ := hk
  exact ⟨c, by rw [quadGraph_apply]; exact congrArg T.toGraphSpace (Subtype.ext hc)⟩

-- Smooth Hermitian metrics on `E` and `E₂`, and elliptic classical operators `P` and `Q` of order
-- `1` with elliptic classical formal adjoints `P'` and `Q'`.
variable (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
  (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
  (hP' : P' ∈ sectionClassicalPseudodifferentialOperators 1)
  (hP'e : IsSectionClassicalElliptic 1 P')
  (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
  (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
    IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1) (hQe : IsSectionClassicalElliptic 1 Q)
  (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators 1)
  (hQ'e : IsSectionClassicalElliptic 1 Q')
  (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν)

omit [T2Space N] [CompactSpace N] [IsFiniteMeasure ν] [FiniteDimensional ℂ V₂]
  [VectorBundle ℝ V₂ E₂] [FiniteDimensional ℂ W₂] [VectorBundle ℝ W₂ F₂] in
include hv in
/-- The graph space of `D_P ⊗ 1 + Γ ⊗ D_Q` is complete, since `D` is self-adjoint. -/
private theorem completeSpace_graphSpace_gradedTensorSum :
    CompleteSpace (v.gradedTensorSum w lam mu
      ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
        (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).graphSpace :=
  (HilbertBasis.isSelfAdjoint_gradedTensorSum
    ContinuousLinearMap.isSelfAdjoint_withLpProdMap_id_neg
    ContinuousLinearMap.withLpProdMap_id_neg_mul_self
    (LinearPMap.eq_neg_of_inner_withLpProdMap_id_neg_ne_zero
      (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ
        P zero_le_one) hv)).isClosed.completeSpace_graphSpace

include hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ' in
/-- `core` is a core of `D_P ⊗ 1 + Γ ⊗ D_Q`
(`TauCeti.IsSectionClassicalElliptic.hasCore_gradedTensorSum_hermitianDilation`). -/
private theorem hasCore_core :
    (v.gradedTensorSum w lam mu ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
      (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).HasCore
      (core (μ := μ) (ν := ν) (n := n) (V := V) (E := E) (W := W) (F := F) (n₂ := n₂)
        (V₂ := V₂) (E₂ := E₂) (W₂ := W₂) (F₂ := F₂)) :=
  hasCore_gradedTensorSum_hermitianDilation hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ'

/-! ### The four blocks in `H¹(M × N)` -/

-- The real structures of the external tensor products, read in the product charts of `M × N`.
variable [VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)]
  [VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)]
  [VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
    𝓘(ℝ, CoordinateSpace (n + n₂))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
    𝓘(ℝ, CoordinateSpace (n + n₂))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
    𝓘(ℝ, CoordinateSpace (n + n₂))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
    𝓘(ℝ, CoordinateSpace (n + n₂))]

variable (he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂') in
/-- The four blocks `∑ c_q f₀_q ⊠ g₀_q`, `∑ c_q f₁_q ⊠ g₁_q`, `∑ c_q f₁_q ⊠ g₀_q` and
`∑ c_q f₀_q ⊠ g₁_q` of the combination of the pure tensors of finitely many quadruples, read in
the Sobolev spaces `H¹(M × N)` of `E ⊠ E₂`, `F ⊠ F₂`, `F ⊠ E₂` and `E ⊠ F₂`. -/
private def quadSobolev :
    (Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ) →ₗ[ℂ]
      sectionChartSobolevSpace (fun ij : ι × ι₂ ↦
          prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hρ₂ ij.2))
        (ProjectiveTensor.basis b b₂) 1 ×
      sectionChartSobolevSpace (fun ij : ι' × ι₂' ↦
          prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
        (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
        (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
        (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hχ ij.1) (hχ₂ ij.2))
        (ProjectiveTensor.basis b' b₂') 1 ×
      sectionChartSobolevSpace (fun ij : ι' × ι₂ ↦
          prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂ ij.2))
        (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂ ij.2) (φ ij.1) (ψ₂ ij.2))
        (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂ ij.2))
        (fun ij ↦ (χ ij.1).prodEuclideanMul (ρ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hχ ij.1) (hρ₂ ij.2))
        (ProjectiveTensor.basis b' b₂) 1 ×
      sectionChartSobolevSpace (fun ij : ι × ι₂' ↦
          prodEuclidean_mem_maximalAtlas (he ij.1) (he₂' ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ ij.1) (φ₂ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t₂' ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hχ₂ ij.2))
        (ProjectiveTensor.basis b b₂') 1 :=
  (pairSobolev he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ ∘ₗ
      Finsupp.lmapDomain ℂ ℂ fun q ↦ (q.1.1, q.2.1)).prod <|
    (pairSobolev he' φ t' χ hχ b' he₂' φ₂ t₂' χ₂ hχ₂ b₂' ∘ₗ
      Finsupp.lmapDomain ℂ ℂ fun q ↦ (q.1.2, q.2.2)).prod <|
    (pairSobolev he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ ∘ₗ
      Finsupp.lmapDomain ℂ ℂ fun q ↦ (q.1.2, q.2.1)).prod <|
    pairSobolev he ψ t ρ hρ b he₂' φ₂ t₂' χ₂ hχ₂ b₂' ∘ₗ
      Finsupp.lmapDomain ℂ ℂ fun q ↦ (q.1.1, q.2.2)

omit [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm V E] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F] [T2Space N]
  [CompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [VectorBundle ℝ V₂ E₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  [ContinuousFiberNorm V₂ E₂] [VectorBundle ℝ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₂ F₂] in
private theorem quadSobolev_apply (c : Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ) :
    quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' c =
      (pairSobolev he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ (c.mapDomain fun q ↦ (q.1.1, q.2.1)),
        pairSobolev he' φ t' χ hχ b' he₂' φ₂ t₂' χ₂ hχ₂ b₂' (c.mapDomain fun q ↦ (q.1.2, q.2.2)),
        pairSobolev he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ (c.mapDomain fun q ↦ (q.1.2, q.2.1)),
        pairSobolev he ψ t ρ hρ b he₂' φ₂ t₂' χ₂ hχ₂ b₂' (c.mapDomain fun q ↦ (q.1.1, q.2.2))) :=
  (rfl)

omit [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm V E] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F] [T2Space N]
  [CompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [VectorBundle ℝ V₂ E₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  [ContinuousFiberNorm V₂ E₂] [VectorBundle ℝ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₂ F₂] in
/-- The norm of the four blocks is the largest of their norms. -/
private theorem norm_quadSobolev (c : Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ) :
    ‖quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' c‖ =
      max ‖pairSobolev he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ (c.mapDomain fun q ↦ (q.1.1, q.2.1))‖
        (max ‖pairSobolev he' φ t' χ hχ b' he₂' φ₂ t₂' χ₂ hχ₂ b₂'
            (c.mapDomain fun q ↦ (q.1.2, q.2.2))‖
          (max ‖pairSobolev he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂
              (c.mapDomain fun q ↦ (q.1.2, q.2.1))‖
            ‖pairSobolev he ψ t ρ hρ b he₂' φ₂ t₂' χ₂ hχ₂ b₂'
              (c.mapDomain fun q ↦ (q.1.1, q.2.2))‖)) :=
  (rfl)

omit [T2Space M] [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContinuousFiberNorm V E] [VectorBundle ℝ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F] [T2Space N]
  [CompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [VectorBundle ℝ V₂ E₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  [ContinuousFiberNorm V₂ E₂] [VectorBundle ℝ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₂ F₂] in
/-- A single quadruple gives the four external tensor products of its sections. -/
private theorem quadSobolev_single (f₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (f₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (g₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
    (g₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂'
        (Finsupp.single ((f₀, f₁), (g₀, g₁)) 1) =
      (toSectionChartSobolevSpace _ _ _ _ _ _ 1 (extTensor f₀ g₀),
        toSectionChartSobolevSpace _ _ _ _ _ _ 1 (extTensor f₁ g₁),
        toSectionChartSobolevSpace _ _ _ _ _ _ 1 (extTensor f₁ g₀),
        toSectionChartSobolevSpace _ _ _ _ _ _ 1 (extTensor f₀ g₁)) := by
  rw [quadSobolev_apply, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, Finsupp.mapDomain_single, pairSobolev_single, pairSobolev_single,
    pairSobolev_single, pairSobolev_single]

omit [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm W F] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  [ContinuousFiberNorm V₂ E₂] [ContinuousFiberNorm W₂ F₂] in
/-- The four blocks of the combinations of quadruples are dense in the product of the four
Sobolev spaces: each block alone contains the sections with pure tensor values, which span a
dense subspace. -/
private theorem denseRange_quadSobolev :
    DenseRange (quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂
      b₂') := by
  rw [DenseRange, ← LinearMap.coe_range]
  refine Dense.mono ?_ ((dense_span_toSectionChartSobolevSpace_extTensor he ψ t ρ hρ b he₂ ψ₂ t₂
    ρ₂ hρ₂ b₂).prod ((dense_span_toSectionChartSobolevSpace_extTensor he' φ t' χ hχ b' he₂' φ₂ t₂'
      χ₂ hχ₂ b₂').prod ((dense_span_toSectionChartSobolevSpace_extTensor he' φ t' χ hχ b' he₂ ψ₂
        t₂ ρ₂ hρ₂ b₂).prod (dense_span_toSectionChartSobolevSpace_extTensor he ψ t ρ hρ b he₂' φ₂
          t₂' χ₂ hχ₂ b₂'))))
  rintro ⟨x₀₀, x₁₁, x₁₀, x₀₁⟩ ⟨h₀₀, h₁₁, h₁₀, h₀₁⟩
  -- Each of the four blocks alone lies in the range.
  have hsum : (x₀₀, x₁₁, x₁₀, x₀₁) =
      (x₀₀, 0, 0, 0) + ((0, x₁₁, 0, 0) + ((0, 0, x₁₀, 0) + (0, 0, 0, x₀₁))) := by
    simp
  rw [hsum, SetLike.mem_coe]
  refine add_mem ?_ (add_mem ?_ (add_mem ?_ ?_))
  · refine (Submodule.span_le (p := (LinearMap.range (quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂
      ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂')).comap
      (LinearMap.inl ℂ (type_of% x₀₀) (type_of% (x₁₁, x₁₀, x₀₁)))).2 ?_ h₀₀ :)
    rintro _ ⟨σ, ⟨u, v, hσ⟩, rfl⟩
    exact ⟨Finsupp.single ((u, 0), (v, 0)) 1,
      by simp [quadSobolev_single, extTensor_zero_left, extTensor_zero_right, ← eq_extTensor hσ]⟩
  · refine (Submodule.span_le (p := (LinearMap.range (quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂
      ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂')).comap
      (LinearMap.inr ℂ (type_of% x₀₀) (type_of% (x₁₁, x₁₀, x₀₁)) ∘ₗ
        LinearMap.inl ℂ (type_of% x₁₁) (type_of% (x₁₀, x₀₁)))).2 ?_ h₁₁ :)
    rintro _ ⟨σ, ⟨u, v, hσ⟩, rfl⟩
    exact ⟨Finsupp.single ((0, u), (0, v)) 1,
      by simp [quadSobolev_single, extTensor_zero_left, extTensor_zero_right, ← eq_extTensor hσ]⟩
  · refine (Submodule.span_le (p := (LinearMap.range (quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂
      ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂')).comap
      (LinearMap.inr ℂ (type_of% x₀₀) (type_of% (x₁₁, x₁₀, x₀₁)) ∘ₗ
        LinearMap.inr ℂ (type_of% x₁₁) (type_of% (x₁₀, x₀₁)) ∘ₗ
          LinearMap.inl ℂ (type_of% x₁₀) (type_of% x₀₁))).2 ?_ h₁₀ :)
    rintro _ ⟨σ, ⟨u, v, hσ⟩, rfl⟩
    exact ⟨Finsupp.single ((0, u), (v, 0)) 1,
      by simp [quadSobolev_single, extTensor_zero_left, extTensor_zero_right, ← eq_extTensor hσ]⟩
  · refine (Submodule.span_le (p := (LinearMap.range (quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂
      ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂')).comap
      (LinearMap.inr ℂ (type_of% x₀₀) (type_of% (x₁₁, x₁₀, x₀₁)) ∘ₗ
        LinearMap.inr ℂ (type_of% x₁₁) (type_of% (x₁₀, x₀₁)) ∘ₗ
          LinearMap.inr ℂ (type_of% x₁₀) (type_of% x₀₁))).2 ?_ h₀₁ :)
    rintro _ ⟨σ, ⟨u, v, hσ⟩, rfl⟩
    exact ⟨Finsupp.single ((u, 0), (0, v)) 1,
      by simp [quadSobolev_single, extTensor_zero_left, extTensor_zero_right, ← eq_extTensor hσ]⟩

/-! ### The isomorphism -/

include hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ' in
/-- On the combinations of quadruples, the norm of the four blocks in `H¹(M × N)` and the graph
norm of `D_P ⊗ 1 + Γ ⊗ D_Q` bound each other
(`exists_pos_forall_norm_sectionChartReading_sq_le_and_le_gradedTensorSum_hermitianDilation`). -/
private theorem exists_norm_quadSobolev_le_and_exists_norm_quadGraph_le
    (hS : core (μ := μ) (ν := ν) (n := n) (V := V) (E := E) (W := W) (F := F) (n₂ := n₂)
      (V₂ := V₂) (E₂ := E₂) (W₂ := W₂) (F₂ := F₂) ≤ (v.gradedTensorSum w lam mu
        ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
          (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).domain) :
    (∃ C, ∀ c : Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ,
      ‖quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' c‖ ≤
        C * ‖quadGraph _ hS c‖) ∧
      ∃ C, ∀ c : Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ, ‖quadGraph _ hS c‖ ≤
        C * ‖quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂
          b₂' c‖ := by
  obtain ⟨C₀, hC₀, H⟩ :=
    exists_pos_forall_norm_sectionChartReading_sq_le_and_le_gradedTensorSum_hermitianDilation hv hw
      hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ'
  suffices key : ∀ c : Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ,
      ‖quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' c‖ ≤
          (2 * C₀ + 1) * ‖quadGraph _ hS c‖ ∧
        ‖quadGraph _ hS c‖ ≤ (2 * C₀ + 1) *
          ‖quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂'
            c‖ from
    ⟨⟨_, fun c ↦ (key c).1⟩, ⟨_, fun c ↦ (key c).2⟩⟩
  intro c
  -- The four blocks of `c`, with the coefficients of `c` put on the sections over `M`.
  have h := H c.support (fun q ↦ c q • q.1.1) (fun q ↦ c q • q.1.2) (fun q ↦ q.2.1) (fun q ↦ q.2.2)
    (fun q ↦ extTensor (c q • q.1.1) q.2.1) (fun q ↦ extTensor (c q • q.1.2) q.2.2)
    (fun q ↦ extTensor (c q • q.1.2) q.2.1) (fun q ↦ extTensor (c q • q.1.1) q.2.2)
    (fun _ _ ↦ extTensor_apply _ _) (fun _ _ ↦ extTensor_apply _ _)
    (fun _ _ ↦ extTensor_apply _ _) (fun _ _ ↦ extTensor_apply _ _)
    ⟨quadCombination c, hS <| by
      rw [← range_quadCombination]
      exact LinearMap.mem_range_self _ c⟩ (quadCombination_apply c)
  rw [quadGraph_apply]
  have h₁ := h.1
  have h₂ := h.2
  rw [← LinearPMap.norm_toGraphSpace_sq] at h₁ h₂
  rw [norm_quadSobolev, norm_pairSobolev_mapDomain, norm_pairSobolev_mapDomain,
    norm_pairSobolev_mapDomain, norm_pairSobolev_mapDomain]
  exact max_le_mul_and_le_mul_max (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hC₀.le h₁ h₂

include hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ' in
/-- The isomorphism of the graph space with the four Sobolev spaces, together with its values on
the combinations of quadruples. -/
private noncomputable def graphSpaceEquivAux :
    {Φ : (v.gradedTensorSum w lam mu ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap
        2 (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).graphSpace ≃L[ℂ]
        sectionChartSobolevSpace (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂) 1 ×
        sectionChartSobolevSpace (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂') 1 ×
        sectionChartSobolevSpace (fun ij : ι' × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂ ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂ ij.2) (φ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b' b₂) 1 ×
        sectionChartSobolevSpace (fun ij : ι × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂' ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b b₂') 1 //
      ∀ c, Φ (quadGraph _ (hasCore_core hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e
        hQQ').le_domain c) =
        quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' c} :=
  haveI := completeSpace_graphSpace_gradedTensorSum hv (w := w) (mu := mu)
  letI hS := hasCore_core hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ'
  ⟨(LinearEquiv.refl ℂ (Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ)).extend (quadGraph _ hS.le_domain)
      (quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂')
      (denseRange_quadGraph hS)
      (exists_norm_quadSobolev_le_and_exists_norm_quadGraph_le hv hw hE hP hPe hP' hP'e hPP' hE₂
        hQ hQe hQ' hQ'e hQQ' hS.le_domain).1 denseRange_quadSobolev
      (exists_norm_quadSobolev_le_and_exists_norm_quadGraph_le hv hw hE hP hPe hP' hP'e hPP' hE₂
        hQ hQe hQ' hQ'e hQQ' hS.le_domain).2,
    fun c ↦ LinearEquiv.extend_eq _ _ _ _ _ _ _ c⟩

include hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ' in
/-- **The graph space of `D_P ⊗ 1 + Γ ⊗ D_Q` is `H¹(M × N)` on its four blocks.** Let `E` and
`E₂` carry smooth Hermitian metrics, and let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic
classical pseudodifferential operators of order `1` with elliptic classical formal adjoints `P'`
and `Q'`. The graph space of the graded tensor sum `D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian
dilations of their realizations, the domain of `D` with the graph norm, is isomorphic to the
product of the Sobolev spaces `H¹(M × N)` of `E ⊠ E₂`, `F ⊠ F₂`, `F ⊠ E₂` and `E ⊠ F₂`, read in the
product charts. The isomorphism sends the graph vector of `(f₀, f₁) ⊗ (g₀, g₁)`, for smooth
sections `f₀`, `f₁`, `g₀`, `g₁`, to the four external tensor products
`(f₀ ⊠ g₀, f₁ ⊠ g₁, f₁ ⊠ g₀, f₀ ⊠ g₁)`
(`graphSpaceGradedTensorSumEquivSectionChartSobolevSpace_toGraphSpace`), and these graph vectors
span a dense subspace, so this determines it. -/
noncomputable def graphSpaceGradedTensorSumEquivSectionChartSobolevSpace :
    (v.gradedTensorSum w lam mu ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
      (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).graphSpace ≃L[ℂ]
      sectionChartSobolevSpace (fun ij : ι × ι₂ ↦
          prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hρ₂ ij.2))
        (ProjectiveTensor.basis b b₂) 1 ×
      sectionChartSobolevSpace (fun ij : ι' × ι₂' ↦
          prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
        (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
        (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
        (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hχ ij.1) (hχ₂ ij.2))
        (ProjectiveTensor.basis b' b₂') 1 ×
      sectionChartSobolevSpace (fun ij : ι' × ι₂ ↦
          prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂ ij.2))
        (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂ ij.2) (φ ij.1) (ψ₂ ij.2))
        (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂ ij.2))
        (fun ij ↦ (χ ij.1).prodEuclideanMul (ρ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hχ ij.1) (hρ₂ ij.2))
        (ProjectiveTensor.basis b' b₂) 1 ×
      sectionChartSobolevSpace (fun ij : ι × ι₂' ↦
          prodEuclidean_mem_maximalAtlas (he ij.1) (he₂' ij.2))
        (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ ij.1) (φ₂ ij.2))
        (fun ij ↦ (t ij.1).externalTensor ℂ (t₂' ij.2))
        (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ₂ ij.2))
        (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
          (hρ ij.1) (hχ₂ ij.2))
        (ProjectiveTensor.basis b b₂') 1 :=
  (graphSpaceEquivAux hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ').val

include hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ' in
/-- The isomorphism on the combinations of quadruples. -/
private theorem graphSpaceGradedTensorSumEquivSectionChartSobolevSpace_quadGraph
    (c : Quad n V E W F n₂ V₂ E₂ W₂ F₂ →₀ ℂ) :
    graphSpaceGradedTensorSumEquivSectionChartSobolevSpace hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ
        hQe hQ' hQ'e hQQ'
        (quadGraph _ (hasCore_core hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e
          hQQ').le_domain c) =
      quadSobolev he ψ t ρ hρ b he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' c :=
  (graphSpaceEquivAux hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ').property c

include hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ' in
/-- **The isomorphism on pure tensors.** The isomorphism
`graphSpaceGradedTensorSumEquivSectionChartSobolevSpace` sends the graph vector of
`(f₀, f₁) ⊗ (g₀, g₁)`, for smooth sections `f₀` of `E`, `f₁` of `F`, `g₀` of `E₂` and `g₁` of
`F₂`, to its four blocks in `H¹(M × N)`: the smooth sections `σ₀₀ = f₀ ⊠ g₀`, `σ₁₁ = f₁ ⊠ g₁`,
`σ₁₀ = f₁ ⊠ g₀` and `σ₀₁ = f₀ ⊠ g₁` of `E ⊠ E₂`, `F ⊠ F₂`, `F ⊠ E₂` and `E ⊠ F₂`, read in the
product charts. -/
theorem graphSpaceGradedTensorSumEquivSectionChartSobolevSpace_toGraphSpace
    {f₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {f₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {g₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯} {g₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    {σ₀₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯}
    {σ₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂, ExternalTensor ℂ F F₂⟯}
    {σ₁₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂, ExternalTensor ℂ F E₂⟯}
    {σ₀₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂, ExternalTensor ℂ E F₂⟯}
    (h₀₀ : ∀ p, σ₀₀ p = (f₀ p.1 ⊗ₜ[ℂ] g₀ p.2 : ExternalTensor ℂ E E₂ p))
    (h₁₁ : ∀ p, σ₁₁ p = (f₁ p.1 ⊗ₜ[ℂ] g₁ p.2 : ExternalTensor ℂ F F₂ p))
    (h₁₀ : ∀ p, σ₁₀ p = (f₁ p.1 ⊗ₜ[ℂ] g₀ p.2 : ExternalTensor ℂ F E₂ p))
    (h₀₁ : ∀ p, σ₀₁ p = (f₀ p.1 ⊗ₜ[ℂ] g₁ p.2 : ExternalTensor ℂ E F₂ p))
    (u : (v.gradedTensorSum w lam mu
      ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
        (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).domain)
    (hu : (u : Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
        WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))) =
      Completion.coe'
        (WithLp.toLp 2 (ContMDiffSection.toLp 2 μ f₀, ContMDiffSection.toLp 2 μ f₁) ⊗ₜ[ℂ]
          WithLp.toLp 2 (ContMDiffSection.toLp 2 ν g₀, ContMDiffSection.toLp 2 ν g₁))) :
    graphSpaceGradedTensorSumEquivSectionChartSobolevSpace hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ
        hQe hQ' hQ'e hQQ'
        ((v.gradedTensorSum w lam mu
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).toGraphSpace u) =
      (toSectionChartSobolevSpace _ _ _ _ _ _ 1 σ₀₀, toSectionChartSobolevSpace _ _ _ _ _ _ 1 σ₁₁,
        toSectionChartSobolevSpace _ _ _ _ _ _ 1 σ₁₀,
        toSectionChartSobolevSpace _ _ _ _ _ _ 1 σ₀₁) := by
  have hc : (v.gradedTensorSum w lam mu
      ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
        (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).toGraphSpace u =
      quadGraph _ (hasCore_core hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ').le_domain
        (Finsupp.single ((f₀, f₁), (g₀, g₁)) 1) := by
    rw [quadGraph_apply]
    congr 1
    refine Subtype.ext (hu.trans ?_)
    rw [Subtype.coe_mk, quadCombination_apply, Finsupp.support_single _ one_ne_zero,
      Finset.sum_singleton, Finsupp.single_eq_same, one_smul, one_smul]
  rw [hc, graphSpaceGradedTensorSumEquivSectionChartSobolevSpace_quadGraph, quadSobolev_single,
    eq_extTensor h₀₀, eq_extTensor h₁₁, eq_extTensor h₁₀, eq_extTensor h₀₁]

include hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ' in
/-- **The inverse isomorphism on blocks of pure tensors.** The inverse of
`graphSpaceGradedTensorSumEquivSectionChartSobolevSpace` sends the four blocks
`(f₀ ⊠ g₀, f₁ ⊠ g₁, f₁ ⊠ g₀, f₀ ⊠ g₁)` in `H¹(M × N)`, for smooth sections `f₀` of `E`, `f₁` of
`F`, `g₀` of `E₂` and `g₁` of `F₂`, to the graph vector of `(f₀, f₁) ⊗ (g₀, g₁)`. -/
theorem graphSpaceGradedTensorSumEquivSectionChartSobolevSpace_symm_apply
    {f₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯} {f₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {g₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯} {g₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    {σ₀₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯}
    {σ₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂, ExternalTensor ℂ F F₂⟯}
    {σ₁₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂, ExternalTensor ℂ F E₂⟯}
    {σ₀₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂, ExternalTensor ℂ E F₂⟯}
    (h₀₀ : ∀ p, σ₀₀ p = (f₀ p.1 ⊗ₜ[ℂ] g₀ p.2 : ExternalTensor ℂ E E₂ p))
    (h₁₁ : ∀ p, σ₁₁ p = (f₁ p.1 ⊗ₜ[ℂ] g₁ p.2 : ExternalTensor ℂ F F₂ p))
    (h₁₀ : ∀ p, σ₁₀ p = (f₁ p.1 ⊗ₜ[ℂ] g₀ p.2 : ExternalTensor ℂ F E₂ p))
    (h₀₁ : ∀ p, σ₀₁ p = (f₀ p.1 ⊗ₜ[ℂ] g₁ p.2 : ExternalTensor ℂ E F₂ p))
    (u : (v.gradedTensorSum w lam mu
      ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
        (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).domain)
    (hu : (u : Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
        WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))) =
      Completion.coe'
        (WithLp.toLp 2 (ContMDiffSection.toLp 2 μ f₀, ContMDiffSection.toLp 2 μ f₁) ⊗ₜ[ℂ]
          WithLp.toLp 2 (ContMDiffSection.toLp 2 ν g₀, ContMDiffSection.toLp 2 ν g₁))) :
    (graphSpaceGradedTensorSumEquivSectionChartSobolevSpace hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ
        hQe hQ' hQ'e hQQ').symm
        (toSectionChartSobolevSpace _ _ _ _ _ _ 1 σ₀₀, toSectionChartSobolevSpace _ _ _ _ _ _ 1 σ₁₁,
          toSectionChartSobolevSpace _ _ _ _ _ _ 1 σ₁₀,
          toSectionChartSobolevSpace _ _ _ _ _ _ 1 σ₀₁) =
      (v.gradedTensorSum w lam mu
        ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
          (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).toGraphSpace u :=
  (ContinuousLinearEquiv.symm_apply_eq _).2
    (graphSpaceGradedTensorSumEquivSectionChartSobolevSpace_toGraphSpace hv hw hE hP hPe hP' hP'e
      hPP' hE₂ hQ hQe hQ' hQ'e hQQ' h₀₀ h₁₁ h₁₀ h₀₁ u hu).symm

end IsSectionClassicalElliptic

end TauCeti
