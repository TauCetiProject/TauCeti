/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.ChartQuantization.ProductChart
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor
import TauCeti.Geometry.Manifold.VectorBundle.EuclideanProd
import TauCeti.Geometry.Manifold.VectorBundle.ExternalTensor.Complex

/-!
# Classical approximations of `P ⊗ 1` and `1 ⊗ Q` in the Sobolev norms of `M × N`

Let `M` and `N` be manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by the
product charts `c = e.prodEuclidean e'` (`TauCeti.prodEuclideanChartedSpace`). Let `E₀`, `E₁` be
smooth complex bundles over `M` and `F` one over `N`. A chart term `Op_e(a)` of an operator
`P : Γ(E₀) → Γ(E₁)`, localized in a chart `e'` of `N` by a cutoff `θ`, acts on pure tensors by
`s ⊠ u ↦ Op_e(a) s ⊠ θ u`, and linearly on their finite sums. In the readings of the product
chart `c`, this term is `O(ε ^ m)`-close to the chart quantization `Q_ε` in `c` of the lift of
`a ⊗ 1` cut off near the axis of the first factor
(`TauCeti.exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le`).
This file carries that comparison to the Sobolev spaces `H^r(M × N; E₀ ⊠ F)` of any chart and frame
data of `M × N` (`TauCeti.sectionChartReading`; on the source side, with cutoffs adding up to `1`
and frame cutoffs equal to `1` over them), sums it over the charts of `P` and a partition of
unity on `N`, and passes to operator norms on all of `H^r(M × N; E₀ ⊠ F)`. The same is done for the
chart terms `s ⊠ u ↦ θ s ⊠ Op_{e'}(b) u` of `1 ⊗ Q`.

* **One chart term**
  (`TauCeti.exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_rTensor_le`).
  For `m ≥ 0` and charts `e`, `e'` whose sources lie in the base sets of the frames, there is `C`
  such that for every finite sum of pure tensors `σ = ∑ₖ sₖ ⊠ uₖ`,

  `‖∑ₖ Op_e(a) sₖ ⊠ θ uₖ - Q_ε σ‖_{H^{r - m}(M × N)} ≤ C ε ^ m ‖σ‖_{H^r(M × N)}`,

  uniformly in the conic cutoff, the frequency cutoff, `ε > 0`, `R ≥ max 1 ε⁻¹` and `σ`.
* **The sum over the charts**
  (`TauCeti.exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_rTensor_le`).
  Let `Op_{eᵢ}(aᵢ)` be finitely many chart quantizations and `θⱼ` cutoffs in charts `e'ⱼ` of `N`
  whose pullbacks add up to `1`. Then the classical operator `Q_ε = ∑ᵢ ∑ⱼ Q_{ε,ij}` on `M × N`
  satisfies the same estimate against `∑ₖ (∑ᵢ Op_{eᵢ}(aᵢ)) sₖ ⊠ uₖ`. On a compact `M` every
  classical operator `P` is such a sum up to an operator of order `-∞`
  (`exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`),
  with charts whose sources lie in the base sets of the frames, so this compares `P ⊗ 1` on finite
  sums of pure tensors, modulo the order `-∞` remainder of `P` (not treated here), with a classical
  operator on `M × N`.
* **Operator norms**
  (`TauCeti.exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le`).
  On compact `M` and `N`, finite sums of pure tensors are dense in `H^r(M × N; E₀ ⊠ F)`
  (`TauCeti.dense_span_toSectionChartSobolevSpace_setOf_forall_eq_tmul`). So every continuous
  linear map `T : H^r(M × N; E₀ ⊠ F) → H^{r - m}(M × N; E₁ ⊠ F)` sending each `s ⊠ u` to
  `(∑ᵢ Op_{eᵢ}(aᵢ)) s ⊠ u` satisfies `‖T - Q_ε‖ ≤ C ε ^ m`, for the extension of `Q_ε` to these
  Sobolev spaces (`TauCeti.sectionChartSobolevExtension`). Both operator-norm bounds come from
  `TauCeti.norm_sub_sectionChartSobolevExtension_le_of_forall_sum_tmul`: if `T` sends every
  `s ⊠ u` to `A s ⊠ B u`, for arbitrary maps `A` and `B` of sections, and a classical operator `Q`
  satisfies the estimate on finite sums of pure tensors, then it bounds `‖T - Q‖`.
* **The second factor**
  (`TauCeti.exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_lTensor_le`,
  `TauCeti.exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_lTensor_le`,
  `TauCeti.exists_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_le`).
  The same three estimates hold for `∑ₖ θ sₖ ⊠ Op_{e'}(b) uₖ`, `∑ₖ sₖ ⊠ (∑ᵢ Op_{e'ᵢ}(bᵢ)) uₖ`
  and `s ⊠ u ↦ s ⊠ (∑ᵢ Op_{e'ᵢ}(bᵢ)) u`, with the lifts of `1 ⊗ b` cut off near the axis of the
  second factor and a partition of unity on `M`.

For `m = 1` and `r = 1` this is the bound `C ε` in the operator norm from `H¹(M × N)` to
`L²(M × N)` for the difference between the chart terms of operators of order `1`, amplified to
`M × N`, and classical operators of order `1` on `M × N`. The theorems do not construct the
amplified operator `T`; they apply to any continuous linear map acting on pure tensors as above,
of which there is at most one (`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`).

The file ends with the comparison of arbitrary chart data of `M × N` with product data, through
the identity of `M × N`, which is of order `0`: chart data of `M × N` whose cutoffs add up to `1`
dominate product data at every lower order, and product data whose cutoffs add up to `1`
dominate any chart data at every lower order
(`TauCeti.exists_norm_sectionChartReading_prodEuclidean_le`,
`TauCeti.exists_norm_sectionChartReading_le_prodEuclidean`).

Behind these is a transfer from one chart to the manifold
(`TauCeti.exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le`): a section `D` that lives where
a cutoff `Ξ` in a chart `c` is `1` is the chart cut-off section of its reading through `Ξ`
(`OpenPartialHomeomorph.eq_chartCutoffSection_sectionCutoffPushforwardSchwartz`), so a bound on the
Fourier side of that reading by the reading of a section `σ` bounds the Sobolev norm of `D` on the
manifold by that of `σ`. The comparisons in the chart are on the Fourier side, with values in
projective tensor products, and are read in the `H^s` norms by
`SchwartzMap.exists_norm_toBesselPotentialSpaceCLM_le_toReal_eLpNorm_smul_fourier` and
`SchwartzMap.exists_toReal_eLpNorm_smul_fourier_le_norm_toBesselPotentialSpaceCLM`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1.
-/

public section

noncomputable section

open Bundle Set Function TauCeti WithLp MeasureTheory
open scoped ContDiff Manifold TensorProduct Distributions SchwartzMap FourierTransform

namespace TauCeti

/-! ### Operator norms from bounds on finite sums of pure tensors -/

section OpNorm

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℝ (E₀ x)] [∀ x, Module ℂ (E₀ x)] [∀ x, TopologicalSpace (E₀ x)]
  [FiberBundle V₀ E₀] [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℂ V₁ E₁]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℂ G₀] [FiniteDimensional ℂ G₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace G₀ F₀)] [∀ y, AddCommGroup (F₀ y)]
  [∀ y, Module ℝ (F₀ y)] [∀ y, Module ℂ (F₀ y)] [∀ y, TopologicalSpace (F₀ y)]
  [FiberBundle G₀ F₀] [VectorBundle ℝ G₀ F₀] [VectorBundle ℂ G₀ F₀]
  [ContMDiffVectorBundle ∞ G₀ F₀ 𝓘(ℝ, CoordinateSpace n')]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace G₁ F₁)] [∀ y, AddCommGroup (F₁ y)]
  [∀ y, Module ℂ (F₁ y)] [∀ y, TopologicalSpace (F₁ y)] [FiberBundle G₁ F₁]
  [VectorBundle ℂ G₁ F₁]
  {m : ℝ}

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [∀ p, Module ℝ (ExternalTensor ℂ E₁ F₁ p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₁) (ExternalTensor ℂ E₁ F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₁) (ExternalTensor ℂ E₁ F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V₀ G₀) (π _ (ExternalTensor ℂ E₀ F₀))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet}
  {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V₀ G₀)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₁ G₁) (π _ (ExternalTensor ℂ E₁ F₁))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
  {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₁ G₁)}

/-- On compact `M` and `N`, read sections of `E₀ ⊠ F₀` and of `E₁ ⊠ F₁` with any chart and frame
data of `M × N`, those of `E₀ ⊠ F₀` with cutoffs adding up to `1` and frame cutoffs equal to `1`
over them. Let `T : H^r(M × N; E₀ ⊠ F₀) → H^{r - m}(M × N; E₁ ⊠ F₁)` be a continuous linear map
sending every pure tensor `s ⊠ u` to `A s ⊠ B u`, and `Q` a classical operator of order `m` with
`‖σ' - Q σ‖_{H^{r - m}(M × N)} ≤ K ‖σ‖_{H^r(M × N)}` for every finite sum `σ = ∑ₗ sₗ ⊠ uₗ` of
pure tensors and `σ' = ∑ₗ A sₗ ⊠ B uₗ`. Then `‖T - Q‖ ≤ K` for the extension of `Q` to these
Sobolev spaces, since such sums are dense. -/
theorem norm_sub_sectionChartSobolevExtension_le_of_forall_sum_tmul
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r K : ℝ} (hK : 0 ≤ K)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
        ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₁, ExternalTensor ℂ E₁ F₁⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (A : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯)
    (B : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯)
    {T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
      sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m)}
    (hT : ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯)
      (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯)
      (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀, ExternalTensor ℂ E₀ F₀⟯)
      (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₁,
        ExternalTensor ℂ E₁ F₁⟯),
      (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
      (∀ p, σ' p = (A s p.1 ⊗ₜ[ℂ] B u p.2 : ExternalTensor ℂ E₁ F₁ p)) →
      T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
        toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ')
    (hest : ∀ {k : ℕ} {s : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
      {u : Fin k → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
      {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀, ExternalTensor ℂ E₀ F₀⟯}
      {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₁,
        ExternalTensor ℂ E₁ F₁⟯},
      (∀ p, σ p = ∑ l, (s l p.1 ⊗ₜ[ℂ] u l p.2 : ExternalTensor ℂ E₀ F₀ p)) →
      (∀ p, σ' p = ∑ l, (A (s l) p.1 ⊗ₜ[ℂ] B (u l) p.2 : ExternalTensor ℂ E₁ F₁ p)) →
      ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' - Q σ)‖ ≤
        K * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖) :
    ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ Q r (r - m)‖ ≤ K := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  refine opNorm_le_of_forall_sum_toSectionChartSobolevSpace_eq_tmul hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ _ hK
    fun k σ s u hσ ↦ ?_
  -- `T` sends `σₗ = sₗ ⊠ uₗ` to `σ'ₗ = A sₗ ⊠ B uₗ`.
  rw [sub_apply, map_sum T, Finset.sum_congr rfl fun l _ ↦ hT _ _ _
      ((A (s l)).externalTensorComplex (B (u l))).prodEuclideanChartedSpace (hσ l) (by simp),
    ← map_sum, ← map_sum,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hQ hψ₀ hρψ₀ le_rfl, ← map_sub,
    LinearMap.norm_toRangeClosure, LinearMap.norm_toRangeClosure]
  exact hest (s := s) (u := u)
    (fun p ↦ by simp only [ContMDiffSection.coe_sum, Finset.sum_apply, hσ]) (fun p ↦ by simp)

end OpNorm

/-! ### Chart terms of `P ⊗ 1` in the Sobolev norms of `M × N` -/

section Fst

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, AddCommGroup (E₀ x)]
  [∀ x, Module ℝ (E₀ x)] [∀ x, Module ℂ (E₀ x)] [∀ x, TopologicalSpace (E₀ x)]
  [FiberBundle V₀ E₀] [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, AddCommGroup (E₁ x)]
  [∀ x, Module ℝ (E₁ x)] [∀ x, Module ℂ (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {F : N → Type*} [TopologicalSpace (TotalSpace G F)] [∀ y, AddCommGroup (F y)]
  [∀ y, Module ℝ (F y)] [∀ y, Module ℂ (F y)] [∀ y, TopologicalSpace (F y)]
  [FiberBundle G F] [VectorBundle ℝ G F] [VectorBundle ℂ G F]
  {m : ℝ}

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V₀ G) (π _ (ExternalTensor ℂ E₀ F))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V₀ G)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₁ G) (π _ (ExternalTensor ℂ E₁ F))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₁ G)}

variable {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
  {t₀ : Trivialization V₀ (π V₀ E₀)} [MemTrivializationAtlas t₀]
  {t₁ : Trivialization V₁ (π V₁ E₁)} [MemTrivializationAtlas t₁]
  {τ : Trivialization G (π G F)} [MemTrivializationAtlas τ]

/-- **One chart term of `P ⊗ 1` in the Sobolev norms of `M × N`.** Let `Op_e(a)` be the chart
quantization of a symbol `a` of order `m ≥ 0` in a chart `e` of `M` and frames `t₀`, `t₁`, with
cutoffs `φ`, `ψ`, and let `θ`, `θ'` be cutoffs in a chart `e'` of `N` with `θ' = 1` on the support
of `θ`, where the sources of `e` and `e'` lie in the base sets of the frames `t₀`, `t₁` and `τ`.
Let `Q_ε` be the chart quantization in the product chart `c = e.prodEuclidean e'`, with cutoffs
`φ ⊠ θ` and `ψ ⊠ θ'`, of the lift of `a ⊗ 1` cut off near the axis of the first factor
(`TauCeti.ClassicalSymbol.conicLift`), a classical operator `Γ(E₀ ⊠ F) → Γ(E₁ ⊠ F)` of order
`m` on `M × N`. Read sections of `E₀ ⊠ F` and of `E₁ ⊠ F` with any chart and frame data of
`M × N`, those of `E₀ ⊠ F` with cutoffs adding up to `1` and frame cutoffs equal to `1` over
them. For every real `r` there is `C` such that, for every finite sum of pure tensors
`σ = ∑ₖ sₖ ⊠ uₖ` and `σ' = ∑ₖ Op_e(a) sₖ ⊠ θ uₖ`,

`‖σ' - Q_ε σ‖_{H^{r - m}(M × N)} ≤ C ε ^ m ‖σ‖_{H^r(M × N)}`,

uniformly in the conic cutoff, the frequency cutoff, `ε > 0`, `R ≥ max 1 ε⁻¹` and the finite
sum. -/
theorem exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_rTensor_le
    (hm : 0 ≤ m) (hE₀ : e.source ⊆ t₀.baseSet) (hE₁ : e.source ⊆ t₁.baseSet)
    (hτ : e'.source ⊆ τ.baseSet) (φ ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ))
    {θ θ' : 𝓓(⟨e'.target, e'.open_target⟩, ℝ)} (hθθ' : EqOn θ' 1 (support θ))
    (a : ClassicalSymbol n V₀ V₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
        {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯},
        (∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = ∑ k ∈ S, (e.sectionChartQuantization he t₀ t₁ φ ψ
          ((e.symm_image_tsupport_subset_source φ).trans hE₁)
          ((e.symm_image_tsupport_subset_source ψ).trans hE₀) a (s k) p.1 ⊗ₜ[ℂ]
          (e'.cutoffPullback he' θ 1 p.2 • u k p.2) : ExternalTensor ℂ E₁ F p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' -
          (e.prodEuclidean e').sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
            (t₀.externalTensor ℂ τ) (t₁.externalTensor ℂ τ) (e.prodEuclideanCutoff e' φ θ)
            (e.prodEuclideanCutoff e' ψ θ')
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₁ hτ))
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₀ hτ))
            ((a.rTensor G).conicLift ((fstL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  have hc := OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he'
  have hc₀E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₀ hτ
    (e := e) (e' := e')
  have hc₁E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE₁ hτ
    (e := e) (e' := e')
  -- Cutoffs `Ξ = Ξ₁ ⊠ Ξ₂` equal to `1` on the support of `φ ⊠ θ` and `Ξ' = Ψ₁ ⊠ Θ₂` equal to `1`
  -- on that of `ψ ⊠ θ'`, through which the two sides are read in the product chart.
  obtain ⟨Ξ₁, Ξ₂, hΞ₁, hΞ₂, hΞ1⟩ := OpenPartialHomeomorph.exists_prodEuclideanCutoff_eqOn_one φ θ
  obtain ⟨Ψ₁, Θ₂, -, -, hΞ'1⟩ := OpenPartialHomeomorph.exists_prodEuclideanCutoff_eqOn_one ψ θ'
  let Ξ := e.prodEuclideanCutoff e' Ξ₁ Ξ₂
  let Ξ' := e.prodEuclideanCutoff e' Ψ₁ Θ₂
  have hΞE : (e.prodEuclidean e').symm '' tsupport Ξ ⊆ (t₁.externalTensor ℂ τ).baseSet :=
    ((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₁E
  have hΞ'E : (e.prodEuclidean e').symm '' tsupport Ξ' ⊆ (t₀.externalTensor ℂ τ).baseSet :=
    ((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₀E
  -- The comparison in the product chart, read in the Sobolev norms of `M × N`.
  obtain ⟨C, hC, hest⟩ :=
    exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_rTensor_le
    he he' t₀ t₁ τ hm ((e.symm_image_tsupport_subset_source φ).trans hE₁)
    ((e.symm_image_tsupport_subset_source ψ).trans hE₀)
    ((e'.symm_image_tsupport_subset_source θ').trans hτ) hθθ' hΞE hΞ1 hΞ'E hΞ'1 a r
  obtain ⟨K, hK, hKest⟩ := exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le
    (t := T₀) (hρ := hρ₀) (b := b₀) (he' := hc₁) (φ := ψ₁) (t' := T₁) (χ := ρ₁) (hχ := hρ₁)
    (b' := b₁) hψ₀ hρψ₀ hc hc₁E Ξ Ξ'
    (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₀E) r (r - m)
  refine ⟨K * C, by positivity, fun χ f ε R hε hR₁ hR κ S s u σ σ' hσ hσ' ↦ ?_⟩
  -- The difference lives where `Ξ`, read on `M × N`, is `1`.
  refine (hKest _ σ _ (by positivity)
    (cutoffPullback_prodEuclideanCutoff_eq_one_of_sub_sectionChartQuantization_apply_ne_zero he he'
      _ hΞ₁ hΞ₂ fun p h ↦ ?_) (hest χ f hε hR₁ hR hσ hσ')).trans_eq (by ring)
  rw [hσ'] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨OpenPartialHomeomorph.cutoffPullback_ne_zero_of_sectionChartQuantization_apply_ne_zero
      he _ _ _ _ _ _ a (s k) fun h₀ ↦ hk (by rw [h₀]; exact ExternalTensor.zero_tmul _),
    fun h₀ ↦ hk (by rw [h₀, zero_smul]; exact ExternalTensor.tmul_zero _)⟩

/-- **The chart terms of `P ⊗ 1` summed, in the Sobolev norms of `M × N`.** Let `Op_{eᵢ}(aᵢ)` be
finitely many chart quantizations of symbols `aᵢ` of order `m ≥ 0` in charts `eᵢ` of `M` and
frames `t₀ᵢ`, `t₁ᵢ`, and let `θⱼ` be cutoffs in charts `e'ⱼ` of `N` whose pullbacks add up to
`1`, with `θ'ⱼ = 1` on the support of `θⱼ`, where the sources of the charts lie in the base sets of
the frames. Let `Q_ε = ∑ᵢ ∑ⱼ Q_{ε,ij}` be the sum of the chart quantizations in the product charts
`eᵢ.prodEuclidean e'ⱼ`, with cutoffs `φᵢ ⊠ θⱼ` and `ψᵢ ⊠ θ'ⱼ`, of the lifts of `aᵢ ⊗ 1` cut off
near the axis of the first factor, a classical operator `Γ(E₀ ⊠ F) → Γ(E₁ ⊠ F)` of order `m` on
`M × N`. Read sections of `E₀ ⊠ F` and of `E₁ ⊠ F` with any chart and frame data of `M × N`, those
of `E₀ ⊠ F` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them. For every real
`r` there is `C` such that, for every finite sum of pure tensors `σ = ∑ₖ sₖ ⊠ uₖ` and
`σ' = ∑ₖ (∑ᵢ Op_{eᵢ}(aᵢ)) sₖ ⊠ uₖ`,

`‖σ' - Q_ε σ‖_{H^{r - m}(M × N)} ≤ C ε ^ m ‖σ‖_{H^r(M × N)}`,

uniformly in the conic cutoff, the frequency cutoff, `ε > 0`, `R ≥ max 1 ε⁻¹` and the finite
sum. -/
theorem exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_rTensor_le
    (hm : 0 ≤ m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ : ι' → Trivialization G (π G F)} [∀ j, MemTrivializationAtlas (τ j)]
    (hτ : ∀ j, (e' j).source ⊆ (τ j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
        {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G, ExternalTensor ℂ E₀ F⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯},
        (∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = ∑ k ∈ S, ((∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) (s k) p.1 ⊗ₜ[ℂ]
          u k p.2 : ExternalTensor ℂ E₁ F p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' - ∑ i, ∑ j,
          ((e i).prodEuclidean (e' j)).sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
            ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
            ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
            ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
            ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hτ j)))
            ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hτ j)))
            (((a i).rTensor G).conicLift ((fstL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  choose C hC0 hC using fun ij : ι × ι' ↦
    exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_rTensor_le
      (he ij.1) (he' ij.2) (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀)
      (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm
      (hE₀ ij.1) (hE₁ ij.1) (hτ ij.2) (φ ij.1) (ψ ij.1) (hθθ' ij.2) (a ij.1) hψ₀ hρψ₀ r
  refine ⟨∑ ij, C ij, Finset.sum_nonneg fun ij _ ↦ hC0 ij,
    fun χ f ε R hε hR₁ hR κ S s u σ σ' hσ hσ' ↦ ?_⟩
  -- The pieces `σ'ᵢⱼ = ∑ₖ Op_{eᵢ}(aᵢ) sₖ ⊠ θⱼ uₖ` of `σ'`, as smooth sections of `E₁ ⊠ F`.
  set σ'' : ι × ι' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
      ExternalTensor ℂ E₁ F⟯ := fun ij ↦ ∑ k ∈ S,
    (((e ij.1).sectionChartQuantization (he ij.1) (t₀ ij.1) (t₁ ij.1) (φ ij.1) (ψ ij.1)
      (((e ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hE₁ ij.1))
      (((e ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hE₀ ij.1)) (a ij.1)
        (s k)).externalTensorComplex
      ((e' ij.2).cutoffPullback (he' ij.2) (θ ij.2) 1 • u k)).prodEuclideanChartedSpace
    with hσ''
  have hσ''p (ij : ι × ι') (p : M × N) : σ'' ij p = ∑ k ∈ S, ((e ij.1).sectionChartQuantization
      (he ij.1) (t₀ ij.1) (t₁ ij.1) (φ ij.1) (ψ ij.1)
      (((e ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hE₁ ij.1))
      (((e ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hE₀ ij.1)) (a ij.1) (s k)
        p.1 ⊗ₜ[ℂ] ((e' ij.2).cutoffPullback (he' ij.2) (θ ij.2) 1 p.2 • u k p.2) :
        ExternalTensor ℂ E₁ F p) := by
    rw [hσ'', ContMDiffSection.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContMDiffSection.prodEuclideanChartedSpace_apply,
      ContMDiffSection.externalTensorComplex_apply, ContMDiffSection.smul_apply]
  -- Since the `θⱼ` add up to `1`, `σ'` is the sum of the pieces.
  have hsum : σ' = ∑ i, ∑ j, σ'' (i, j) := by
    ext p
    rw [hσ' p, ContMDiffSection.coe_sum, Finset.sum_apply]
    simp_rw [ContMDiffSection.coe_sum, Finset.sum_apply, hσ''p]
    conv_rhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [← one_smul ℝ (u k p.2), ← hθ p.2, Finset.sum_smul]
    rw [LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
      ExternalTensor.sum_tmul]
    simp_rw [ExternalTensor.tmul_sum]
  rw [hsum, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (∑ j, (σ'' (i, j) - _))‖
      ≤ ∑ i, ∑ j, C (i, j) * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [map_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          hC (i, j) χ f hε hR₁ hR hσ (hσ''p (i, j)))
    _ = _ := by
        rw [← Fintype.sum_prod_type', Finset.sum_mul, Finset.sum_mul]

/-- **The chart terms of `P ⊗ 1` are close to `Q_ε` in operator norm on `H^r(M × N)`.** In the
setting of
`TauCeti.exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_rTensor_le`,
let `M` and `N` be compact and let `T : H^r(M × N; E₀ ⊠ F) → H^{r - m}(M × N; E₁ ⊠ F)` be a
continuous linear map sending every pure tensor `s ⊠ u` to `(∑ᵢ Op_{eᵢ}(aᵢ)) s ⊠ u`. There is at
most one such map (`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`). Then there is `C`
such that

`‖T - Q_ε‖ ≤ C ε ^ m`

for the extension of the classical operator `Q_ε` to
`H^r(M × N; E₀ ⊠ F) → H^{r - m}(M × N; E₁ ⊠ F)` (`TauCeti.sectionChartSobolevExtension`),
uniformly in the conic cutoff, the frequency cutoff, `ε > 0` and `R ≥ max 1 ε⁻¹`. -/
theorem exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le
    [CompactSpace M] [CompactSpace N] [ContMDiffVectorBundle ∞ G F 𝓘(ℝ, CoordinateSpace n')]
    (hm : 0 ≤ m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ : ι' → Trivialization G (π G F)} [∀ j, MemTrivializationAtlas (τ j)]
    (hτ : ∀ j, (e' j).source ⊆ (τ j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
          sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
        (∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯)
          (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G,
            ExternalTensor ℂ E₀ F⟯)
          (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
            ExternalTensor ℂ E₁ F⟯),
          (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
          (∀ p, σ' p = ((∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
            (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
            (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) s p.1 ⊗ₜ[ℂ]
            u p.2 : ExternalTensor ℂ E₁ F p)) →
          T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
            toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
        ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (∑ i, ∑ j,
          ((e i).prodEuclidean (e' j)).sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
            ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
            ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
            ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
            ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hτ j)))
            ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hτ j)))
            (((a i).rTensor G).conicLift ((fstL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) r (r - m)‖ ≤
          C * ε ^ m := by
  obtain ⟨C, hC, hest⟩ :=
    exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_rTensor_le
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm he hE₀ hE₁ φ ψ a he' hτ hθ hθθ'
      hψ₀ hρψ₀ r
  refine ⟨C, hC, fun χ f ε R hε hR₁ hR T hT ↦ ?_⟩
  -- Finite sums of pure tensors are dense, so it suffices to bound `(T - Q_ε) σ` for them.
  refine norm_sub_sectionChartSobolevExtension_le_of_forall_sum_tmul hψ₀ hρψ₀ (by positivity) ?_
    _ (fun u ↦ u) hT fun hσ hσ' ↦ ?_
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        _ _ _ _ _ _ _ _
  · simpa only [LinearMap.sum_apply] using hest χ f hε hR₁ hR hσ hσ'

end Fst

/-! ### Chart terms of `1 ⊗ Q` in the Sobolev norms of `M × N` -/

section Snd

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℂ G₀] [FiniteDimensional ℂ G₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace G₀ F₀)] [∀ y, AddCommGroup (F₀ y)]
  [∀ y, Module ℝ (F₀ y)] [∀ y, Module ℂ (F₀ y)] [∀ y, TopologicalSpace (F₀ y)]
  [FiberBundle G₀ F₀] [VectorBundle ℝ G₀ F₀] [VectorBundle ℂ G₀ F₀]
  [ContMDiffVectorBundle ∞ G₀ F₀ 𝓘(ℝ, CoordinateSpace n')]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace G₁ F₁)] [∀ y, AddCommGroup (F₁ y)]
  [∀ y, Module ℝ (F₁ y)] [∀ y, Module ℂ (F₁ y)] [∀ y, TopologicalSpace (F₁ y)]
  [FiberBundle G₁ F₁] [VectorBundle ℝ G₁ F₁] [VectorBundle ℂ G₁ F₁]
  [ContMDiffVectorBundle ∞ G₁ F₁ 𝓘(ℝ, CoordinateSpace n')]
  {m : ℝ}

attribute [local instance] prodEuclideanChartedSpace

variable [VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V G₀) (π _ (ExternalTensor ℂ E F₀))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V G₀)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V G₁) (π _ (ExternalTensor ℂ E F₁))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V G₁)}
  {e : OpenPartialHomeomorph M (CoordinateSpace n)}
  {e' : OpenPartialHomeomorph N (CoordinateSpace n')}
  (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (he' : e' ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
  {t : Trivialization V (π V E)} [MemTrivializationAtlas t]
  {τ₀ : Trivialization G₀ (π G₀ F₀)} [MemTrivializationAtlas τ₀]
  {τ₁ : Trivialization G₁ (π G₁ F₁)} [MemTrivializationAtlas τ₁]

/-- **One chart term of `1 ⊗ Q` in the Sobolev norms of `M × N`.** Let `Op_{e'}(b)` be the chart
quantization of a symbol `b` of order `m ≥ 0` in a chart `e'` of `N` and frames `τ₀`, `τ₁`, with
cutoffs `φ`, `ψ`, and let `θ`, `θ'` be cutoffs in a chart `e` of `M` with `θ' = 1` on the support
of `θ`, where the sources of `e` and `e'` lie in the base sets of the frames `t`, `τ₀` and `τ₁`.
Let `Q_ε` be the chart quantization in the product chart `c = e.prodEuclidean e'`, with cutoffs
`θ ⊠ φ` and `θ' ⊠ ψ`, of the lift of `1 ⊗ b` cut off near the axis of the second factor
(`TauCeti.ClassicalSymbol.conicLift`), a classical operator `Γ(E ⊠ F₀) → Γ(E ⊠ F₁)` of order
`m` on `M × N`. Read sections of `E ⊠ F₀` and of `E ⊠ F₁` with any chart and frame data of
`M × N`, those of `E ⊠ F₀` with cutoffs adding up to `1` and frame cutoffs equal to `1` over
them. For every real `r` there is `C` such that, for every finite sum of pure tensors
`σ = ∑ₖ sₖ ⊠ uₖ` and `σ' = ∑ₖ θ sₖ ⊠ Op_{e'}(b) uₖ`,

`‖σ' - Q_ε σ‖_{H^{r - m}(M × N)} ≤ C ε ^ m ‖σ‖_{H^r(M × N)}`,

uniformly in the conic cutoff, the frequency cutoff, `ε > 0`, `R ≥ max 1 ε⁻¹` and the finite
sum. -/
theorem exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_lTensor_le
    (hm : 0 ≤ m) (hE : e.source ⊆ t.baseSet) (hτ₀ : e'.source ⊆ τ₀.baseSet)
    (hτ₁ : e'.source ⊆ τ₁.baseSet) (φ ψ : 𝓓(⟨e'.target, e'.open_target⟩, ℝ))
    {θ θ' : 𝓓(⟨e.target, e.open_target⟩, ℝ)} (hθθ' : EqOn θ' 1 (support θ))
    (b : ClassicalSymbol n' G₀ G₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
        {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯},
        (∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = ∑ k ∈ S, ((e.cutoffPullback he θ 1 p.1 • s k p.1) ⊗ₜ[ℂ]
          e'.sectionChartQuantization he' τ₀ τ₁ φ ψ
            ((e'.symm_image_tsupport_subset_source φ).trans hτ₁)
            ((e'.symm_image_tsupport_subset_source ψ).trans hτ₀) b (u k) p.2 :
          ExternalTensor ℂ E F₁ p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' -
          (e.prodEuclidean e').sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he')
            (t.externalTensor ℂ τ₀) (t.externalTensor ℂ τ₁) (e.prodEuclideanCutoff e' θ φ)
            (e.prodEuclideanCutoff e' θ' ψ)
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₁))
            (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₀))
            ((b.lTensor V).conicLift ((sndL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  have hc := OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas he he'
  have hc₀E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₀
    (e := e) (e' := e')
  have hc₁E := Trivialization.prodEuclidean_source_subset_baseSet_externalTensor hE hτ₁
    (e := e) (e' := e')
  -- Cutoffs `Ξ = Ξ₁ ⊠ Ξ₂` equal to `1` on the support of `θ ⊠ φ` and `Ξ' = Θ₁ ⊠ Ψ₂` equal to `1`
  -- on that of `θ' ⊠ ψ`, through which the two sides are read in the product chart.
  obtain ⟨Ξ₁, Ξ₂, hΞ₁, hΞ₂, hΞ1⟩ := OpenPartialHomeomorph.exists_prodEuclideanCutoff_eqOn_one θ φ
  obtain ⟨Θ₁, Ψ₂, -, -, hΞ'1⟩ := OpenPartialHomeomorph.exists_prodEuclideanCutoff_eqOn_one θ' ψ
  let Ξ := e.prodEuclideanCutoff e' Ξ₁ Ξ₂
  let Ξ' := e.prodEuclideanCutoff e' Θ₁ Ψ₂
  -- The comparison in the product chart, read in the Sobolev norms of `M × N`.
  obtain ⟨C, hC, hest⟩ :=
    exists_eLpNorm_fourier_sectionCutoffPushforwardSchwartz_sub_conicLift_lTensor_le
    he he' t τ₀ τ₁ hm ((e'.symm_image_tsupport_subset_source φ).trans hτ₁)
    ((e'.symm_image_tsupport_subset_source ψ).trans hτ₀)
    ((e.symm_image_tsupport_subset_source θ').trans hE) hθθ'
    (((e.prodEuclidean e').symm_image_tsupport_subset_source Ξ).trans hc₁E) hΞ1
    (((e.prodEuclidean e').symm_image_tsupport_subset_source Ξ').trans hc₀E) hΞ'1 b r
  obtain ⟨K, hK, hKest⟩ := exists_norm_sectionChartReading_le_of_eLpNorm_fourier_le
    (t := T₀) (hρ := hρ₀) (b := b₀) (he' := hc₁) (φ := ψ₁) (t' := T₁) (χ := ρ₁) (hχ := hρ₁)
    (b' := b₁) hψ₀ hρψ₀ hc hc₁E Ξ Ξ'
    (((e.prodEuclidean e').symm_image_tsupport_subset_source _).trans hc₀E) r (r - m)
  refine ⟨K * C, by positivity, fun χ f ε R hε hR₁ hR κ S s u σ σ' hσ hσ' ↦ ?_⟩
  -- The difference lives where `Ξ`, read on `M × N`, is `1`.
  refine (hKest _ σ _ (by positivity)
    (cutoffPullback_prodEuclideanCutoff_eq_one_of_sub_sectionChartQuantization_apply_ne_zero he he'
      _ hΞ₁ hΞ₂ fun p h ↦ ?_) (hest χ f hε hR₁ hR hσ hσ')).trans_eq (by ring)
  rw [hσ'] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨fun h₀ ↦ hk (by rw [h₀, zero_smul]; exact ExternalTensor.zero_tmul _),
    OpenPartialHomeomorph.cutoffPullback_ne_zero_of_sectionChartQuantization_apply_ne_zero
      he' _ _ _ _ _ _ b (u k) fun h₀ ↦ hk (by rw [h₀]; exact ExternalTensor.tmul_zero _)⟩

/-- **The chart terms of `1 ⊗ Q` summed, in the Sobolev norms of `M × N`.** Let `Op_{e'ᵢ}(bᵢ)` be
finitely many chart quantizations of symbols `bᵢ` of order `m ≥ 0` in charts `e'ᵢ` of `N` and
frames `τ₀ᵢ`, `τ₁ᵢ`, and let `θⱼ` be cutoffs in charts `eⱼ` of `M` whose pullbacks add up to `1`,
with `θ'ⱼ = 1` on the support of `θⱼ`, where the sources of the charts lie in the base sets of the
frames. Let `Q_ε = ∑ᵢ ∑ⱼ Q_{ε,ij}` be the sum of the chart quantizations in the product charts
`eⱼ.prodEuclidean e'ᵢ`, with cutoffs `θⱼ ⊠ φᵢ` and `θ'ⱼ ⊠ ψᵢ`, of the lifts of `1 ⊗ bᵢ` cut off
near the axis of the second factor, a classical operator `Γ(E ⊠ F₀) → Γ(E ⊠ F₁)` of order `m` on
`M × N`. Read sections of `E ⊠ F₀` and of `E ⊠ F₁` with any chart and frame data of `M × N`, those
of `E ⊠ F₀` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them. For every real
`r` there is `C` such that, for every finite sum of pure tensors `σ = ∑ₖ sₖ ⊠ uₖ` and
`σ' = ∑ₖ sₖ ⊠ (∑ᵢ Op_{e'ᵢ}(bᵢ)) uₖ`,

`‖σ' - Q_ε σ‖_{H^{r - m}(M × N)} ≤ C ε ^ m ‖σ‖_{H^r(M × N)}`,

uniformly in the conic cutoff, the frequency cutoff, `ε > 0`, `R ≥ max 1 ε⁻¹` and the finite
sum. -/
theorem exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_lTensor_le
    (hm : 0 ≤ m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    {e : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι' → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (t j)]
    (hE : ∀ j, (e j).source ⊆ (t j).baseSet) {θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ {κ : Type*} {S : Finset κ} {s : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
        {u : κ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯}
        {σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀, ExternalTensor ℂ E F₀⟯}
        {σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯},
        (∀ p, σ p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] u k p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = ∑ k ∈ S, (s k p.1 ⊗ₜ[ℂ] (∑ i, (e' i).sectionChartQuantization (he' i)
          (τ₀ i) (τ₁ i) (φ i) (ψ i)
          (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
          (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i)) (u k) p.2 :
          ExternalTensor ℂ E F₁ p)) →
        ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (σ' - ∑ i, ∑ j,
          ((e j).prodEuclidean (e' i)).sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
            ((t j).externalTensor ℂ (τ₀ i)) ((t j).externalTensor ℂ (τ₁ i))
            ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i))
            ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
            ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₁ i)))
            ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₀ i)))
            (((b i).lTensor V).conicLift ((sndL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) σ)‖ ≤
          C * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  choose C hC0 hC using fun ij : ι × ι' ↦
    exists_norm_sectionChartReading_sub_sectionChartQuantization_conicLift_lTensor_le
      (he ij.2) (he' ij.1) (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀)
      (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm
      (hE ij.2) (hτ₀ ij.1) (hτ₁ ij.1) (φ ij.1) (ψ ij.1) (hθθ' ij.2) (b ij.1) hψ₀ hρψ₀ r
  refine ⟨∑ ij, C ij, Finset.sum_nonneg fun ij _ ↦ hC0 ij,
    fun χ f ε R hε hR₁ hR κ S s u σ σ' hσ hσ' ↦ ?_⟩
  -- The pieces `σ'ᵢⱼ = ∑ₖ θⱼ sₖ ⊠ Op_{e'ᵢ}(bᵢ) uₖ` of `σ'`, as smooth sections of `E ⊠ F₁`.
  let σ'' : ι × ι' → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
      ExternalTensor ℂ E F₁⟯ := fun ij ↦ ∑ k ∈ S,
    (((e ij.2).cutoffPullback (he ij.2) (θ ij.2) 1 • s k).externalTensorComplex
      ((e' ij.1).sectionChartQuantization (he' ij.1) (τ₀ ij.1) (τ₁ ij.1) (φ ij.1) (ψ ij.1)
        (((e' ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hτ₁ ij.1))
        (((e' ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hτ₀ ij.1)) (b ij.1)
        (u k))).prodEuclideanChartedSpace
  have hσ''p (ij : ι × ι') (p : M × N) : σ'' ij p =
      ∑ k ∈ S, (((e ij.2).cutoffPullback (he ij.2) (θ ij.2) 1 p.1 • s k p.1) ⊗ₜ[ℂ]
        (e' ij.1).sectionChartQuantization (he' ij.1) (τ₀ ij.1) (τ₁ ij.1) (φ ij.1) (ψ ij.1)
        (((e' ij.1).symm_image_tsupport_subset_source (φ ij.1)).trans (hτ₁ ij.1))
        (((e' ij.1).symm_image_tsupport_subset_source (ψ ij.1)).trans (hτ₀ ij.1)) (b ij.1) (u k)
          p.2 : ExternalTensor ℂ E F₁ p) := by
    rw [ContMDiffSection.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContMDiffSection.prodEuclideanChartedSpace_apply,
      ContMDiffSection.externalTensorComplex_apply, ContMDiffSection.smul_apply]
  -- Since the `θⱼ` add up to `1`, `σ'` is the sum of the pieces.
  have hsum : σ' = ∑ i, ∑ j, σ'' (i, j) := by
    ext p
    rw [hσ' p, ContMDiffSection.coe_sum, Finset.sum_apply]
    simp_rw [ContMDiffSection.coe_sum, Finset.sum_apply, hσ''p]
    conv_rhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => rw [← one_smul ℝ (s k p.1), ← hθ p.1, Finset.sum_smul]
    rw [LinearMap.sum_apply, ContMDiffSection.coe_sum, Finset.sum_apply,
      ExternalTensor.tmul_sum]
    simp_rw [ExternalTensor.sum_tmul]
  rw [hsum, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) (∑ j, (σ'' (i, j) - _))‖
      ≤ ∑ i, ∑ j, C (i, j) * ε ^ m * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [map_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          hC (i, j) χ f hε hR₁ hR hσ (hσ''p (i, j)))
    _ = _ := by
        rw [← Fintype.sum_prod_type', Finset.sum_mul, Finset.sum_mul]

/-- **The chart terms of `1 ⊗ Q` are close to `Q_ε` in operator norm on `H^r(M × N)`.** In the
setting of
`TauCeti.exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_lTensor_le`,
let `M` and `N` be compact and let `T : H^r(M × N; E ⊠ F₀) → H^{r - m}(M × N; E ⊠ F₁)` be a
continuous linear map sending every pure tensor `s ⊠ u` to `s ⊠ (∑ᵢ Op_{e'ᵢ}(bᵢ)) u`. There is at
most one such map (`TauCeti.ext_toSectionChartSobolevSpace_of_forall_eq_tmul`). Then there is `C`
such that

`‖T - Q_ε‖ ≤ C ε ^ m`

for the extension of the classical operator `Q_ε` to
`H^r(M × N; E ⊠ F₀) → H^{r - m}(M × N; E ⊠ F₁)` (`TauCeti.sectionChartSobolevExtension`),
uniformly in the conic cutoff, the frequency cutoff, `ε > 0` and `R ≥ max 1 ε⁻¹`. -/
theorem exists_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_le
    [CompactSpace M] [CompactSpace N] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    (hm : 0 ≤ m) {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    {e : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι' → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (t j)]
    (hE : ∀ j, (e j).source ⊆ (t j).baseSet) {θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
      (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
      ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
          sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
        (∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯)
          (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀,
            ExternalTensor ℂ E F₀⟯)
          (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
            ExternalTensor ℂ E F₁⟯),
          (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
          (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] (∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i)
            (φ i) (ψ i) (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
            (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i)) u p.2 :
            ExternalTensor ℂ E F₁ p)) →
          T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
            toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
        ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (∑ i, ∑ j,
          ((e j).prodEuclidean (e' i)).sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
            ((t j).externalTensor ℂ (τ₀ i)) ((t j).externalTensor ℂ (τ₁ i))
            ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i))
            ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
            ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₁ i)))
            ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₀ i)))
            (((b i).lTensor V).conicLift ((sndL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) r (r - m)‖ ≤
          C * ε ^ m := by
  obtain ⟨C, hC, hest⟩ :=
    exists_norm_sectionChartReading_sub_sum_sectionChartQuantization_conicLift_lTensor_le
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm he' hτ₀ hτ₁ φ ψ b he hE hθ
      hθθ' hψ₀ hρψ₀ r
  refine ⟨C, hC, fun χ f ε R hε hR₁ hR T hT ↦ ?_⟩
  -- Finite sums of pure tensors are dense, so it suffices to bound `(T - Q_ε) σ` for them.
  refine norm_sub_sectionChartSobolevExtension_le_of_forall_sum_tmul hψ₀ hρψ₀ (by positivity) ?_
    (fun s ↦ s) _ hT fun hσ hσ' ↦ ?_
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        _ _ _ _ _ _ _ _
  · simpa only [LinearMap.sum_apply] using hest χ f hε hR₁ hR hσ hσ'

end Snd

/-! ### Comparison of chart data of `M × N` with product data -/

section ProductData

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℂ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℂ F V]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {W : N → Type*} [TopologicalSpace (TotalSpace G W)] [∀ y, AddCommGroup (W y)]
  [∀ y, Module ℂ (W y)] [∀ y, TopologicalSpace (W y)] [FiberBundle G W] [VectorBundle ℂ G W]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℂ F'] [FiniteDimensional ℂ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')] [∀ x, AddCommGroup (V' x)]
  [∀ x, Module ℂ (V' x)] [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V'] [VectorBundle ℂ F' V']
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
  {W' : N → Type*} [TopologicalSpace (TotalSpace G' W')] [∀ y, AddCommGroup (W' y)]
  [∀ y, Module ℂ (W' y)] [∀ y, TopologicalSpace (W' y)] [FiberBundle G' W']
  [VectorBundle ℂ G' W']

attribute [local instance] prodEuclideanChartedSpace

variable [∀ p, Module ℝ (ExternalTensor ℂ V W p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F G) (ExternalTensor ℂ V W)
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [∀ p, Module ℝ (ExternalTensor ℂ V' W' p)]
  [VectorBundle ℝ (ProjectiveTensor ℂ F' G') (ExternalTensor ℂ V' W')]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ F' G') (ExternalTensor ℂ V' W')
    𝓘(ℝ, CoordinateSpace (n + n'))]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ F G) (π _ (ExternalTensor ℂ V W))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ F G)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ F' G') (π _ (ExternalTensor ℂ V' W'))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ F' G')}

variable (hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀) in
/-- **Product chart data are dominated by chart data of `M × N`.** Read the sections of `V ⊠ W`
over `M × N` with chart data whose cutoffs add up to `1` and frame cutoffs equal to `1` over them.
For `p ≤ r`, the chart norm of order `p` in the product data built from any chart data of `V` and
`W` is bounded by a constant times the chart norm of order `r` in the given data. -/
theorem exists_norm_sectionChartReading_prodEuclidean_le
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {p r : ℝ} (hpr : p ≤ r)
    {ι ι' κ κ' : Type*} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (t : ι → Trivialization F (π F V))
    [∀ i, MemTrivializationAtlas (t i)] (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ F)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)) (t' : ι' → Trivialization G (π G W))
    [∀ j, MemTrivializationAtlas (t' j)] (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n'), N; ℝ⟯)
    (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet) (b' : Module.Basis κ' ℂ G) :
    ∃ C, ∀ σ, ‖sectionChartReading (fun ij : ι × ι' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
      (fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
      (fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
      (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ ij.1) (hχ ij.2)) (ProjectiveTensor.basis b b') p σ‖ ≤
      C * ‖sectionChartReading hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ‖ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_apply_le (t := T₀) (hρ := hρ₀) (b := b₀)
    (he' := fun ij : ι × ι' ↦
      OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he ij.1) (he' ij.2))
    (φ := fun ij ↦ (e ij.1).prodEuclideanCutoff (e' ij.2) (ψ ij.1) (φ ij.2))
    (t' := fun ij ↦ (t ij.1).externalTensor ℂ (t' ij.2))
    (χ := fun ij ↦ (ρ ij.1).prodEuclideanMul (χ ij.2))
    (hχ := fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρ ij.1) (hχ ij.2)) (b' := ProjectiveTensor.basis b b')
    id_mem_sectionClassicalPseudodifferentialOperators hψ₀ hρψ₀ (q := p) (s := r) (by linarith)
  exact ⟨C, hC⟩

variable (hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁) in
/-- **Chart data of `M × N` are dominated by product chart data.** Read the sections of `V' ⊠ W'`
over `M × N` with the product data built from chart data of `V'` and `W'` whose cutoffs add up to
`1` and frame cutoffs equal to `1` over them. For `q ≤ p`, the chart norm of order `q` in any chart
data of `M × N` is bounded by a constant times the chart norm of order `p` in the product data. -/
theorem exists_norm_sectionChartReading_le_prodEuclidean
    {ι₂ ι₂' κ₂ κ₂' : Type*} [Fintype ι₂] [Fintype ι₂'] [Fintype κ₂] [Fintype κ₂']
    {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)) (t₂ : ι₂ → Trivialization F' (π F' V'))
    [∀ i, MemTrivializationAtlas (t₂ i)] (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet) (b₂ : Module.Basis κ₂ ℂ F')
    {e₂' : ι₂' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he₂' : ∀ j, e₂' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    (φ₂ : ∀ j, 𝓓(⟨(e₂' j).target, (e₂' j).open_target⟩, ℝ))
    (t₂' : ι₂' → Trivialization G' (π G' W')) [∀ j, MemTrivializationAtlas (t₂' j)]
    (χ₂ : ι₂' → C^∞⟮𝓘(ℝ, CoordinateSpace n'), N; ℝ⟯)
    (hχ₂ : ∀ j, tsupport (χ₂ j) ⊆ (t₂' j).baseSet) (b₂' : Module.Basis κ₂' ℂ G')
    (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
    (hρψ₂ : ∀ i, ∀ z ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm z) = 1)
    (hφ₂ : ∀ y, ∑ j, (e₂' j).cutoffPullback (he₂' j) (φ₂ j) 1 y = 1)
    (hχφ₂ : ∀ j, ∀ z ∈ tsupport (φ₂ j), χ₂ j ((e₂' j).symm z) = 1) {p q : ℝ} (hqp : q ≤ p) :
    ∃ C, ∀ τ, ‖sectionChartReading hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q τ‖ ≤ C * ‖sectionChartReading
      (fun ij : ι₂ × ι₂' ↦
        OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he₂ ij.1) (he₂' ij.2))
      (fun ij ↦ (e₂ ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ₂ ij.1) (φ₂ ij.2))
      (fun ij ↦ (t₂ ij.1).externalTensor ℂ (t₂' ij.2))
      (fun ij ↦ (ρ₂ ij.1).prodEuclideanMul (χ₂ ij.2))
      (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
        (hρ₂ ij.1) (hχ₂ ij.2)) (ProjectiveTensor.basis b₂ b₂') p τ‖ := by
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  obtain ⟨C, hC⟩ := exists_norm_sectionChartReading_apply_le (he' := hc₁) (φ := ψ₁) (t' := T₁)
    (χ := ρ₁) (hχ := hρ₁) (b' := b₁)
    (he := fun ij : ι₂ × ι₂' ↦
      OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he₂ ij.1) (he₂' ij.2))
    (ψ := fun ij ↦ (e₂ ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ₂ ij.1) (φ₂ ij.2))
    (t := fun ij ↦ (t₂ ij.1).externalTensor ℂ (t₂' ij.2))
    (ρ := fun ij ↦ (ρ₂ ij.1).prodEuclideanMul (χ₂ ij.2))
    (hρ := fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
      (hρ₂ ij.1) (hχ₂ ij.2)) (b := ProjectiveTensor.basis b₂ b₂')
    id_mem_sectionClassicalPseudodifferentialOperators
    (OpenPartialHomeomorph.sum_cutoffPullback_prodEuclideanCutoff_one_apply he₂ he₂' hψ₂ hφ₂)
    (fun ij ↦ ContMDiffMap.prodEuclideanMul_prodEuclidean_symm_eq_one (hρψ₂ ij.1) (hχφ₂ ij.2))
    (q := q) (s := p) (by linarith)
  exact ⟨C, hC⟩

end ProductData

end TauCeti
