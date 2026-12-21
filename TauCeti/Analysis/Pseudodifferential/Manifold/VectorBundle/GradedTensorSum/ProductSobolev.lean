/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Completion.ExternalTensor.L2
import TauCeti.Analysis.InnerProductSpace.TensorProduct.Completion.Prod

/-!
# The graph norm of `D_P ⊗ 1 + Γ ⊗ D_Q` and the Sobolev norm of `H¹(M × N)`

Let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators
of order `1` between Hermitian bundles over compact manifolds `M` and `N`, with elliptic classical
formal adjoints `P'` and `Q'`, and let `D = D_P ⊗ 1 + Γ ⊗ D_Q` be the graded tensor sum of the
Hermitian dilations of their realizations on `(L²(E) ⊕ L²(F)) ⊗̂ (L²(E₂) ⊕ L²(F₂))`
(`HilbertBasis.gradedTensorSum`). Its domain is the intersection of the partial Sobolev spaces
`(H¹(M; E) ⊕ H¹(M; F)) ⊗̂ (L²(E₂) ⊕ L²(F₂))` and `(L²(E) ⊕ L²(F)) ⊗̂ (H¹(N; E₂) ⊕ H¹(N; F₂))`,
with an equivalent norm
(`exists_pos_forall_norm_sq_add_norm_sq_le_and_le_gradedTensorSum_hermitianDilation` in the
namespace `TauCeti.IsSectionClassicalElliptic`).

This file compares the graph norm of `D` with the Sobolev norm of `H¹(M × N)` on the core of `D`
(`TauCeti.IsSectionClassicalElliptic.hasCore_gradedTensorSum_hermitianDilation`). The completed
tensor product splits into the four blocks `E ⊠ E₂`, `F ⊠ F₂`, `F ⊠ E₂` and `E ⊠ F₂` over
`M × N`. For a finite sum `u = ∑ₐ (f₀ₐ, f₁ₐ) ⊗ (g₀ₐ, g₁ₐ)` of pure tensors of smooth sections, let
`σ₀₀ = ∑ₐ f₀ₐ ⊠ g₀ₐ`, `σ₁₁ = ∑ₐ f₁ₐ ⊠ g₁ₐ`, `σ₁₀ = ∑ₐ f₁ₐ ⊠ g₀ₐ` and `σ₀₁ = ∑ₐ f₀ₐ ⊠ g₁ₐ` be its
four blocks, smooth sections of the external tensor products read in the product charts of `M × N`.
Then there is `C > 0`, independent of `u`, with

`∑ᵢⱼ ‖σᵢⱼ‖²_{H¹(M × N)} ≤ C (‖u‖² + ‖D u‖²)` and `‖u‖² + ‖D u‖² ≤ C ∑ᵢⱼ ‖σᵢⱼ‖²_{H¹(M × N)}`

(`exists_pos_forall_norm_sectionChartReading_sq_le_and_le_gradedTensorSum_hermitianDilation` in
the namespace `TauCeti.IsSectionClassicalElliptic`).
So the norm of `H¹(M × N)` on the four blocks is equivalent to the graph norm of `D` on its core,
and operators bounded from `H¹(M × N)`, such as classical operators of order `1` on `M × N`, are
bounded on the core for the graph norm of `D`.

## The argument

The partial Sobolev vectors lying over `u` are obtained from the chart readings of order `1` of the
`f`s and the `g`s by the orthogonal projections onto `H¹(M; E) ⊕ H¹(M; F)` and
`H¹(N; E₂) ⊕ H¹(N; F₂)`. These projections and the inclusions of the Sobolev spaces in the chart
readings have norm at most `1`, so the partial Sobolev vectors have the norms of the corresponding
tensors of chart readings and `L²` classes. The norm of a sum of tensor products of pairs is the sum
of the norms of its four blocks (`TensorProduct.norm_sum_toLp_tmul_toLp_sq`), and on each block
`TauCeti.exists_pos_forall_norm_sq_add_norm_sq_le_and_norm_sectionChartReading_one_sq_le` compares
the partial Sobolev norms with the norm of `H¹(M × N)`.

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

universe u

namespace TauCeti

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

/-- On `M`: the orthogonal projections of the chart readings of order `1` onto
`H¹(M; E) ⊕ H¹(M; F)` give a vector of `(H¹(M; E) ⊕ H¹(M; F)) ⊗̂ Y` which the inclusion in
`(L²(E) ⊕ L²(F)) ⊗̂ Y` sends to `∑ₐ (f₀ₐ, f₁ₐ) ⊗ yₐ`. -/
private theorem rTensorCompletion_orthogonalProjectionOnto_sum_tmul
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {α : Type*}
    (s : Finset α) (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (f₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (y : α → Y) :
    ContinuousLinearMap.rTensorCompletion (E := WithLp 2
            (sectionChartSobolevSpace he ψ t ρ hρ b 1 ×
              sectionChartSobolevSpace he' φ t' χ hχ b' 1)) Y
        ((sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ zero_le_one).withLpProdMap 2
          (sectionChartSobolevToLpSection μ he' φ t' χ hχ b' hμ hφ hχφ zero_le_one))
        (ContinuousLinearMap.rTensorCompletion (E := WithLp 2
            ((PiLp 2 fun _ : ι × κ ↦ H^{(1 : ℝ)}(CoordinateSpace n)) ×
              PiLp 2 fun _ : ι' × κ' ↦ H^{(1 : ℝ)}(CoordinateSpace n)))
          (E' := WithLp 2
            (sectionChartSobolevSpace he ψ t ρ hρ b 1 ×
              sectionChartSobolevSpace he' φ t' χ hχ b' 1)) Y
          ((sectionChartSobolevSpace he ψ t ρ hρ b 1).orthogonalProjectionOnto.withLpProdMap 2
            (sectionChartSobolevSpace he' φ t' χ hχ b' 1).orthogonalProjectionOnto)
          (Completion.coe' (∑ a ∈ s, WithLp.toLp 2 (sectionChartReading he ψ t ρ hρ b 1 (f₀ a),
            sectionChartReading he' φ t' χ hχ b' 1 (f₁ a)) ⊗ₜ[ℂ] y a))) =
      Completion.coe' (∑ a ∈ s, WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (f₀ a),
        ContMDiffSection.toLp 2 μ (f₁ a)) ⊗ₜ[ℂ] y a) := by
  have hE (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      (sectionChartSobolevSpace he ψ t ρ hρ b 1).orthogonalProjectionOnto
        (sectionChartReading he ψ t ρ hρ b 1 f) =
          toSectionChartSobolevSpace he ψ t ρ hρ b 1 f := by
    rw [← LinearMap.coe_toRangeClosure, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hF (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
      (sectionChartSobolevSpace he' φ t' χ hχ b' 1).orthogonalProjectionOnto
        (sectionChartReading he' φ t' χ hχ b' 1 f) =
          toSectionChartSobolevSpace he' φ t' χ hχ b' 1 f := by
    rw [← LinearMap.coe_toRangeClosure, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.rTensorCompletion_comp,
    ContinuousLinearMap.rTensorCompletion_coe, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [ContinuousLinearMap.rTensor_tmul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.withLpProdMap_apply, ContinuousLinearMap.withLpProdMap_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, hE, hF,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm W F] in
/-- On `M`: the inclusion of `H¹(M; E) ⊕ H¹(M; F)` in the chart readings undoes the orthogonal
projections on the chart readings of smooth sections. -/
private theorem rTensorCompletion_subtypeL_orthogonalProjectionOnto_sum_tmul
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {α : Type*}
    (s : Finset α) (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (f₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (y : α → Y) :
    ContinuousLinearMap.rTensorCompletion (E := WithLp 2
            (sectionChartSobolevSpace he ψ t ρ hρ b 1 ×
              sectionChartSobolevSpace he' φ t' χ hχ b' 1))
        (E' := WithLp 2
            ((PiLp 2 fun _ : ι × κ ↦ H^{(1 : ℝ)}(CoordinateSpace n)) ×
              PiLp 2 fun _ : ι' × κ' ↦ H^{(1 : ℝ)}(CoordinateSpace n))) Y
        ((sectionChartSobolevSpace he ψ t ρ hρ b 1).subtypeL.withLpProdMap 2
          (sectionChartSobolevSpace he' φ t' χ hχ b' 1).subtypeL)
        (ContinuousLinearMap.rTensorCompletion (E := WithLp 2
            ((PiLp 2 fun _ : ι × κ ↦ H^{(1 : ℝ)}(CoordinateSpace n)) ×
              PiLp 2 fun _ : ι' × κ' ↦ H^{(1 : ℝ)}(CoordinateSpace n)))
          (E' := WithLp 2
            (sectionChartSobolevSpace he ψ t ρ hρ b 1 ×
              sectionChartSobolevSpace he' φ t' χ hχ b' 1)) Y
          ((sectionChartSobolevSpace he ψ t ρ hρ b 1).orthogonalProjectionOnto.withLpProdMap 2
            (sectionChartSobolevSpace he' φ t' χ hχ b' 1).orthogonalProjectionOnto)
          (Completion.coe' (∑ a ∈ s, WithLp.toLp 2 (sectionChartReading he ψ t ρ hρ b 1 (f₀ a),
            sectionChartReading he' φ t' χ hχ b' 1 (f₁ a)) ⊗ₜ[ℂ] y a))) =
      Completion.coe' (∑ a ∈ s, WithLp.toLp 2 (sectionChartReading he ψ t ρ hρ b 1 (f₀ a),
        sectionChartReading he' φ t' χ hχ b' 1 (f₁ a)) ⊗ₜ[ℂ] y a) := by
  have hE (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) :
      (sectionChartSobolevSpace he ψ t ρ hρ b 1).orthogonalProjectionOnto
        (sectionChartReading he ψ t ρ hρ b 1 f) =
          toSectionChartSobolevSpace he ψ t ρ hρ b 1 f := by
    rw [← LinearMap.coe_toRangeClosure, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hF (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :
      (sectionChartSobolevSpace he' φ t' χ hχ b' 1).orthogonalProjectionOnto
        (sectionChartReading he' φ t' χ hχ b' 1 f) =
          toSectionChartSobolevSpace he' φ t' χ hχ b' 1 f := by
    rw [← LinearMap.coe_toRangeClosure, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.rTensorCompletion_comp,
    ContinuousLinearMap.rTensorCompletion_coe, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [ContinuousLinearMap.rTensor_tmul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.withLpProdMap_apply, ContinuousLinearMap.withLpProdMap_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, hE, hF, Submodule.subtypeL_apply,
    LinearMap.coe_toRangeClosure]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm W F] in
/-- On `M`: the projected vector has the norm of the chart readings, since the projections and
the inclusions have norm at most `1`. -/
private theorem norm_rTensorCompletion_orthogonalProjectionOnto_sum_tmul
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] {α : Type*}
    (s : Finset α) (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (f₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) (y : α → Y) :
    ‖ContinuousLinearMap.rTensorCompletion (E := WithLp 2
            ((PiLp 2 fun _ : ι × κ ↦ H^{(1 : ℝ)}(CoordinateSpace n)) ×
              PiLp 2 fun _ : ι' × κ' ↦ H^{(1 : ℝ)}(CoordinateSpace n)))
          (E' := WithLp 2
            (sectionChartSobolevSpace he ψ t ρ hρ b 1 ×
              sectionChartSobolevSpace he' φ t' χ hχ b' 1)) Y
          ((sectionChartSobolevSpace he ψ t ρ hρ b 1).orthogonalProjectionOnto.withLpProdMap 2
            (sectionChartSobolevSpace he' φ t' χ hχ b' 1).orthogonalProjectionOnto)
          (Completion.coe' (∑ a ∈ s, WithLp.toLp 2 (sectionChartReading he ψ t ρ hρ b 1 (f₀ a),
            sectionChartReading he' φ t' χ hχ b' 1 (f₁ a)) ⊗ₜ[ℂ] y a))‖ =
      ‖Completion.coe' (∑ a ∈ s, WithLp.toLp 2 (sectionChartReading he ψ t ρ hρ b 1 (f₀ a),
        sectionChartReading he' φ t' χ hχ b' 1 (f₁ a)) ⊗ₜ[ℂ] y a)‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousLinearMap.norm_rTensorCompletion_apply_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [ContinuousLinearMap.norm_withLpProdMap]
    exact max_le (Submodule.orthogonalProjectionOnto_norm_le _)
      (Submodule.orthogonalProjectionOnto_norm_le _)
  · conv_lhs => rw [← rTensorCompletion_subtypeL_orthogonalProjectionOnto_sum_tmul s f₀ f₁ y]
    refine (ContinuousLinearMap.norm_rTensorCompletion_apply_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [ContinuousLinearMap.norm_withLpProdMap]
    exact max_le (Submodule.norm_subtypeL_le _) (Submodule.norm_subtypeL_le _)

/-- On `N`: the orthogonal projections of the chart readings of order `1` onto
`H¹(N; E₂) ⊕ H¹(N; F₂)` give a vector of `X ⊗̂ (H¹(N; E₂) ⊕ H¹(N; F₂))` which the inclusion in
`X ⊗̂ (L²(E₂) ⊕ L²(F₂))` sends to `∑ₐ xₐ ⊗ (g₀ₐ, g₁ₐ)`. -/
private theorem lTensorCompletion_orthogonalProjectionOnto_sum_tmul
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {α : Type*}
    (s : Finset α) (x : α → X) (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
    (g₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    ContinuousLinearMap.lTensorCompletion (F := WithLp 2
            (sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 ×
              sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1)) X
        ((sectionChartSobolevToLpSection ν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hν hψ₂ hρψ₂
            zero_le_one).withLpProdMap 2
          (sectionChartSobolevToLpSection ν he₂' φ₂ t₂' χ₂ hχ₂ b₂' hν hφ₂ hχφ₂
            zero_le_one))
        (ContinuousLinearMap.lTensorCompletion (F := WithLp 2
            ((PiLp 2 fun _ : ι₂ × κ₂ ↦ H^{(1 : ℝ)}(CoordinateSpace n₂)) ×
              PiLp 2 fun _ : ι₂' × κ₂' ↦ H^{(1 : ℝ)}(CoordinateSpace n₂)))
          (F' := WithLp 2
            (sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 ×
              sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1)) X
          ((sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1).orthogonalProjectionOnto.withLpProdMap 2
            (sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1).orthogonalProjectionOnto)
          (Completion.coe' (∑ a ∈ s, x a ⊗ₜ[ℂ]
            WithLp.toLp 2 (sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a),
              sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a))))) =
      Completion.coe' (∑ a ∈ s, x a ⊗ₜ[ℂ]
        WithLp.toLp 2 (ContMDiffSection.toLp 2 ν (g₀ a),
          ContMDiffSection.toLp 2 ν (g₁ a))) := by
  have hE (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯) :
      (sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1).orthogonalProjectionOnto
        (sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 f) =
          toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 f := by
    rw [← LinearMap.coe_toRangeClosure, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hF (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
      (sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1).orthogonalProjectionOnto
        (sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 f) =
          toSectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 f := by
    rw [← LinearMap.coe_toRangeClosure, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.lTensorCompletion_comp,
    ContinuousLinearMap.lTensorCompletion_coe, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [ContinuousLinearMap.lTensor_tmul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.withLpProdMap_apply, ContinuousLinearMap.withLpProdMap_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, hE, hF,
    sectionChartSobolevToLpSection_toSectionChartSobolevSpace]

omit [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] [ContinuousFiberNorm V₂ E₂]
  [ContinuousFiberNorm W₂ F₂] in
/-- On `N`: the inclusion of `H¹(N; E₂) ⊕ H¹(N; F₂)` in the chart readings undoes the
orthogonal projections on the chart readings of smooth sections. -/
private theorem lTensorCompletion_subtypeL_orthogonalProjectionOnto_sum_tmul
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {α : Type*}
    (s : Finset α) (x : α → X) (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
    (g₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    ContinuousLinearMap.lTensorCompletion (F := WithLp 2
            (sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 ×
              sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1))
        (F' := WithLp 2
            ((PiLp 2 fun _ : ι₂ × κ₂ ↦ H^{(1 : ℝ)}(CoordinateSpace n₂)) ×
              PiLp 2 fun _ : ι₂' × κ₂' ↦ H^{(1 : ℝ)}(CoordinateSpace n₂))) X
        ((sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1).subtypeL.withLpProdMap 2
          (sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1).subtypeL)
        (ContinuousLinearMap.lTensorCompletion (F := WithLp 2
            ((PiLp 2 fun _ : ι₂ × κ₂ ↦ H^{(1 : ℝ)}(CoordinateSpace n₂)) ×
              PiLp 2 fun _ : ι₂' × κ₂' ↦ H^{(1 : ℝ)}(CoordinateSpace n₂)))
          (F' := WithLp 2
            (sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 ×
              sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1)) X
          ((sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1).orthogonalProjectionOnto.withLpProdMap 2
            (sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1).orthogonalProjectionOnto)
          (Completion.coe' (∑ a ∈ s, x a ⊗ₜ[ℂ]
            WithLp.toLp 2 (sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a),
              sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a))))) =
      Completion.coe' (∑ a ∈ s, x a ⊗ₜ[ℂ]
        WithLp.toLp 2 (sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a),
          sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a))) := by
  have hE (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯) :
      (sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1).orthogonalProjectionOnto
        (sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 f) =
          toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 f := by
    rw [← LinearMap.coe_toRangeClosure, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  have hF (f : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
      (sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1).orthogonalProjectionOnto
        (sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 f) =
          toSectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 f := by
    rw [← LinearMap.coe_toRangeClosure, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.lTensorCompletion_comp,
    ContinuousLinearMap.lTensorCompletion_coe, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [ContinuousLinearMap.lTensor_tmul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.withLpProdMap_apply, ContinuousLinearMap.withLpProdMap_apply]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd, hE, hF, Submodule.subtypeL_apply,
    LinearMap.coe_toRangeClosure]

omit [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] [ContinuousFiberNorm V₂ E₂]
  [ContinuousFiberNorm W₂ F₂] in
/-- On `N`: the projected vector has the norm of the chart readings, since the projections and
the inclusions have norm at most `1`. -/
private theorem norm_lTensorCompletion_orthogonalProjectionOnto_sum_tmul
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {α : Type*}
    (s : Finset α) (x : α → X) (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
    (g₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    ‖ContinuousLinearMap.lTensorCompletion (F := WithLp 2
            ((PiLp 2 fun _ : ι₂ × κ₂ ↦ H^{(1 : ℝ)}(CoordinateSpace n₂)) ×
              PiLp 2 fun _ : ι₂' × κ₂' ↦ H^{(1 : ℝ)}(CoordinateSpace n₂)))
          (F' := WithLp 2
            (sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 ×
              sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1)) X
          ((sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1).orthogonalProjectionOnto.withLpProdMap 2
            (sectionChartSobolevSpace he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1).orthogonalProjectionOnto)
          (Completion.coe' (∑ a ∈ s, x a ⊗ₜ[ℂ]
            WithLp.toLp 2 (sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a),
              sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a))))‖ =
      ‖Completion.coe' (∑ a ∈ s, x a ⊗ₜ[ℂ]
        WithLp.toLp 2 (sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a),
          sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a)))‖ := by
  refine le_antisymm ?_ ?_
  · refine (ContinuousLinearMap.norm_lTensorCompletion_apply_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [ContinuousLinearMap.norm_withLpProdMap]
    exact max_le (Submodule.orthogonalProjectionOnto_norm_le _)
      (Submodule.orthogonalProjectionOnto_norm_le _)
  · conv_lhs => rw [← lTensorCompletion_subtypeL_orthogonalProjectionOnto_sum_tmul s x g₀ g₁]
    refine (ContinuousLinearMap.norm_lTensorCompletion_apply_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [ContinuousLinearMap.norm_withLpProdMap]
    exact max_le (Submodule.norm_subtypeL_le _) (Submodule.norm_subtypeL_le _)

/-- The arithmetic of the four blocks: if for each block the squared norms `aᵢⱼ² + bᵢⱼ²` of its two
partial Sobolev vectors and the squared `H¹` norm `rᵢⱼ²` bound each other, so do their sums. -/
private theorem sum_sq_le_mul_and_le_mul_sum_sq_of_four_blocks
    {a₀₀ a₁₁ a₁₀ a₀₁ b₀₀ b₁₁ b₁₀ b₀₁ r₀₀ r₁₁ r₁₀ r₀₁ c₀₀ c₁₁ c₁₀ c₀₁ : ℝ}
    (hc₀₀ : 0 ≤ c₀₀) (hc₁₁ : 0 ≤ c₁₁) (hc₁₀ : 0 ≤ c₁₀) (hc₀₁ : 0 ≤ c₀₁)
    (h₀₀ : a₀₀ ^ 2 + b₀₀ ^ 2 ≤ c₀₀ * r₀₀ ^ 2 ∧ r₀₀ ^ 2 ≤ c₀₀ * (a₀₀ ^ 2 + b₀₀ ^ 2))
    (h₁₁ : a₁₁ ^ 2 + b₁₁ ^ 2 ≤ c₁₁ * r₁₁ ^ 2 ∧ r₁₁ ^ 2 ≤ c₁₁ * (a₁₁ ^ 2 + b₁₁ ^ 2))
    (h₁₀ : a₁₀ ^ 2 + b₁₀ ^ 2 ≤ c₁₀ * r₁₀ ^ 2 ∧ r₁₀ ^ 2 ≤ c₁₀ * (a₁₀ ^ 2 + b₁₀ ^ 2))
    (h₀₁ : a₀₁ ^ 2 + b₀₁ ^ 2 ≤ c₀₁ * r₀₁ ^ 2 ∧ r₀₁ ^ 2 ≤ c₀₁ * (a₀₁ ^ 2 + b₀₁ ^ 2)) :
    r₀₀ ^ 2 + r₁₁ ^ 2 + r₁₀ ^ 2 + r₀₁ ^ 2 ≤ (c₀₀ + c₁₁ + c₁₀ + c₀₁) *
        (a₀₀ ^ 2 + a₁₁ ^ 2 + (a₁₀ ^ 2 + a₀₁ ^ 2) + (b₀₀ ^ 2 + b₁₁ ^ 2 + (b₁₀ ^ 2 + b₀₁ ^ 2))) ∧
      a₀₀ ^ 2 + a₁₁ ^ 2 + (a₁₀ ^ 2 + a₀₁ ^ 2) + (b₀₀ ^ 2 + b₁₁ ^ 2 + (b₁₀ ^ 2 + b₀₁ ^ 2)) ≤
        (c₀₀ + c₁₁ + c₁₀ + c₀₁) * (r₀₀ ^ 2 + r₁₁ ^ 2 + r₁₀ ^ 2 + r₀₁ ^ 2) := by
  set S := c₀₀ + c₁₁ + c₁₀ + c₀₁
  have h (c a b r : ℝ) (hc : c ≤ S) (h : a ^ 2 + b ^ 2 ≤ c * r ^ 2 ∧ r ^ 2 ≤ c * (a ^ 2 + b ^ 2)) :
      a ^ 2 + b ^ 2 ≤ S * r ^ 2 ∧ r ^ 2 ≤ S * (a ^ 2 + b ^ 2) :=
    ⟨h.1.trans (mul_le_mul_of_nonneg_right hc (sq_nonneg r)),
      h.2.trans (mul_le_mul_of_nonneg_right hc (by positivity))⟩
  have k₀₀ := h _ _ _ _ (by linarith) h₀₀
  have k₁₁ := h _ _ _ _ (by linarith) h₁₁
  have k₁₀ := h _ _ _ _ (by linarith) h₁₀
  have k₀₁ := h _ _ _ _ (by linarith) h₀₁
  constructor <;> linarith [k₀₀.1, k₀₀.2, k₁₁.1, k₁₁.2, k₁₀.1, k₁₀.2, k₀₁.1, k₀₁.2]

/-- Two comparisons with a common middle term compose. -/
private theorem le_mul_mul_and_le_mul_mul {R T G c c₁ : ℝ} (hc : 0 ≤ c) (hc₁ : 0 ≤ c₁)
    (h : R ≤ c * T ∧ T ≤ c * R) (h₁ : T ≤ c₁ * G ∧ G ≤ c₁ * T) :
    R ≤ c₁ * c * G ∧ G ≤ c₁ * c * R := by
  constructor
  · calc R ≤ c * (c₁ * G) := h.1.trans (mul_le_mul_of_nonneg_left h₁.1 hc)
      _ = _ := by ring
  · calc G ≤ c₁ * (c * R) := h₁.2.trans (mul_le_mul_of_nonneg_left h.2 hc₁)
      _ = _ := by ring

include hμ hψ hρψ hφ hχφ hν hψ₂ hρψ₂ hφ₂ hχφ₂ in
/-- The four blocks of the comparison of the `H¹` norm on `M × N` with the partial Sobolev spaces:
`TauCeti.exists_pos_forall_norm_sq_add_norm_sq_le_and_norm_sectionChartReading_one_sq_le` for
`E ⊠ E₂`, `F ⊠ F₂`, `F ⊠ E₂` and `E ⊠ F₂`, with a common constant. -/
private theorem exists_pos_forall_sum_norm_sectionChartReading_sq_le_and_le_sum_block :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} (s : Finset α)
      (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (f₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
      (g₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯)
      (σ₀₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂));
        ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯)
      (σ₁₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂));
        ProjectiveTensor ℂ W W₂, ExternalTensor ℂ F F₂⟯)
      (σ₁₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂));
        ProjectiveTensor ℂ W V₂, ExternalTensor ℂ F E₂⟯)
      (σ₀₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂));
        ProjectiveTensor ℂ V W₂, ExternalTensor ℂ E F₂⟯),
      (∀ a ∈ s, ∀ p, σ₀₀ a p = (f₀ a p.1 ⊗ₜ[ℂ] g₀ a p.2 : ExternalTensor ℂ E E₂ p)) →
      (∀ a ∈ s, ∀ p, σ₁₁ a p = (f₁ a p.1 ⊗ₜ[ℂ] g₁ a p.2 : ExternalTensor ℂ F F₂ p)) →
      (∀ a ∈ s, ∀ p, σ₁₀ a p = (f₁ a p.1 ⊗ₜ[ℂ] g₀ a p.2 : ExternalTensor ℂ F E₂ p)) →
      (∀ a ∈ s, ∀ p, σ₀₁ a p = (f₀ a p.1 ⊗ₜ[ℂ] g₁ a p.2 : ExternalTensor ℂ E F₂ p)) →
      ‖sectionChartReading (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂) 1 (∑ a ∈ s, σ₀₀ a)‖ ^ 2 +
        ‖sectionChartReading (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂') 1 (∑ a ∈ s, σ₁₁ a)‖ ^ 2 +
        ‖sectionChartReading (fun ij : ι' × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂ ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂ ij.2) (φ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b' b₂) 1 (∑ a ∈ s, σ₁₀ a)‖ ^ 2 +
        ‖sectionChartReading (fun ij : ι × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂' ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b b₂') 1 (∑ a ∈ s, σ₀₁ a)‖ ^ 2 ≤
        C * ((‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (f₀ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, sectionChartReading he' φ t' χ hχ b' 1 (f₁ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₁ a)‖ ^ 2 +
        (‖∑ a ∈ s, sectionChartReading he' φ t' χ hχ b' 1 (f₁ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (f₀ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₁ a)‖ ^ 2)) +
      (‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₀ a) ⊗ₜ[ℂ]
          sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₁ a) ⊗ₜ[ℂ]
          sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a)‖ ^ 2 +
        (‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₁ a) ⊗ₜ[ℂ]
          sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₀ a) ⊗ₜ[ℂ]
          sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a)‖ ^ 2))) ∧
      ((‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (f₀ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, sectionChartReading he' φ t' χ hχ b' 1 (f₁ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₁ a)‖ ^ 2 +
        (‖∑ a ∈ s, sectionChartReading he' φ t' χ hχ b' 1 (f₁ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (f₀ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₁ a)‖ ^ 2)) +
      (‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₀ a) ⊗ₜ[ℂ]
          sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₁ a) ⊗ₜ[ℂ]
          sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a)‖ ^ 2 +
        (‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₁ a) ⊗ₜ[ℂ]
          sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₀ a) ⊗ₜ[ℂ]
          sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a)‖ ^ 2))) ≤
        C * (‖sectionChartReading (fun ij : ι × ι₂ ↦
              prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
            (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
            (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
            (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
            (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
              (hρ ij.1) (hρ₂ ij.2))
            (ProjectiveTensor.basis b b₂) 1 (∑ a ∈ s, σ₀₀ a)‖ ^ 2 +
          ‖sectionChartReading (fun ij : ι' × ι₂' ↦
              prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
            (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
            (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
            (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
            (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
              (hχ ij.1) (hχ₂ ij.2))
            (ProjectiveTensor.basis b' b₂') 1 (∑ a ∈ s, σ₁₁ a)‖ ^ 2 +
          ‖sectionChartReading (fun ij : ι' × ι₂ ↦
              prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂ ij.2))
            (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂ ij.2) (φ ij.1) (ψ₂ ij.2))
            (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂ ij.2))
            (fun ij ↦ (χ ij.1).prodEuclideanMul (ρ₂ ij.2))
            (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
              (hχ ij.1) (hρ₂ ij.2))
            (ProjectiveTensor.basis b' b₂) 1 (∑ a ∈ s, σ₁₀ a)‖ ^ 2 +
          ‖sectionChartReading (fun ij : ι × ι₂' ↦
              prodEuclidean_mem_maximalAtlas (he ij.1) (he₂' ij.2))
            (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ ij.1) (φ₂ ij.2))
            (fun ij ↦ (t ij.1).externalTensor ℂ (t₂' ij.2))
            (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ₂ ij.2))
            (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
              (hρ ij.1) (hχ₂ ij.2))
            (ProjectiveTensor.basis b b₂') 1 (∑ a ∈ s, σ₀₁ a)‖ ^ 2) := by
  have A₀₀ := exists_pos_forall_norm_sq_add_norm_sq_le_and_norm_sectionChartReading_one_sq_le.{u}
    he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hμ hψ hρψ hν hψ₂ hρψ₂
  have A₁₁ := exists_pos_forall_norm_sq_add_norm_sq_le_and_norm_sectionChartReading_one_sq_le.{u}
    he' φ t' χ hχ b' he₂' φ₂ t₂' χ₂ hχ₂ b₂' hμ hφ hχφ hν hφ₂ hχφ₂
  have A₁₀ := exists_pos_forall_norm_sq_add_norm_sq_le_and_norm_sectionChartReading_one_sq_le.{u}
    he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hμ hφ hχφ hν hψ₂ hρψ₂
  have A₀₁ := exists_pos_forall_norm_sq_add_norm_sq_le_and_norm_sectionChartReading_one_sq_le.{u}
    he ψ t ρ hρ b he₂' φ₂ t₂' χ₂ hχ₂ b₂' hμ hψ hρψ hν hφ₂ hχφ₂
  exact ⟨A₀₀.choose + A₁₁.choose + A₁₀.choose + A₀₁.choose, by
    linarith [A₀₀.choose_spec.1, A₁₁.choose_spec.1, A₁₀.choose_spec.1, A₀₁.choose_spec.1],
    fun s f₀ f₁ g₀ g₁ σ₀₀ σ₁₁ σ₁₀ σ₀₁ h₀₀ h₁₁ h₁₀ h₀₁ ↦
      sum_sq_le_mul_and_le_mul_sum_sq_of_four_blocks A₀₀.choose_spec.1.le A₁₁.choose_spec.1.le
        A₁₀.choose_spec.1.le A₀₁.choose_spec.1.le (A₀₀.choose_spec.2 s f₀ g₀ σ₀₀ h₀₀)
        (A₁₁.choose_spec.2 s f₁ g₁ σ₁₁ h₁₁) (A₁₀.choose_spec.2 s f₁ g₀ σ₁₀ h₁₀)
        (A₀₁.choose_spec.2 s f₀ g₁ σ₀₁ h₀₁)⟩

namespace IsSectionClassicalElliptic

include hv hw in
/-- The graph norm of `D_P ⊗ 1 + Γ ⊗ D_Q` on a finite sum of pure tensors of smooth sections,
compared with the norms of the four blocks of its two partial Sobolev vectors, read through the
chart readings of order `1`. -/
private theorem exists_pos_forall_sum_block_norm_sq_le_and_le_gradedTensorSum
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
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
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} (s : Finset α)
      (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (f₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
      (g₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯)
      (u : (v.gradedTensorSum w lam mu
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).domain),
      (u : Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
          WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))) =
        Completion.coe' (∑ a ∈ s,
          WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (f₀ a), ContMDiffSection.toLp 2 μ (f₁ a)) ⊗ₜ[ℂ]
            WithLp.toLp 2 (ContMDiffSection.toLp 2 ν (g₀ a), ContMDiffSection.toLp 2 ν (g₁ a))) →
      ((‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (f₀ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, sectionChartReading he' φ t' χ hχ b' 1 (f₁ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₁ a)‖ ^ 2 +
        (‖∑ a ∈ s, sectionChartReading he' φ t' χ hχ b' 1 (f₁ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (f₀ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₁ a)‖ ^ 2)) +
      (‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₀ a) ⊗ₜ[ℂ]
          sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₁ a) ⊗ₜ[ℂ]
          sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a)‖ ^ 2 +
        (‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₁ a) ⊗ₜ[ℂ]
          sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₀ a) ⊗ₜ[ℂ]
          sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a)‖ ^ 2))) ≤
        C * (‖u.val‖ ^ 2 +
          ‖v.gradedTensorSum w lam mu
            ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
              (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ))) u‖ ^ 2) ∧
      (‖u.val‖ ^ 2 +
          ‖v.gradedTensorSum w lam mu
            ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
              (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ))) u‖ ^ 2) ≤
        C * ((‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (f₀ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, sectionChartReading he' φ t' χ hχ b' 1 (f₁ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₁ a)‖ ^ 2 +
        (‖∑ a ∈ s, sectionChartReading he' φ t' χ hχ b' 1 (f₁ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, sectionChartReading he ψ t ρ hρ b 1 (f₀ a) ⊗ₜ[ℂ]
          ContMDiffSection.toLp 2 ν (g₁ a)‖ ^ 2)) +
      (‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₀ a) ⊗ₜ[ℂ]
          sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₁ a) ⊗ₜ[ℂ]
          sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a)‖ ^ 2 +
        (‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₁ a) ⊗ₜ[ℂ]
          sectionChartReading he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ 1 (g₀ a)‖ ^ 2 +
        ‖∑ a ∈ s, ContMDiffSection.toLp 2 μ (f₀ a) ⊗ₜ[ℂ]
          sectionChartReading he₂' φ₂ t₂' χ₂ hχ₂ b₂' 1 (g₁ a)‖ ^ 2))) := by
  have H₀ := exists_pos_forall_norm_sq_add_norm_sq_le_and_le_gradedTensorSum_hermitianDilation
    (m := 1) (m₂ := 1) (hm := zero_le_one) (hm₂ := zero_le_one) hv hw hE hP hPe hP' hP'e hPP' hE₂
    hQ hQe hQ' hQ'e hQQ'
  refine ⟨H₀.choose, H₀.choose_spec.1, fun s f₀ f₁ g₀ g₁ u hu ↦ ?_⟩
  -- The vectors of the two partial Sobolev spaces lying over `u`, and their norms.
  have hx := rTensorCompletion_orthogonalProjectionOnto_sum_tmul (he := he) (ψ := ψ) (t := t)
    (ρ := ρ) (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t') (χ := χ) (hχ := hχ) (b' := b')
    (hμ := hμ) (hψ := hψ) (hρψ := hρψ) (hφ := hφ) (hχφ := hχφ) s f₀ f₁
    fun a ↦ WithLp.toLp 2 (ContMDiffSection.toLp 2 ν (g₀ a), ContMDiffSection.toLp 2 ν (g₁ a))
  have hy := lTensorCompletion_orthogonalProjectionOnto_sum_tmul (he₂ := he₂) (ψ₂ := ψ₂)
    (t₂ := t₂) (ρ₂ := ρ₂) (hρ₂ := hρ₂) (b₂ := b₂) (he₂' := he₂') (φ₂ := φ₂) (t₂' := t₂')
    (χ₂ := χ₂) (hχ₂ := hχ₂) (b₂' := b₂') (hν := hν) (hψ₂ := hψ₂) (hρψ₂ := hρψ₂) (hφ₂ := hφ₂)
    (hχφ₂ := hχφ₂) s
    (fun a ↦ WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (f₀ a), ContMDiffSection.toLp 2 μ (f₁ a)))
    g₀ g₁
  have hH := H₀.choose_spec.2 u _ _ (hx.trans hu.symm) (hy.trans hu.symm)
  rw [norm_rTensorCompletion_orthogonalProjectionOnto_sum_tmul,
    norm_lTensorCompletion_orthogonalProjectionOnto_sum_tmul, Completion.norm_coe,
    Completion.norm_coe, TensorProduct.norm_sum_toLp_tmul_toLp_sq,
    TensorProduct.norm_sum_toLp_tmul_toLp_sq] at hH
  exact hH

include hv hw in
/-- **The graph norm of `D_P ⊗ 1 + Γ ⊗ D_Q` is equivalent to the norm of `H¹(M × N)` on its core.**
Let `E` and `E₂` carry smooth Hermitian metrics, and let `P : Γ(E) → Γ(F)` and `Q : Γ(E₂) → Γ(F₂)`
be elliptic classical pseudodifferential operators of order `1` with elliptic classical formal
adjoints `P'` and `Q'`. There is `C > 0` such that for every finite sum
`u = ∑ₐ (f₀ₐ, f₁ₐ) ⊗ (g₀ₐ, g₁ₐ)` of pure tensors of smooth sections, in the domain of the graded
tensor sum `D = D_P ⊗ 1 + Γ ⊗ D_Q` of the Hermitian dilations of their realizations, the four
blocks `σ₀₀ = ∑ₐ f₀ₐ ⊠ g₀ₐ`, `σ₁₁ = ∑ₐ f₁ₐ ⊠ g₁ₐ`, `σ₁₀ = ∑ₐ f₁ₐ ⊠ g₀ₐ` and `σ₀₁ = ∑ₐ f₀ₐ ⊠ g₁ₐ`,
smooth sections of `E ⊠ E₂`, `F ⊠ F₂`, `F ⊠ E₂` and `E ⊠ F₂` over `M × N` read with the product
chart data, satisfy

`∑ᵢⱼ ‖σᵢⱼ‖²_{H¹(M × N)} ≤ C (‖u‖² + ‖D u‖²)` and `‖u‖² + ‖D u‖² ≤ C ∑ᵢⱼ ‖σᵢⱼ‖²_{H¹(M × N)}`. -/
theorem exists_pos_forall_norm_sectionChartReading_sq_le_and_le_gradedTensorSum_hermitianDilation
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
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
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ C : ℝ, 0 < C ∧ ∀ {α : Type u} (s : Finset α)
      (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (f₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
      (g₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯)
      (σ₀₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂));
        ProjectiveTensor ℂ V V₂, ExternalTensor ℂ E E₂⟯)
      (σ₁₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂));
        ProjectiveTensor ℂ W W₂, ExternalTensor ℂ F F₂⟯)
      (σ₁₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂));
        ProjectiveTensor ℂ W V₂, ExternalTensor ℂ F E₂⟯)
      (σ₀₁ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂));
        ProjectiveTensor ℂ V W₂, ExternalTensor ℂ E F₂⟯),
      (∀ a ∈ s, ∀ p, σ₀₀ a p = (f₀ a p.1 ⊗ₜ[ℂ] g₀ a p.2 : ExternalTensor ℂ E E₂ p)) →
      (∀ a ∈ s, ∀ p, σ₁₁ a p = (f₁ a p.1 ⊗ₜ[ℂ] g₁ a p.2 : ExternalTensor ℂ F F₂ p)) →
      (∀ a ∈ s, ∀ p, σ₁₀ a p = (f₁ a p.1 ⊗ₜ[ℂ] g₀ a p.2 : ExternalTensor ℂ F E₂ p)) →
      (∀ a ∈ s, ∀ p, σ₀₁ a p = (f₀ a p.1 ⊗ₜ[ℂ] g₁ a p.2 : ExternalTensor ℂ E F₂ p)) →
      ∀ u : (v.gradedTensorSum w lam mu
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).domain,
      (u : Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
          WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))) =
        Completion.coe' (∑ a ∈ s,
          WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (f₀ a), ContMDiffSection.toLp 2 μ (f₁ a)) ⊗ₜ[ℂ]
            WithLp.toLp 2 (ContMDiffSection.toLp 2 ν (g₀ a), ContMDiffSection.toLp 2 ν (g₁ a))) →
      ‖sectionChartReading (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂) 1 (∑ a ∈ s, σ₀₀ a)‖ ^ 2 +
        ‖sectionChartReading (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂') 1 (∑ a ∈ s, σ₁₁ a)‖ ^ 2 +
        ‖sectionChartReading (fun ij : ι' × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂ ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂ ij.2) (φ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b' b₂) 1 (∑ a ∈ s, σ₁₀ a)‖ ^ 2 +
        ‖sectionChartReading (fun ij : ι × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂' ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b b₂') 1 (∑ a ∈ s, σ₀₁ a)‖ ^ 2 ≤
        C * (‖u.val‖ ^ 2 +
          ‖v.gradedTensorSum w lam mu
            ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
              (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ))) u‖ ^ 2) ∧
      (‖u.val‖ ^ 2 +
          ‖v.gradedTensorSum w lam mu
            ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
              (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ))) u‖ ^ 2) ≤
        C * (‖sectionChartReading (fun ij : ι × ι₂ ↦
              prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
            (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
            (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
            (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
            (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
              (hρ ij.1) (hρ₂ ij.2))
            (ProjectiveTensor.basis b b₂) 1 (∑ a ∈ s, σ₀₀ a)‖ ^ 2 +
          ‖sectionChartReading (fun ij : ι' × ι₂' ↦
              prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
            (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
            (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
            (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
            (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
              (hχ ij.1) (hχ₂ ij.2))
            (ProjectiveTensor.basis b' b₂') 1 (∑ a ∈ s, σ₁₁ a)‖ ^ 2 +
          ‖sectionChartReading (fun ij : ι' × ι₂ ↦
              prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂ ij.2))
            (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂ ij.2) (φ ij.1) (ψ₂ ij.2))
            (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂ ij.2))
            (fun ij ↦ (χ ij.1).prodEuclideanMul (ρ₂ ij.2))
            (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
              (hχ ij.1) (hρ₂ ij.2))
            (ProjectiveTensor.basis b' b₂) 1 (∑ a ∈ s, σ₁₀ a)‖ ^ 2 +
          ‖sectionChartReading (fun ij : ι × ι₂' ↦
              prodEuclidean_mem_maximalAtlas (he ij.1) (he₂' ij.2))
            (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂' ij.2) (ψ ij.1) (φ₂ ij.2))
            (fun ij ↦ (t ij.1).externalTensor ℂ (t₂' ij.2))
            (fun ij ↦ (ρ ij.1).prodEuclideanMul (χ₂ ij.2))
            (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
              (hρ ij.1) (hχ₂ ij.2))
            (ProjectiveTensor.basis b b₂') 1 (∑ a ∈ s, σ₀₁ a)‖ ^ 2) := by
  have H₀ := exists_pos_forall_sum_block_norm_sq_le_and_le_gradedTensorSum.{u} hv hw hE hP hPe
    hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ'
  have R₀ := exists_pos_forall_sum_norm_sectionChartReading_sq_le_and_le_sum_block.{u}
    (he := he) (ψ := ψ) (t := t) (ρ := ρ) (hρ := hρ) (b := b) (he' := he') (φ := φ) (t' := t')
    (χ := χ) (hχ := hχ) (b' := b') (he₂ := he₂) (ψ₂ := ψ₂) (t₂ := t₂) (ρ₂ := ρ₂) (hρ₂ := hρ₂)
    (b₂ := b₂) (he₂' := he₂') (φ₂ := φ₂) (t₂' := t₂') (χ₂ := χ₂) (hχ₂ := hχ₂) (b₂' := b₂')
    (hμ := hμ) (hψ := hψ) (hρψ := hρψ) (hφ := hφ) (hχφ := hχφ) (hν := hν) (hψ₂ := hψ₂)
    (hρψ₂ := hρψ₂) (hφ₂ := hφ₂) (hχφ₂ := hχφ₂)
  exact ⟨H₀.choose * R₀.choose, mul_pos H₀.choose_spec.1 R₀.choose_spec.1,
    fun s f₀ f₁ g₀ g₁ σ₀₀ σ₁₁ σ₁₀ σ₀₁ h₀₀ h₁₁ h₁₀ h₀₁ u hu ↦
      le_mul_mul_and_le_mul_mul R₀.choose_spec.1.le H₀.choose_spec.1.le
        (R₀.choose_spec.2 s f₀ f₁ g₀ g₁ σ₀₀ σ₁₁ σ₁₀ σ₀₁ h₀₀ h₁₁ h₁₀ h₀₁)
        (H₀.choose_spec.2 s f₀ f₁ g₀ g₁ u hu)⟩

end IsSectionClassicalElliptic

end TauCeti
