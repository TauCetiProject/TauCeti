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

**The even-to-odd block on `M × N`.** The even vectors of the core are read as pairs of sections
`σ₀₀ = ∑ₐ f₀ₐ ⊠ g₀ₐ` of `E ⊠ E₂` and `σ₁₁ = ∑_b f₁_b ⊠ g₁_b` of `F ⊠ F₂`, and `D` sends them to
the odd pairs given by the even-to-odd block
`D⁺ = [[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]`. Read in the `L²` sections over `M × N` for
`μ ⊗ ν`, with no reference to the completed tensor product or to eigenbases, the first comparison
becomes the estimate

`‖σ₀₀‖²_{H¹} + ‖σ₁₁‖²_{H¹} ≤`
`C (‖σ₀₀‖² + ‖σ₁₁‖² + ‖(P ⊗ 1) σ₀₀ - (1 ⊗ Q') σ₁₁‖² + ‖(1 ⊗ Q) σ₀₀ + (P' ⊗ 1) σ₁₁‖²)`

(`exists_pos_forall_norm_sectionChartReading_sq_add_sq_le` in the namespace
`TauCeti.IsSectionClassicalElliptic`): on these sums the norm of `H¹(M × N)` is bounded by the
graph norm of `D⁺`. The pairs are the vectors `∑ₐ (f₀ₐ, 0) ⊗ (g₀ₐ, 0) + ∑_b (0, f₁_b) ⊗ (0, g₁_b)`
of the core, and the norms of the four blocks of a vector and of its image under `D` are norms of
sums of pointwise tensors in `L²` (`TauCeti.LpSection.norm_sum_prodTmul`).

## The argument

The partial Sobolev vectors lying over `u` are obtained from the chart readings of order `1` of the
`f`s and the `g`s by the orthogonal projections onto `H¹(M; E) ⊕ H¹(M; F)` and
`H¹(N; E₂) ⊕ H¹(N; F₂)`. The inclusions of the Sobolev spaces in the chart readings are isometric
and undo these projections, so the partial Sobolev vectors have the norms of the corresponding
tensors of chart readings and `L²` classes. The squared norm of a sum of tensor products of pairs is
the sum of the squared norms of its four blocks (`TensorProduct.norm_sum_toLp_tmul_toLp_sq`), and on
each block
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
  simp [ContinuousLinearMap.rTensorCompletion_coe]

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
  simp [ContinuousLinearMap.rTensorCompletion_coe]

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm W F] in
/-- On `M`: the projected vector has the norm of the chart readings, since the inclusion of
`H¹(M; E) ⊕ H¹(M; F)` in the chart readings is isometric and undoes the projections. -/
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
  conv_rhs => rw [← rTensorCompletion_subtypeL_orthogonalProjectionOnto_sum_tmul s f₀ f₁ y]
  exact (ContinuousLinearMap.norm_rTensorCompletion_apply_of_adjoint_comp_self
    ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 fun _ ↦ by
      simp [WithLp.prod_norm_eq_of_L2]) _).symm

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
  simp [ContinuousLinearMap.lTensorCompletion_coe]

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
  simp [ContinuousLinearMap.lTensorCompletion_coe]

omit [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] [ContinuousFiberNorm V₂ E₂]
  [ContinuousFiberNorm W₂ F₂] in
/-- On `N`: the projected vector has the norm of the chart readings, since the inclusion of
`H¹(N; E₂) ⊕ H¹(N; F₂)` in the chart readings is isometric and undoes the projections. -/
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
  conv_rhs => rw [← lTensorCompletion_subtypeL_orthogonalProjectionOnto_sum_tmul s x g₀ g₁]
  exact (ContinuousLinearMap.norm_lTensorCompletion_apply_of_adjoint_comp_self
    ((ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).1 fun _ ↦ by
      simp [WithLp.prod_norm_eq_of_L2]) _).symm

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

/-! ### The block `D⁺` on the `L²` sections over `M × N` -/

section ExternalProductBlock

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm V E]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] [ContinuousFiberNorm V₂ E₂] in
/-- The sections `(x, y) ↦ f₀ₐ x ⊗ g₀ₐ y` of `E ⊠ E₂`, extended by `0` to `α ⊕ β`, add up to the
same section as over `α`. -/
private theorem sum_disjSum_externalTensorComplex_elim_zero {α β : Type*} (s : Finset α)
    (s' : Finset β) (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∑ i ∈ s.disjSum s',
        ((Sum.elim f₀ 0 i).externalTensorComplex (Sum.elim g₀ 0 i)).prodEuclideanChartedSpace =
      ∑ a ∈ s, ((f₀ a).externalTensorComplex (g₀ a)).prodEuclideanChartedSpace := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  rw [Finset.sum_disjSum]
  refine add_eq_left.2 (Finset.sum_eq_zero fun _ _ ↦ ContMDiffSection.ext fun p ↦ ?_)
  simp

omit [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [ContinuousFiberNorm W F]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] [ContinuousFiberNorm W₂ F₂] in
/-- The sections `(x, y) ↦ f₁_b x ⊗ g₁_b y` of `F ⊠ F₂`, extended by `0` to `α ⊕ β`, add up to the
same section as over `β`. -/
private theorem sum_disjSum_externalTensorComplex_zero_elim {α β : Type*} (s : Finset α)
    (s' : Finset β) (f₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (g₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∑ i ∈ s.disjSum s', ContMDiffSection.prodEuclideanChartedSpace
        ((Sum.elim 0 f₁ i : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯).externalTensorComplex
          (Sum.elim 0 g₁ i : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯)) =
      ∑ a ∈ s', ((f₁ a).externalTensorComplex (g₁ a)).prodEuclideanChartedSpace := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
  have : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  rw [Finset.sum_disjSum]
  refine add_eq_right.2 (Finset.sum_eq_zero fun _ _ ↦ ContMDiffSection.ext fun p ↦ ?_)
  simp

include hv hw in
/-- The vector `u = ∑ₐ (f₀ₐ, 0) ⊗ (g₀ₐ, 0) + ∑_b (0, f₁_b) ⊗ (0, g₁_b)`, indexed by `α ⊕ β`, lies
in the domain of `D = D_P ⊗ 1 + Γ ⊗ D_Q`, and `D u` is the sum of the images of its pure
tensors. -/
private theorem exists_coe_eq_sum_and_gradedTensorSum_eq_sum
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν)
    {α β : Type*} (s : Finset α) (s' : Finset β)
    (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
    (f₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (g₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    ∃ u : (v.gradedTensorSum w lam mu
        ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
          (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ)))).domain,
      (u : Completion (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ) ⊗[ℂ]
          WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))) =
        Completion.coe' (∑ i ∈ s.disjSum s',
          WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (Sum.elim f₀ 0 i),
            ContMDiffSection.toLp 2 μ (Sum.elim 0 f₁ i)) ⊗ₜ[ℂ]
          WithLp.toLp 2 (ContMDiffSection.toLp 2 ν (Sum.elim g₀ 0 i),
            ContMDiffSection.toLp 2 ν (Sum.elim 0 g₁ i))) ∧
      v.gradedTensorSum w lam mu
          ((ContinuousLinearMap.id ℂ (LpSection ℂ V E 2 μ)).withLpProdMap 2
            (-ContinuousLinearMap.id ℂ (LpSection ℂ W F 2 μ))) u =
        Completion.coe' (∑ i ∈ s.disjSum s',
        (WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (P' (Sum.elim 0 f₁ i)),
            ContMDiffSection.toLp 2 μ (P (Sum.elim f₀ 0 i))) ⊗ₜ[ℂ]
          WithLp.toLp 2 (ContMDiffSection.toLp 2 ν (Sum.elim g₀ 0 i),
            ContMDiffSection.toLp 2 ν (Sum.elim 0 g₁ i)) +
        WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (Sum.elim f₀ 0 i),
            -ContMDiffSection.toLp 2 μ (Sum.elim 0 f₁ i)) ⊗ₜ[ℂ]
          WithLp.toLp 2 (ContMDiffSection.toLp 2 ν (Q' (Sum.elim 0 g₁ i)),
            ContMDiffSection.toLp 2 ν (Q (Sum.elim g₀ 0 i))))) := by
  have hmem := Submodule.sum_mem _ (t := s.disjSum s') fun i _ ↦
    coe_tmul_toLp_mem_graph_gradedTensorSum hv hw hP hP' hPP' hQ hQ' hQQ'
      (Sum.elim f₀ 0 i) (Sum.elim 0 f₁ i) (Sum.elim g₀ 0 i) (Sum.elim 0 g₁ i)
  obtain ⟨u, hu₁, hu₂⟩ := (LinearPMap.mem_graph_iff _).1 hmem
  refine ⟨u, ?_, ?_⟩
  · rw [hu₁, Prod.fst_sum, ← Completion.coe_toComplₗᵢ (𝕜 := ℂ), map_sum]
  · rw [hu₂, Prod.snd_sum, ← Completion.coe_toComplₗᵢ (𝕜 := ℂ), map_sum]

variable [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
  [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]

omit [T2Space M] [CompactSpace M] [VectorBundle ℝ V E] [VectorBundle ℝ W F] [T2Space N]
  [CompactSpace N] [VectorBundle ℝ V₂ E₂] [VectorBundle ℝ W₂ F₂] in
/-- The squared norm of a finite sum `∑ᵢ (x₀ᵢ, x₁ᵢ) ⊗ (y₀ᵢ, y₁ᵢ)` in
`(L²(E) ⊕ L²(F)) ⊗ (L²(E₂) ⊕ L²(F₂))` is the sum of the squared norms of its four blocks, read as
sums of pointwise tensors in the `L²` sections of the external tensor products over `M × N`. -/
private theorem norm_sum_toLp_tmul_toLp_sq_eq {γ : Type*} (S : Finset γ)
    (x₀ : γ → LpSection ℂ V E 2 μ) (x₁ : γ → LpSection ℂ W F 2 μ)
    (y₀ : γ → LpSection ℂ V₂ E₂ 2 ν) (y₁ : γ → LpSection ℂ W₂ F₂ 2 ν) :
    ‖∑ i ∈ S, WithLp.toLp 2 (x₀ i, x₁ i) ⊗ₜ[ℂ] WithLp.toLp 2 (y₀ i, y₁ i)‖ ^ 2 =
      ‖∑ i ∈ S, LpSection.prodTmul (x₀ i) (y₀ i)‖ ^ 2 +
        ‖∑ i ∈ S, LpSection.prodTmul (x₁ i) (y₁ i)‖ ^ 2 +
        (‖∑ i ∈ S, LpSection.prodTmul (x₁ i) (y₀ i)‖ ^ 2 +
          ‖∑ i ∈ S, LpSection.prodTmul (x₀ i) (y₁ i)‖ ^ 2) := by
  simp only [TensorProduct.norm_sum_toLp_tmul_toLp_sq, LpSection.norm_sum_prodTmul]

omit [T2Space M] [CompactSpace M] [VectorBundle ℝ V E] [VectorBundle ℝ W F] [T2Space N]
  [CompactSpace N] [VectorBundle ℝ V₂ E₂] [VectorBundle ℝ W₂ F₂] in
/-- The squared norm of a finite sum
`∑ᵢ ((x₀ᵢ, x₁ᵢ) ⊗ (y₀ᵢ, y₁ᵢ) + (x₀ᵢ', x₁ᵢ') ⊗ (y₀ᵢ', y₁ᵢ'))`, with two tensor products of pairs for
each index, is the sum of the squared norms of its four blocks. -/
private theorem norm_sum_add_toLp_tmul_toLp_sq_eq {γ : Type*} (S : Finset γ)
    (x₀ x₀' : γ → LpSection ℂ V E 2 μ) (x₁ x₁' : γ → LpSection ℂ W F 2 μ)
    (y₀ y₀' : γ → LpSection ℂ V₂ E₂ 2 ν) (y₁ y₁' : γ → LpSection ℂ W₂ F₂ 2 ν) :
    ‖∑ i ∈ S, (WithLp.toLp 2 (x₀ i, x₁ i) ⊗ₜ[ℂ] WithLp.toLp 2 (y₀ i, y₁ i) +
        WithLp.toLp 2 (x₀' i, x₁' i) ⊗ₜ[ℂ] WithLp.toLp 2 (y₀' i, y₁' i))‖ ^ 2 =
      ‖∑ i ∈ S, (LpSection.prodTmul (x₀ i) (y₀ i) + LpSection.prodTmul (x₀' i) (y₀' i))‖ ^ 2 +
        ‖∑ i ∈ S, (LpSection.prodTmul (x₁ i) (y₁ i) + LpSection.prodTmul (x₁' i) (y₁' i))‖ ^ 2 +
        (‖∑ i ∈ S, (LpSection.prodTmul (x₁ i) (y₀ i) + LpSection.prodTmul (x₁' i) (y₀' i))‖ ^ 2 +
          ‖∑ i ∈ S,
            (LpSection.prodTmul (x₀ i) (y₁ i) + LpSection.prodTmul (x₀' i) (y₁' i))‖ ^ 2) := by
  -- Index the two terms of each summand by `γ ⊕ γ`.
  have h := norm_sum_toLp_tmul_toLp_sq_eq (S.disjSum S) (Sum.elim x₀ x₀') (Sum.elim x₁ x₁')
    (Sum.elim y₀ y₀') (Sum.elim y₁ y₁')
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, ← Finset.sum_add_distrib] at h
  exact h

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] in
/-- The squared norm of `u = ∑ₐ (f₀ₐ, 0) ⊗ (g₀ₐ, 0) + ∑_b (0, f₁_b) ⊗ (0, g₁_b)`, indexed by
`α ⊕ β`, is the sum of the squared `L²` norms of `∑ₐ f₀ₐ ⊠ g₀ₐ` and `∑_b f₁_b ⊠ g₁_b`. -/
private theorem norm_sum_disjSum_sq {α β : Type*} (s : Finset α) (s' : Finset β)
    (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
    (f₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (g₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    ‖∑ i ∈ s.disjSum s',
        WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (Sum.elim f₀ 0 i),
          ContMDiffSection.toLp 2 μ (Sum.elim 0 f₁ i)) ⊗ₜ[ℂ]
        WithLp.toLp 2 (ContMDiffSection.toLp 2 ν (Sum.elim g₀ 0 i),
          ContMDiffSection.toLp 2 ν (Sum.elim 0 g₁ i))‖ ^ 2 =
      ‖∑ a ∈ s, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₀ a))
          (ContMDiffSection.toLp 2 ν (g₀ a))‖ ^ 2 +
        ‖∑ a ∈ s', LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₁ a))
          (ContMDiffSection.toLp 2 ν (g₁ a))‖ ^ 2 := by
  rw [norm_sum_toLp_tmul_toLp_sq_eq]
  simp [Finset.sum_disjSum]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)] in
/-- The squared norm of `D u`, for `u` as in the previous lemma, is the sum of the squared `L²`
norms of `∑ₐ P f₀ₐ ⊠ g₀ₐ - ∑_b f₁_b ⊠ Q' g₁_b` and `∑ₐ f₀ₐ ⊠ Q g₀ₐ + ∑_b P' f₁_b ⊠ g₁_b`. -/
private theorem norm_sum_disjSum_add_sq {α β : Type*} (s : Finset α) (s' : Finset β)
    (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
    (f₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (g₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯) :
    ‖∑ i ∈ s.disjSum s',
        (WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (P' (Sum.elim 0 f₁ i)),
            ContMDiffSection.toLp 2 μ (P (Sum.elim f₀ 0 i))) ⊗ₜ[ℂ]
          WithLp.toLp 2 (ContMDiffSection.toLp 2 ν (Sum.elim g₀ 0 i),
            ContMDiffSection.toLp 2 ν (Sum.elim 0 g₁ i)) +
        WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (Sum.elim f₀ 0 i),
            -ContMDiffSection.toLp 2 μ (Sum.elim 0 f₁ i)) ⊗ₜ[ℂ]
          WithLp.toLp 2 (ContMDiffSection.toLp 2 ν (Q' (Sum.elim 0 g₁ i)),
            ContMDiffSection.toLp 2 ν (Q (Sum.elim g₀ 0 i))))‖ ^ 2 =
      ‖∑ a ∈ s, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P (f₀ a)))
          (ContMDiffSection.toLp 2 ν (g₀ a)) -
        ∑ a ∈ s', LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₁ a))
          (ContMDiffSection.toLp 2 ν (Q' (g₁ a)))‖ ^ 2 +
      ‖∑ a ∈ s, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₀ a))
          (ContMDiffSection.toLp 2 ν (Q (g₀ a))) +
        ∑ a ∈ s', LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' (f₁ a)))
          (ContMDiffSection.toLp 2 ν (g₁ a))‖ ^ 2 := by
  rw [norm_sum_add_toLp_tmul_toLp_sq_eq]
  simp [Finset.sum_disjSum, sub_eq_add_neg]

namespace IsSectionClassicalElliptic

include hv hw in
/-- The estimate of the next theorem, for given eigenbases `v` and `w` of the Hermitian dilations
of the realizations of `P` and `Q`. -/
private theorem exists_pos_forall_norm_sectionChartReading_sq_add_sq_le_of_hilbertBasis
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
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type u} (s : Finset α) (s' : Finset β)
      (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
      (f₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (g₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
      ‖sectionChartReading (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂) 1
          (∑ a ∈ s, ((f₀ a).externalTensorComplex (g₀ a)).prodEuclideanChartedSpace)‖ ^ 2 +
        ‖sectionChartReading (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂') 1
          (∑ a ∈ s', ((f₁ a).externalTensorComplex (g₁ a)).prodEuclideanChartedSpace)‖ ^ 2 ≤
        C * (‖∑ a ∈ s, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₀ a))
              (ContMDiffSection.toLp 2 ν (g₀ a))‖ ^ 2 +
            ‖∑ a ∈ s', LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₁ a))
              (ContMDiffSection.toLp 2 ν (g₁ a))‖ ^ 2 +
          (‖∑ a ∈ s, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P (f₀ a)))
              (ContMDiffSection.toLp 2 ν (g₀ a)) -
            ∑ a ∈ s', LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₁ a))
              (ContMDiffSection.toLp 2 ν (Q' (g₁ a)))‖ ^ 2 +
          ‖∑ a ∈ s, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₀ a))
              (ContMDiffSection.toLp 2 ν (Q (g₀ a))) +
            ∑ a ∈ s', LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' (f₁ a)))
              (ContMDiffSection.toLp 2 ν (g₁ a))‖ ^ 2)) := by
  obtain ⟨C, hC, H⟩ :=
    exists_pos_forall_norm_sectionChartReading_sq_le_and_le_gradedTensorSum_hermitianDilation.{u}
      hv hw hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ'
  refine ⟨C, hC, fun {α β} s s' f₀ g₀ f₁ g₁ ↦ ?_⟩
  obtain ⟨u, hu, hDu⟩ := exists_coe_eq_sum_and_gradedTensorSum_eq_sum hv hw hP hP' hPP' hQ hQ'
    hQQ' s s' f₀ g₀ f₁ g₁
  -- The comparison of the graph norm of `D` with `H¹(M × N)` for `u`, whose four blocks are the
  -- sections `F₀ ⊠ G₀`, `F₁ ⊠ G₁`, `F₁ ⊠ G₀` and `F₀ ⊠ G₁` of the families extended by `0` to
  -- `α ⊕ β`.
  have key := (H (s.disjSum s') (Sum.elim f₀ 0) (Sum.elim 0 f₁) (Sum.elim g₀ 0) (Sum.elim 0 g₁)
    (fun i ↦ ((Sum.elim f₀ 0 i).externalTensorComplex
      (Sum.elim g₀ 0 i)).prodEuclideanChartedSpace)
    (fun i ↦ ContMDiffSection.prodEuclideanChartedSpace
      ((Sum.elim 0 f₁ i : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯).externalTensorComplex
        (Sum.elim 0 g₁ i : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯)))
    (fun i ↦ ContMDiffSection.prodEuclideanChartedSpace
      ((Sum.elim 0 f₁ i : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯).externalTensorComplex
        (Sum.elim g₀ 0 i)))
    (fun i ↦ ContMDiffSection.prodEuclideanChartedSpace
      ((Sum.elim f₀ 0 i).externalTensorComplex
        (Sum.elim 0 g₁ i : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯)))
    (fun _ _ p ↦ (ContMDiffSection.prodEuclideanChartedSpace_apply _ p).trans
      (ContMDiffSection.externalTensorComplex_apply _ _ p))
    (fun _ _ p ↦ (ContMDiffSection.prodEuclideanChartedSpace_apply _ p).trans
      (ContMDiffSection.externalTensorComplex_apply _ _ p))
    (fun _ _ p ↦ (ContMDiffSection.prodEuclideanChartedSpace_apply _ p).trans
      (ContMDiffSection.externalTensorComplex_apply _ _ p))
    (fun _ _ p ↦ (ContMDiffSection.prodEuclideanChartedSpace_apply _ p).trans
      (ContMDiffSection.externalTensorComplex_apply _ _ p)) u hu).1
  -- The blocks `F₀ ⊠ G₀` and `F₁ ⊠ G₁` are those of the statement; the other two are dropped.
  rw [sum_disjSum_externalTensorComplex_elim_zero, sum_disjSum_externalTensorComplex_zero_elim, hu,
    hDu, Completion.norm_coe, Completion.norm_coe, norm_sum_disjSum_sq,
    norm_sum_disjSum_add_sq] at key
  exact le_trans
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)) key

include hμ hψ hρψ hφ hχφ hν hψ₂ hρψ₂ hφ₂ hχφ₂ in
/-- **The graph norm of the even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q` bounds the norm of
`H¹(M × N)`.** Let `E` and `E₂` carry smooth Hermitian metrics, and let `P : Γ(E) → Γ(F)` and
`Q : Γ(E₂) → Γ(F₂)` be elliptic classical pseudodifferential operators of order `1` with elliptic
classical formal adjoints `P'` and `Q'`. There is `C > 0` such that for all finite sums of pure
tensors of smooth sections `σ₀₀ = ∑ₐ f₀ₐ ⊠ g₀ₐ` of `E ⊠ E₂` and `σ₁₁ = ∑_b f₁_b ⊠ g₁_b` of
`F ⊠ F₂`, read with the product chart data,

`‖σ₀₀‖²_{H¹(M × N)} + ‖σ₁₁‖²_{H¹(M × N)} ≤`
`C (‖σ₀₀‖² + ‖σ₁₁‖² + ‖(P ⊗ 1) σ₀₀ - (1 ⊗ Q') σ₁₁‖² + ‖(1 ⊗ Q) σ₀₀ + (P' ⊗ 1) σ₁₁‖²)`,

where the norms on the right are those of `L²(M × N)` for `μ ⊗ ν`, and `(P ⊗ 1) σ₀₀` is the class
of `∑ₐ P f₀ₐ ⊠ g₀ₐ` (`TauCeti.LpSection.prodTmul`), and so on. The right-hand side is `C` times the
squared graph norm, in the `L²` sections over `M × N`, of the even-to-odd block
`D⁺ = [[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]` of `D = D_P ⊗ 1 + Γ ⊗ D_Q` at `(σ₀₀, σ₁₁)`: on these
sums, the norm of `H¹(M × N)` is bounded by the graph norm of `D⁺`. -/
theorem exists_pos_forall_norm_sectionChartReading_sq_add_sq_le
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
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ C : ℝ, 0 < C ∧ ∀ {α β : Type u} (s : Finset α) (s' : Finset β)
      (f₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
      (g₀ : α → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
      (f₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (g₁ : β → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
      ‖sectionChartReading (fun ij : ι × ι₂ ↦
            prodEuclidean_mem_maximalAtlas (he ij.1) (he₂ ij.2))
          (fun ij ↦ (e ij.1).prodEuclideanCutoff (e₂ ij.2) (ψ ij.1) (ψ₂ ij.2))
          (fun ij ↦ (t ij.1).externalTensor ℂ (t₂ ij.2))
          (fun ij ↦ (ρ ij.1).prodEuclideanMul (ρ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hρ ij.1) (hρ₂ ij.2))
          (ProjectiveTensor.basis b b₂) 1
          (∑ a ∈ s, ((f₀ a).externalTensorComplex (g₀ a)).prodEuclideanChartedSpace)‖ ^ 2 +
        ‖sectionChartReading (fun ij : ι' × ι₂' ↦
            prodEuclidean_mem_maximalAtlas (he' ij.1) (he₂' ij.2))
          (fun ij ↦ (e' ij.1).prodEuclideanCutoff (e₂' ij.2) (φ ij.1) (φ₂ ij.2))
          (fun ij ↦ (t' ij.1).externalTensor ℂ (t₂' ij.2))
          (fun ij ↦ (χ ij.1).prodEuclideanMul (χ₂ ij.2))
          (fun ij ↦ Trivialization.tsupport_prodEuclideanMul_subset_baseSet_externalTensor
            (hχ ij.1) (hχ₂ ij.2))
          (ProjectiveTensor.basis b' b₂') 1
          (∑ a ∈ s', ((f₁ a).externalTensorComplex (g₁ a)).prodEuclideanChartedSpace)‖ ^ 2 ≤
        C * (‖∑ a ∈ s, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₀ a))
              (ContMDiffSection.toLp 2 ν (g₀ a))‖ ^ 2 +
            ‖∑ a ∈ s', LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₁ a))
              (ContMDiffSection.toLp 2 ν (g₁ a))‖ ^ 2 +
          (‖∑ a ∈ s, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P (f₀ a)))
              (ContMDiffSection.toLp 2 ν (g₀ a)) -
            ∑ a ∈ s', LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₁ a))
              (ContMDiffSection.toLp 2 ν (Q' (g₁ a)))‖ ^ 2 +
          ‖∑ a ∈ s, LpSection.prodTmul (ContMDiffSection.toLp 2 μ (f₀ a))
              (ContMDiffSection.toLp 2 ν (Q (g₀ a))) +
            ∑ a ∈ s', LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' (f₁ a)))
              (ContMDiffSection.toLp 2 ν (g₁ a))‖ ^ 2)) := by
  obtain ⟨_, v, _, _, lam, hv, -⟩ :=
    exists_hilbertBasis_hermitianDilation_sectionChartSobolevRealization_toLp_eq hμ he ψ t ρ hρ b
      hψ hρψ he' φ t' χ hχ b' hφ hχφ hE hP hPe hP' hP'e hPP' one_pos
  obtain ⟨_, w, _, _, mu, hw, -⟩ :=
    exists_hilbertBasis_hermitianDilation_sectionChartSobolevRealization_toLp_eq hν he₂ ψ₂ t₂ ρ₂
      hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hE₂ hQ hQe hQ' hQ'e hQQ' one_pos
  exact exists_pos_forall_norm_sectionChartReading_sq_add_sq_le_of_hilbertBasis
    (fun k ↦ (hv k).1) (fun k ↦ (hw k).1) hE hP hPe hP' hP'e hPP' hE₂ hQ hQe hQ' hQ'e hQQ'

end IsSectionClassicalElliptic

end ExternalProductBlock

end TauCeti
