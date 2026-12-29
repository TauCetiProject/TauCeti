/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.ExternalProduct.ProductAction
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum.HermitianSum
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# The equivariant index of elliptic operators in dimension `0`

A compact manifold `M` of dimension `0` is a finite set of points, so the spaces `L²(E, μ)` and
`L²(F, μ)` of sections of Hermitian bundles `E` and `F` over `M` are finite-dimensional. There are
no nonzero covectors, so every operator `P : Γ(E) → Γ(F)` is an elliptic classical
pseudodifferential operator of every order. When a compact group `G` acts on `M`, `E` and `F` with
strongly continuous representations on `L²(E, μ)` and `L²(F, μ)`, and `P` is equivariant, its
equivariant index is

`ind_G P = [L²(E, μ)] - [L²(F, μ)]`

in the representation ring of `G`, whatever `P` and its order are
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_sub_of_finiteDimensional`): the range of `P`
cancels in `[ker P] - [coker P]`.

The equivariant index is therefore multiplicative for external products over manifolds `M₁` and
`M₂` of dimension `0`, with no condition on the operator over the product. Let `P : Γ(E₀) → Γ(E₁)`
be a `G`-equivariant operator over `M₁` and `Q : Γ(F₀) → Γ(F₁)` an `H`-equivariant one over `M₂`,
for compact groups `G` and `H` whose representations on the `L²` sections of `E₀`, `E₁`, `F₀` and
`F₁` are strongly continuous, as they are for smooth actions of Lie groups. Every
`G × H`-equivariant operator `R` from `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` to `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` over `M₁ × M₂` has
`ind_{G × H} R = ind_G P ⊠ ind_H Q`. Indeed the even-to-odd block
`[[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]`, for the formal adjoints `P'` and `Q'`, acts between the
same two representations as `R` and has equivariant index `ind_G P ⊠ ind_H Q`
(`TauCeti.IsSectionClassicalElliptic.exists_formalAdjoint_hermitianSum_equivariantIndex_eq`).

## Main results

* `TauCeti.sectionChartSobolevEquivariantIndex_eq_sub_of_finiteDimensional`: when the spaces of
  `L²` sections are finite-dimensional, `ind_G P = [L²(E, μ)] - [L²(F, μ)]`.
* `TauCeti.sectionChartSobolevEquivariantIndex_eq_of_dim_eq_zero`: in dimension `0`, any two
  equivariant operators between the same bundles, of any orders `≥ 0`, have the same equivariant
  index.
* `sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_dim_eq_zero`, in the
  namespace `TauCeti.IsSectionClassicalElliptic`: `ind_{G × H} R = ind_G P ⊠ ind_H Q` in
  dimension `0`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the multiplicative property of the index).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace TensorProduct TauCeti.IndependentProd

namespace TauCeti

section Index

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm W F]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization V (π V E)) [∀ i, MemTrivializationAtlas (t i)]
  (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
  (b : Module.Basis κ ℂ V)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
  (t' : ι' → Trivialization W (π W F)) [∀ j, MemTrivializationAtlas (t' j)]
  (χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
  (b' : Module.Basis κ' ℂ W)
  (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
  (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1)
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {m : ℝ} (hm : 0 ≤ m)

variable {G : Type*} [Group G] [MulAction G M] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (Φ : IsometricBundleAction ℂ V E G) (Ψ : IsometricBundleAction ℂ W F G)
  (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)

/-- **The equivariant index between finite-dimensional spaces of sections.** Let a compact group
`G` act on a compact manifold, preserving `μ`, and on the bundles `E` and `F` by fibrewise linear
isometries, with strongly continuous representations on `L²(E, μ)` and `L²(F, μ)`. If these two
spaces are finite-dimensional, as in dimension `0`, every equivariant elliptic operator
`P : Γ(E) → Γ(F)` of any order `m ≥ 0` has equivariant index `[L²(E, μ)] - [L²(F, μ)]`. -/
theorem sectionChartSobolevEquivariantIndex_eq_sub_of_finiteDimensional
    [FiniteDimensional ℂ (LpSection ℂ V E 2 μ)] [FiniteDimensional ℂ (LpSection ℂ W F 2 μ)]
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
        hP hPe hΦ hPG hcE hcF =
      SplitK0.of (ContFDRep.ofContRepresentation (Φ.lpSectionRepresentation hμG 2)
          (continuous_clm_apply.2 hcE)) -
        SplitK0.of (ContFDRep.ofContRepresentation (Ψ.lpSectionRepresentation hμG 2)
          (continuous_clm_apply.2 hcF)) := by
  have hR := hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hP hΦ hPG
  have hF : (LinearPMap.graphSndIntertwiningMap hR).toContinuousLinearMap.IsFredholm := by
    rw [LinearPMap.toContinuousLinearMap_graphSndIntertwiningMap]
    exact hPe.isFredholm_graphSnd_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
      hχ b' hφ hχφ hm hP
  rw [sectionChartSobolevEquivariantIndex_def hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ
    Ψ hμG hP hPe hΦ hPG hcE hcF hR hF]
  exact LinearPMap.equivariantIndex_graphSndIntertwiningMap_eq_sub_of_finiteDimensional hR
    (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm) hF hcE hcF

/-- **In dimension `0` the equivariant index depends only on the bundles.** Let a compact group act
as in `TauCeti.sectionChartSobolevEquivariantIndex_eq_sub_of_finiteDimensional` on a compact
manifold of dimension `0`. Any two equivariant operators `P, P' : Γ(E) → Γ(F)`, of any orders
`m, m' ≥ 0`, have the same equivariant index. -/
theorem sectionChartSobolevEquivariantIndex_eq_of_dim_eq_zero (hn : n = 0)
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m' : ℝ}
    (hm' : 0 ≤ m') (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m')
    (hP'e : IsSectionClassicalElliptic m' P')
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hP'G : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P' v y = Ψ g y (P' u (g⁻¹ • y)))
    (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
    (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f) :
    sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm' Φ Ψ hμG
        hP' hP'e hΦ hP'G hcE hcF =
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ hμG
        hP hPe hΦ hPG hcE hcF := by
  have : Finite M := by
    subst hn
    exact ChartedSpace.finite_of_compactSpace (CoordinateSpace 0) M
  have := fun x ↦ VectorBundle.finiteDimensional ℂ V E x
  have := fun x ↦ VectorBundle.finiteDimensional ℂ W F x
  rw [sectionChartSobolevEquivariantIndex_eq_sub_of_finiteDimensional,
    sectionChartSobolevEquivariantIndex_eq_sub_of_finiteDimensional]

end Index

section ExternalProduct

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] [CompactSpace M₁]
  [SecondCountableTopology M₁] [MeasurableSpace M₁] [BorelSpace M₁] {μ : Measure M₁}
  [IsFiniteMeasure μ] {hμ : HasSmoothPositiveDensity (CoordinateSpace n₁) μ}
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] [CompactSpace M₂]
  [SecondCountableTopology M₂] [MeasurableSpace M₂] [BorelSpace M₂] {ν : Measure M₂}
  [IsFiniteMeasure ν] {hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν}
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M₁ → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)] [ContinuousFiberNorm V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M₁ → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)] [ContinuousFiberNorm V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : M₂ → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle W₀ F₀]
  [VectorBundle ℝ W₀ F₀] [VectorBundle ℂ W₀ F₀]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M₂ → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle W₁ F₁]
  [VectorBundle ℝ W₁ F₁] [VectorBundle ℂ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm W₁ F₁]

-- Chart and frame data of `E₀` and `E₁`.
variable
  {ι₀ κ₀ : Type*} [Fintype ι₀] [Fintype κ₀]
  {e₀ : ι₀ → OpenPartialHomeomorph M₁ (CoordinateSpace n₁)}
  {he₀ : ∀ i, e₀ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁}
  {ψ₀ : ∀ i, 𝓓(⟨(e₀ i).target, (e₀ i).open_target⟩, ℝ)}
  {t₀ : ι₀ → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
  {ρ₀ : ι₀ → C^∞⟮𝓘(ℝ, CoordinateSpace n₁), M₁; ℝ⟯}
  {hρ₀ : ∀ i, tsupport (ρ₀ i) ⊆ (t₀ i).baseSet} {b₀ : Module.Basis κ₀ ℂ V₀}
  {hψ₀ : ∀ x, ∑ i, (e₀ i).cutoffPullback (he₀ i) (ψ₀ i) 1 x = 1}
  {hρψ₀ : ∀ i, ∀ z ∈ tsupport (ψ₀ i), ρ₀ i ((e₀ i).symm z) = 1}
  {ι₁ κ₁ : Type*} [Fintype ι₁] [Fintype κ₁]
  {e₁ : ι₁ → OpenPartialHomeomorph M₁ (CoordinateSpace n₁)}
  {he₁ : ∀ i, e₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁}
  {ψ₁ : ∀ i, 𝓓(⟨(e₁ i).target, (e₁ i).open_target⟩, ℝ)}
  {t₁ : ι₁ → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
  {ρ₁ : ι₁ → C^∞⟮𝓘(ℝ, CoordinateSpace n₁), M₁; ℝ⟯}
  {hρ₁ : ∀ i, tsupport (ρ₁ i) ⊆ (t₁ i).baseSet} {b₁ : Module.Basis κ₁ ℂ V₁}
  {hψ₁ : ∀ x, ∑ i, (e₁ i).cutoffPullback (he₁ i) (ψ₁ i) 1 x = 1}
  {hρψ₁ : ∀ i, ∀ z ∈ tsupport (ψ₁ i), ρ₁ i ((e₁ i).symm z) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₁, E₁⟯}

-- Chart and frame data of `F₀` and `F₁`.
variable
  {ι₀' κ₀' : Type*} [Fintype ι₀'] [Fintype κ₀']
  {e₀' : ι₀' → OpenPartialHomeomorph M₂ (CoordinateSpace n₂)}
  {he₀' : ∀ i, e₀' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂}
  {ψ₀' : ∀ i, 𝓓(⟨(e₀' i).target, (e₀' i).open_target⟩, ℝ)}
  {t₀' : ι₀' → Trivialization W₀ (π W₀ F₀)} [∀ i, MemTrivializationAtlas (t₀' i)]
  {ρ₀' : ι₀' → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), M₂; ℝ⟯}
  {hρ₀' : ∀ i, tsupport (ρ₀' i) ⊆ (t₀' i).baseSet} {b₀' : Module.Basis κ₀' ℂ W₀}
  {hψ₀' : ∀ x, ∑ i, (e₀' i).cutoffPullback (he₀' i) (ψ₀' i) 1 x = 1}
  {hρψ₀' : ∀ i, ∀ z ∈ tsupport (ψ₀' i), ρ₀' i ((e₀' i).symm z) = 1}
  {ι₁' κ₁' : Type*} [Fintype ι₁'] [Fintype κ₁']
  {e₁' : ι₁' → OpenPartialHomeomorph M₂ (CoordinateSpace n₂)}
  {he₁' : ∀ i, e₁' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂}
  {ψ₁' : ∀ i, 𝓓(⟨(e₁' i).target, (e₁' i).open_target⟩, ℝ)}
  {t₁' : ι₁' → Trivialization W₁ (π W₁ F₁)} [∀ i, MemTrivializationAtlas (t₁' i)]
  {ρ₁' : ι₁' → C^∞⟮𝓘(ℝ, CoordinateSpace n₂), M₂; ℝ⟯}
  {hρ₁' : ∀ i, tsupport (ρ₁' i) ⊆ (t₁' i).baseSet} {b₁' : Module.Basis κ₁' ℂ W₁}
  {hψ₁' : ∀ x, ∑ i, (e₁' i).cutoffPullback (he₁' i) (ψ₁' i) 1 x = 1}
  {hρψ₁' : ∀ i, ∀ z ∈ tsupport (ψ₁' i), ρ₁' i ((e₁' i).symm z) = 1}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₁, F₁⟯}

-- The real smooth structures of the orthogonal sums are hypotheses, as in the theorems applied
-- below.
variable
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  -- chart and frame data of the even bundle `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁`
  {ιe κe : Type*} [Fintype ιe] [Fintype κe]
  {ee : ιe → OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
  {hee : ∀ i, ee i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)}
  {ψe : ∀ i, 𝓓(⟨(ee i).target, (ee i).open_target⟩, ℝ)}
  {te : ιe → Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)))}
  [∀ i, MemTrivializationAtlas (te i)]
  {ρe : ιe → C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯}
  {hρe : ∀ i, tsupport (ρe i) ⊆ (te i).baseSet}
  {be : Module.Basis κe ℂ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)}
  {hψe : ∀ x, ∑ i, (ee i).cutoffPullback (hee i) (ψe i) 1 x = 1}
  {hρψe : ∀ i, ∀ z ∈ tsupport (ψe i), ρe i ((ee i).symm z) = 1}

-- The groups `G` and `H` and their isometric actions on the bundles.
variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M₁]
  {H : Type*} [Group H] [TopologicalSpace H] [MulAction H M₂]
  {Φ₀ : IsometricBundleAction ℂ V₀ E₀ G} {Φ₁ : IsometricBundleAction ℂ V₁ E₁ G}
  {Ψ₀ : IsometricBundleAction ℂ W₀ F₀ H} {Ψ₁ : IsometricBundleAction ℂ W₁ F₁ H}
  {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ} {hνH : ∀ h : H, MeasurePreserving (h • ·) ν ν}

omit [Fintype κe] in
/-- The class of the `L²` sections of `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` minus that of the `L²` sections of
`E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` is `ind_G P ⊠ ind_H Q`, for equivariant elliptic operators `P` and `Q` of order
`1` over finite manifolds. -/
private theorem of_sub_of_eq_contRepRingExternalTensor [Finite M₁] [Finite M₂]
    [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup H] [CompactSpace H]
    (hcE₀ : ∀ f, Continuous fun g ↦ Φ₀.lpSectionRepresentation hμG 2 g f)
    (hcE₁ : ∀ f, Continuous fun g ↦ Φ₁.lpSectionRepresentation hμG 2 g f)
    (hcF₀ : ∀ f, Continuous fun h ↦ Ψ₀.lpSectionRepresentation hνH 2 h f)
    (hcF₁ : ∀ f, Continuous fun h ↦ Ψ₁.lpSectionRepresentation hνH 2 h f)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
    (hΦ₀ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯, ∀ x, v x = Φ₀ g x (u (g⁻¹ • x)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯),
      (∀ x, v x = Φ₀ g x (u (g⁻¹ • x))) → ∀ x, P v x = Φ₁ g x (P u (g⁻¹ • x)))
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1) (hQe : IsSectionClassicalElliptic 1 Q)
    (hΨ₀ : ∀ (h : H) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯, ∀ y, v y = Ψ₀ h y (u (h⁻¹ • y)))
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯),
      (∀ y, v y = Ψ₀ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₁ h y (Q u (h⁻¹ • y)))
    (hψe : ∀ x, ∑ i, (ee i).cutoffPullback (hee i) (ψe i) 1 x = 1)
    (hρψe : ∀ i, ∀ z ∈ tsupport (ψe i), ρe i ((ee i).symm z) = 1)
    (hρe : ∀ i, tsupport (ρe i) ⊆ (te i).baseSet)
    (be : Module.Basis κe ℂ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)) :
    SplitK0.of (ContFDRep.ofContRepresentation _ (continuous_clm_apply.2
        ((Φ₀.externalTensor Ψ₀).continuous_lpSectionRepresentation_hermitianSum_apply
          (IndependentProd.measurePreserving_smul hμG hνH) (Φ₁.externalTensor Ψ₁)
          (Φ₀.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₀ hcE₀ hcF₀)
          (Φ₁.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₁ hcE₁ hcF₁)))) -
        SplitK0.of (ContFDRep.ofContRepresentation _ (continuous_clm_apply.2
          ((Φ₁.externalTensor Ψ₀).continuous_lpSectionRepresentation_hermitianSum_apply
            (IndependentProd.measurePreserving_smul hμG hνH) (Φ₀.externalTensor Ψ₁)
            (Φ₁.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₀ hcE₁ hcF₀)
            (Φ₀.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₁ hcE₀ hcF₁)))) =
      contRepRingExternalTensor ℂ G H
        (sectionChartSobolevEquivariantIndex hμ he₀ ψ₀ t₀ ρ₀ hρ₀ b₀ hψ₀ hρψ₀ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hψ₁
          hρψ₁ zero_le_one Φ₀ Φ₁ hμG hP hPe hΦ₀ hPG hcE₀ hcE₁)
        (sectionChartSobolevEquivariantIndex hν he₀' ψ₀' t₀' ρ₀' hρ₀' b₀' hψ₀' hρψ₀' he₁' ψ₁' t₁'
          ρ₁' hρ₁' b₁' hψ₁' hρψ₁' zero_le_one Ψ₀ Ψ₁ hνH hQ hQe hΨ₀ hQH hcF₀ hcF₁) := by
  borelize (G × H)
  have : Fintype κe := FiniteDimensional.fintypeBasisIndex be
  have hc := (Φ₀.externalTensor Ψ₀).continuous_lpSectionRepresentation_hermitianSum_apply
      (IndependentProd.measurePreserving_smul hμG hνH) (Φ₁.externalTensor Ψ₁)
      (Φ₀.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₀ hcE₀ hcF₀)
      (Φ₁.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₁ hcE₁ hcF₁)
  have hc' := (Φ₁.externalTensor Ψ₀).continuous_lpSectionRepresentation_hermitianSum_apply
      (IndependentProd.measurePreserving_smul hμG hνH) (Φ₀.externalTensor Ψ₁)
      (Φ₁.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₀ hcE₁ hcF₀)
      (Φ₀.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₁ hcE₀ hcF₁)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
  let _ := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
  let _ := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
  let _ := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
  -- The even-to-odd block `T` of `D_P ⊗ 1 + Γ ⊗ D_Q` has equivariant index `ind P ⊠ ind Q`.
  refine (hPe.exists_formalAdjoint_hermitianSum_equivariantIndex_eq (hμ := hμ) (hν := hν)
    (hc₀ := hee) (T₀ := te) (hρ₀ := hρe) (b₀ := be) (he := he₀) (t := t₀) (hρ := hρ₀) (b := b₀)
    (hψ := hψ₀) (hρψ := hρψ₀) (he' := he₁) (t' := t₁) (hχ := hρ₁) (b' := b₁) (hφ := hψ₁)
    (hχφ := hρψ₁) (he₂ := he₀') (t₂ := t₀') (hρ₂ := hρ₀') (b₂ := b₀') (hψ₂ := hψ₀')
    (hρψ₂ := hρψ₀') (he₂' := he₁') (t₂' := t₁') (hχ₂ := hρ₁') (b₂' := b₁') (hφ₂ := hψ₁')
    (hχφ₂ := hρψ₁') hψe hρψe hcE₀ hcE₁ hcF₀ hcF₁ .of_discreteTopology .of_discreteTopology hP
    hΦ₀ hPG .of_discreteTopology .of_discreteTopology hQ hQe hΨ₀ hQH).elim
      fun P' h ↦ h.elim fun Q' hA ↦ hA.2.2.elim fun T hT ↦
        hT.2.2.elim fun hTf h ↦ h.elim fun hTF hTi ↦ ?_
  -- It is densely defined, since its domain is the image of `H¹` in `L²`.
  refine (LinearPMap.equivariantIndex_graphSndIntertwiningMap_eq_sub_of_finiteDimensional hTf
    ?_ hTF hc hc').symm.trans (hTi _ hc')
  rw [LinearMap.domain_domainOperator, LinearMap.coe_range]
  exact denseRange_sectionChartSobolevToLpSection hee ψe te ρe hρe be (hμ.prod hν) hψe hρψe
    zero_le_one

-- Chart and frame data of the odd bundle `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`.
variable
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  {ιd κd : Type*} [Fintype ιd] [Fintype κd]
  {ed : ιd → OpenPartialHomeomorph (M₁ × M₂) (CoordinateSpace (n₁ + n₂))}
  {hed : ∀ i, ed i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) ∞ (M₁ × M₂)}
  {ψd : ∀ i, 𝓓(⟨(ed i).target, (ed i).open_target⟩, ℝ)}
  {td : ιd → Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)))}
  [∀ i, MemTrivializationAtlas (td i)]
  {ρd : ιd → C^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂)), M₁ × M₂; ℝ⟯}
  {hρd : ∀ i, tsupport (ρd i) ⊆ (td i).baseSet}
  {bd : Module.Basis κd ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)}
  {hψd : ∀ x, ∑ i, (ed i).cutoffPullback (hed i) (ψd i) 1 x = 1}
  {hρψd : ∀ i, ∀ z ∈ tsupport (ψd i), ρd i ((ed i).symm z) = 1}

variable [IsTopologicalGroup G] [CompactSpace G] [IsTopologicalGroup H] [CompactSpace H]

namespace IsSectionClassicalElliptic

/-- **The equivariant index is multiplicative in dimension `0`.** Let compact topological groups `G`
and `H` act on compact manifolds `M₁` and `M₂` of dimension `0`, preserving finite measures `μ` and
`ν` with positive densities, and by fibrewise linear isometries on Hermitian bundles `E₀`, `E₁` over
`M₁` and `F₀`, `F₁` over `M₂`. Assume that the representations of `G` on `L²(E₀, μ)` and
`L²(E₁, μ)`, and of `H` on `L²(F₀, ν)` and `L²(F₁, ν)`, are strongly continuous. Let
`P : Γ(E₀) → Γ(E₁)` be a `G`-equivariant and `Q : Γ(F₀) → Γ(F₁)` an `H`-equivariant operator, of
any orders `≥ 0`. Then every
`G × H`-equivariant operator

`R : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)`

over `M₁ × M₂`, of any order `≥ 0`, has `ind_{G × H} R = ind_G P ⊠ ind_H Q` in the representation
ring of `G × H`. No relation between `R` and the operators `P` and `Q` is assumed: there are no
nonzero covectors at which their principal symbols could be compared, and the equivariant index
depends only on the bundles. -/
theorem sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_dim_eq_zero
    (hn : n₁ + n₂ = 0) {m₁ m₂ m : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm : 0 ≤ m)
    (hcE₀ : ∀ f, Continuous fun g ↦ Φ₀.lpSectionRepresentation hμG 2 g f)
    (hcE₁ : ∀ f, Continuous fun g ↦ Φ₁.lpSectionRepresentation hμG 2 g f)
    (hcF₀ : ∀ f, Continuous fun h ↦ Ψ₀.lpSectionRepresentation hνH 2 h f)
    (hcF₁ : ∀ f, Continuous fun h ↦ Ψ₁.lpSectionRepresentation hνH 2 h f)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m₁)
    (hPe : IsSectionClassicalElliptic m₁ P)
    (hΦ₀ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯, ∀ x, v x = Φ₀ g x (u (g⁻¹ • x)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯),
      (∀ x, v x = Φ₀ g x (u (g⁻¹ • x))) → ∀ x, P v x = Φ₁ g x (P u (g⁻¹ • x)))
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hΨ₀ : ∀ (h : H) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯, ∀ y, v y = Ψ₀ h y (u (h⁻¹ • y)))
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯),
      (∀ y, v y = Ψ₀ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₁ h y (Q u (h⁻¹ • y)))
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hRe : IsSectionClassicalElliptic m R)
    (hΦΨ : ∀ (g : G × H) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯,
      ∀ p, v p = (Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p)))
    (hRG : ∀ (g : G × H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ p, v p = (Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
      ∀ p, R v p = (Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁) g p (R u (g⁻¹ • p))) :
    sectionChartSobolevEquivariantIndex (hμ.prod hν) hee ψe te ρe hρe be hψe hρψe hed ψd td ρd hρd
        bd hψd hρψd hm ((Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁))
        ((Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁))
        (IndependentProd.measurePreserving_smul hμG hνH) hR hRe hΦΨ hRG
        ((Φ₀.externalTensor Ψ₀).continuous_lpSectionRepresentation_hermitianSum_apply
          (IndependentProd.measurePreserving_smul hμG hνH) (Φ₁.externalTensor Ψ₁)
          (Φ₀.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₀ hcE₀ hcF₀)
          (Φ₁.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₁ hcE₁ hcF₁))
        ((Φ₁.externalTensor Ψ₀).continuous_lpSectionRepresentation_hermitianSum_apply
          (IndependentProd.measurePreserving_smul hμG hνH) (Φ₀.externalTensor Ψ₁)
          (Φ₁.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₀ hcE₁ hcF₀)
          (Φ₀.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH Ψ₁ hcE₀ hcF₁)) =
      contRepRingExternalTensor ℂ G H
        (sectionChartSobolevEquivariantIndex hμ he₀ ψ₀ t₀ ρ₀ hρ₀ b₀ hψ₀ hρψ₀ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hψ₁
          hρψ₁ hm₁ Φ₀ Φ₁ hμG hP hPe hΦ₀ hPG hcE₀ hcE₁)
        (sectionChartSobolevEquivariantIndex hν he₀' ψ₀' t₀' ρ₀' hρ₀' b₀' hψ₀' hρψ₀' he₁' ψ₁' t₁'
          ρ₁' hρ₁' b₁' hψ₁' hρψ₁' hm₂ Ψ₀ Ψ₁ hνH hQ hQe hΨ₀ hQH hcF₀ hcF₁) := by
  have hn₁ : n₁ = 0 := by omega
  have hn₂ : n₂ = 0 := by omega
  have : Finite M₁ := by
    subst hn₁
    exact ChartedSpace.finite_of_compactSpace (CoordinateSpace 0) M₁
  have : Finite M₂ := by
    subst hn₂
    exact ChartedSpace.finite_of_compactSpace (CoordinateSpace 0) M₂
  -- `P` and `Q` are also elliptic of order `1`, with the same equivariant indices.
  have hP₁ := mem_sectionClassicalPseudodifferentialOperators_of_dim_eq_zero hn₁
    (.of_compactSpace P) 1
  have hQ₁ := mem_sectionClassicalPseudodifferentialOperators_of_dim_eq_zero hn₂
    (.of_compactSpace Q) 1
  have hP₁e : IsSectionClassicalElliptic 1 P := by
    subst hn₁
    exact isSectionClassicalElliptic_iff.2 isSectionClassicalEllipticAt_of_subsingleton
  have hQ₁e : IsSectionClassicalElliptic 1 Q := by
    subst hn₂
    exact isSectionClassicalElliptic_iff.2 isSectionClassicalEllipticAt_of_subsingleton
  exact (sectionChartSobolevEquivariantIndex_eq_sub_of_finiteDimensional ..).trans <|
    (of_sub_of_eq_contRepRingExternalTensor hcE₀ hcE₁ hcF₀ hcF₁ hP₁ hP₁e hΦ₀ hPG hQ₁ hQ₁e hΨ₀ hQH
      hψe hρψe hρe be).trans <| congrArg₂ (fun a b ↦ contRepRingExternalTensor ℂ G H a b)
        (sectionChartSobolevEquivariantIndex_eq_of_dim_eq_zero (hn := hn₁) ..)
        (sectionChartSobolevEquivariantIndex_eq_of_dim_eq_zero (hn := hn₂) ..)

end IsSectionClassicalElliptic

end ExternalProduct

end TauCeti
