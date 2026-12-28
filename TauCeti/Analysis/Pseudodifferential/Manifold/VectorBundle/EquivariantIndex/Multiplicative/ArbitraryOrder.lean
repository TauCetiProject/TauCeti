/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.Multiplicative
import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.InvariantWeight
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.RealOrder
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Equivariant
import TauCeti.LinearAlgebra.LinearMap.Segment

/-!
# Multiplicativity of the equivariant index for operators of any order

Let `G` and `H` be compact Lie groups acting smoothly on compact manifolds `M₁` and `M₂`, not both
of dimension `0`, preserving measures with smooth positive densities, and smoothly by fibrewise
linear isometries on Hermitian bundles `E₀`, `E₁` over `M₁` and `F₀`, `F₁` over `M₂`. Let
`P : Γ(E₀) → Γ(E₁)` be a `G`-equivariant elliptic classical pseudodifferential operator of order
`m₁ ≥ 0`, and `Q : Γ(F₀) → Γ(F₁)` an `H`-equivariant one of order `m₂ ≥ 0`. The blocks of the
external product symbol of `P` and `Q` are homogeneous of the two different degrees `m₁` and `m₂`,
so the external product is formed after normalizing the symbols: with functions `r₁` and `r₂`
positive at nonzero covectors, such as `|ξ| ^ (l - m₁)` and `|η| ^ (l - m₂)`, the symbols
`a = r₁ σ(P)` and `b = r₂ σ(Q)` have a common degree `l`. This file proves that every
`G × H`-equivariant elliptic classical operator `R` of any order `m ≥ 0`, from
`E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` to `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` over `M₁ × M₂`, whose principal symbol is a positive
multiple `w A_χ(a, a†, b, b†)` of the cut-off external product
(`TauCeti.sectionExternalProductCotangentSymbol`), has

`ind_{G × H} R = ind_G P ⊠ ind_H Q`

in the representation ring of `G × H`. So neither the orders, nor their normalization, nor the
choice of the cutoff changes the index of the external product. In particular `P`, `Q` and `R` may
have the same order `m`, with `r₁ = r₂ = w = 1`: then the principal symbol of `R` is the cut-off
external product of the principal symbols of `P` and `Q` themselves.

## The argument

By `exists_symbol_eq_smul_and_sectionEquivariantIndex_eq`, in the namespace
`TauCeti.IsSectionClassicalElliptic`, there are equivariant elliptic operators `P₁` and `Q₁` of
order `1` with the equivariant indices of `P` and `Q`, whose principal symbols are positive
multiples of those of `P` and `Q`. With invariant smooth homogeneous weights in the cutoffs, the
external product of the symbols of `P₁` and `Q₁` is the principal symbol of an equivariant elliptic
operator `R'` of order `1`
(`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_hermitianSum_externalTensor`), and
`ind R' = ind P₁ ⊠ ind Q₁`
(`sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor` in the same namespace). The
change of order applies to `R'` as well, over `M₁ × M₂`, and gives an operator `R''` of order `m`
with `ind R'' = ind R'` whose principal symbol is a positive multiple of that of `R'`. The symbols
`a` and `σ(P₁)`, and `b` and `σ(Q₁)`, are positive multiples of each other, so the straight-line
homotopies between them are elliptic. Since the equivariant index of an operator whose principal
symbol is a positive multiple of an external product is invariant under such homotopies of the
factors
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol_adjoint`),
`ind R = ind R''`.

## Main results

* `sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_eq_smul`, in the namespace
  `TauCeti.IsSectionClassicalElliptic`: `ind_{G × H} R = ind_G P ⊠ ind_H Q` for `P`, `Q` and `R` of
  any orders `m₁, m₂, m ≥ 0`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the multiplicative property of the index, and the reduction of the factors to
  order one).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace TensorProduct TauCeti.IndependentProd

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace
  contMDiffSMul_prodEuclideanChartedSpace

section ChangeOfOrder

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
  {m k : ℝ}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MulAction G M]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ}

variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [ChartedSpace HG G] [LieGroup IG ∞ G] [CompactSpace G]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]

namespace IsSectionClassicalElliptic

/-- `IsSectionClassicalElliptic.exists_symbol_eq_smul_and_sectionEquivariantIndex_eq` for orders
`m, k ≥ 0`, for the equivariant indices in `L²` formed with an invariant measure and with chart and
frame data. -/
private theorem exists_symbol_eq_smul_and_sectionChartSobolevEquivariantIndex_eq
    (hm : 0 ≤ m) (hk : 0 ≤ k) (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPe : IsSectionClassicalElliptic m P)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y))) :
    ∃ (N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hN : N ∈ sectionClassicalPseudodifferentialOperators k)
      (hNe : IsSectionClassicalElliptic k N)
      (hNG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Ψ g y (N u (g⁻¹ • y))),
      (∃ w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ,
        (∀ x ξ, ξ ≠ 0 → 0 < w x ξ) ∧ ∀ x ξ, ξ ≠ 0 →
          sectionClassicalPrincipalSymbol k N x ξ =
            (w x ξ : ℂ) • sectionClassicalPrincipalSymbol m P x ξ) ∧
      sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hk Φ Ψ
          hμG hN hNe hΦ.exists_contMDiffSection_apply_eq hNG
          (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ.exists_contMDiffSection_apply_eq hPG
          (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) := by
  obtain ⟨N, hN, hNe, hNG, hσ, hind⟩ :=
    hPe.exists_symbol_eq_smul_and_sectionEquivariantIndex_eq hΦ hΨ hE hP
      ((hΦ.isIntertwiningMap_sectionRepresentation_iff hΨ).2 hPG) k
  rw [hΦ.isIntertwiningMap_sectionRepresentation_iff hΨ] at hNG
  exact ⟨N, hN, hNe, hNG, hσ,
    (sectionChartSobolevEquivariantIndex_eq_sectionEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t'
      χ hχ b' hφ hχφ hk hμG hΦ hΨ hN hNe hNG).trans <| hind.trans
      (sectionChartSobolevEquivariantIndex_eq_sectionEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ
        t' χ hχ b' hφ hχφ hm hμG hΦ hΨ hP hPe hPG).symm⟩

end IsSectionClassicalElliptic

end ChangeOfOrder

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

-- Chart and frame data of the odd bundle `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`.
variable [NeZero (n₁ + n₂)]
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

-- `G` and `H` are compact Lie groups acting smoothly on `M₁` and `M₂`.
variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [IsTopologicalGroup G] [ChartedSpace HG G] [T2Space G] [LieGroup IG ∞ G] [CompactSpace G]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n₁) ∞ G M₁]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH] [FiniteDimensional ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH} [IH.Boundaryless]
  [IsTopologicalGroup H] [ChartedSpace HH H] [T2Space H] [LieGroup IH ∞ H] [CompactSpace H]
  [ContMDiffSMul IH 𝓘(ℝ, CoordinateSpace n₂) ∞ H M₂]

namespace IsSectionClassicalElliptic

omit [SecondCountableTopology M₁] [MeasurableSpace M₁] [BorelSpace M₁] [SecondCountableTopology M₂]
  [MeasurableSpace M₂] [BorelSpace M₂] [ContinuousFiberNorm V₀ E₀] [ContinuousFiberNorm V₁ E₁]
  [ContinuousFiberNorm W₀ F₀] [ContinuousFiberNorm W₁ F₁] in
/-- For equivariant elliptic operators `P` and `Q` of order `1`, there is an equivariant elliptic
operator `R` of order `1` whose principal symbol is their cut-off external product, for some
invariant smooth homogeneous functions in the ratios of the cutoffs. -/
private theorem exists_invariant_and_sectionClassicalPrincipalSymbol_eq_externalProduct
    (hΦ₀ : Φ₀.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n₁) ∞)
    (hΦ₁ : Φ₁.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n₁) ∞)
    (hΨ₀ : Ψ₀.IsContMDiff IH 𝓘(ℝ, CoordinateSpace n₂) ∞)
    (hΨ₁ : Ψ₁.IsContMDiff IH 𝓘(ℝ, CoordinateSpace n₂) ∞)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁)
    (hPe : IsSectionClassicalElliptic 1 P)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯),
      (∀ x, v x = Φ₀ g x (u (g⁻¹ • x))) → ∀ x, P v x = Φ₁ g x (P u (g⁻¹ • x)))
    (hQe : IsSectionClassicalElliptic 1 Q)
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯),
      (∀ y, v y = Ψ₀ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₁ h y (Q u (h⁻¹ • y)))
    (χ : ConicCutoff) :
    ∃ (q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ)
      (q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ)
      (R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
          ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
          HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
          ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
          HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯),
      R ∈ sectionClassicalPseudodifferentialOperators 1 ∧ IsSectionClassicalElliptic 1 R ∧
      (∀ (g : G × H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
          ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
          HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
        (∀ p, v p = (Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
        ∀ p, R v p =
          (Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁) g p (R u (g⁻¹ • p))) ∧
      (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ 1 ∧
      (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ 1 ∧
      (∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) ∧ (∀ y η, η ≠ 0 → 0 < q₂ y η) ∧
      (∀ (g : G) x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ),
        q₁ (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁)
          (g • · : M₁ → M₁) (g⁻¹ • x))) = q₁ x ξ) ∧
      (∀ (h : H) y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ),
        q₂ (h⁻¹ • y) (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂)
          (h • · : M₂ → M₂) (h⁻¹ • y))) = q₂ y η) ∧
      ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol 1 R p ζ =
        (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
          sectionExternalProductCotangentSymbol χ q₁ q₂ (sectionClassicalPrincipalSymbol 1 P)
            (sectionSymbolAdjoint V₀ V₁ (sectionClassicalPrincipalSymbol 1 P))
            (sectionClassicalPrincipalSymbol 1 Q)
            (sectionSymbolAdjoint W₀ W₁ (sectionClassicalPrincipalSymbol 1 Q)) p ζ ∘ₗ
          (HermitianSum.toProd p).toLinearMap := by
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n₁) ∞ G M₁ :=
    ContMDiffSMul.contMDiffConstSMul IG
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n₂) ∞ H M₂ :=
    ContMDiffSMul.contMDiffConstSMul IH
  -- The functions `q₁` and `q₂` are invariant, smooth and homogeneous of degree `1`.
  obtain ⟨q₁, hq₁, hq₁pos, hq₁G⟩ :=
    exists_mem_homogeneousCotangentSymbols_invariant (n := n₁) (M := M₁) IG G one_ne_zero
  obtain ⟨q₂, hq₂, hq₂pos, hq₂G⟩ :=
    exists_mem_homogeneousCotangentSymbols_invariant (n := n₂) (M := M₂) IH H one_ne_zero
  obtain ⟨R, hR, hRe, hRA, hRG⟩ :=
    exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_hermitianSum_externalTensor
      hΦ₀ hΦ₁ hΨ₀ hΨ₁ χ one_pos hq₁ hq₂ hq₁pos hq₂pos hq₁G hq₂G
      (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := P) (m := 1))
      (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := Q) (m := 1))
      (fun x _ ↦ isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x) _)
      (fun y _ ↦ isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hQe y) _)
      (fun g ↦ apply_sectionClassicalPrincipalSymbol_eq_of_equivariant Φ₀ Φ₁ g
        (hΦ₀.exists_contMDiffSection_apply_eq g) (hΦ₁.exists_contMDiffSection_apply_eq g) (hPG g) 1)
      (fun h ↦ apply_sectionClassicalPrincipalSymbol_eq_of_equivariant Ψ₀ Ψ₁ h
        (hΨ₀.exists_contMDiffSection_apply_eq h) (hΨ₁.exists_contMDiffSection_apply_eq h) (hQH h) 1)
      hE₀ hE₁ hF₀ hF₁
  exact ⟨q₁, q₂, R, hR, hRe, hRG, hq₁, hq₂, hq₁pos, hq₂pos, hq₁G, hq₂G, hRA⟩

/-- For equivariant elliptic operators `P` and `Q` of order `1`, an equivariant elliptic operator
`R` of order `m ≥ 0` has `ind R = ind P ⊠ ind Q` if its principal symbol is a positive multiple of
the cut-off external product of families `a` and `b` which the straight-line homotopies join to
`σ(P)` and `σ(Q)` through bijective maps at nonzero covectors. -/
private theorem sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_bijective
    {m : ℝ} (hm : 0 ≤ m)
    (hΦ₀ : Φ₀.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n₁) ∞)
    (hΦ₁ : Φ₁.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n₁) ∞)
    (hΨ₀ : Ψ₀.IsContMDiff IH 𝓘(ℝ, CoordinateSpace n₂) ∞)
    (hΨ₁ : Ψ₁.IsContMDiff IH 𝓘(ℝ, CoordinateSpace n₂) ∞)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1)
    (hPe : IsSectionClassicalElliptic 1 P)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯),
      (∀ x, v x = Φ₀ g x (u (g⁻¹ • x))) → ∀ x, P v x = Φ₁ g x (P u (g⁻¹ • x)))
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQe : IsSectionClassicalElliptic 1 Q)
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯),
      (∀ y, v y = Ψ₀ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₁ h y (Q u (h⁻¹ • y)))
    (χ : ConicCutoff) {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0) (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ)
    (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {a : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → E₀ x →ₗ[ℂ] E₁ x}
    {b : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → F₀ y →ₗ[ℂ] F₁ y}
    (ha : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
      Function.Bijective ((1 - τ : ℂ) • a x ξ + (τ : ℂ) • sectionClassicalPrincipalSymbol 1 P x ξ))
    (hb : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ y η, η ≠ 0 →
      Function.Bijective ((1 - τ : ℂ) • b y η + (τ : ℂ) • sectionClassicalPrincipalSymbol 1 Q y η))
    {w : (p : M₁ × M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) → ℝ}
    (hw : ∀ p ζ, ζ ≠ 0 → 0 < w p ζ)
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hRe : IsSectionClassicalElliptic m R)
    (hRG : ∀ (g : G × H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ p, v p = (Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
      ∀ p, R v p = (Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁) g p (R u (g⁻¹ • p)))
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R p ζ =
      (w p ζ : ℂ) • ((HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap)) :
    sectionChartSobolevEquivariantIndex (hμ.prod hν) hee ψe te ρe hρe be hψe hρψe hed ψd td ρd hρd
        bd hψd hρψd hm ((Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁))
        ((Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁))
        (IndependentProd.measurePreserving_smul hμG hνH) hR hRe
        (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁).exists_contMDiffSection_apply_eq hRG
        ((hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁).continuous_lpSectionRepresentation_apply
          (IndependentProd.measurePreserving_smul hμG hνH) ENNReal.ofNat_ne_top)
        ((hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁).continuous_lpSectionRepresentation_apply
          (IndependentProd.measurePreserving_smul hμG hνH) ENNReal.ofNat_ne_top) =
      contRepRingExternalTensor ℂ G H
        (sectionChartSobolevEquivariantIndex hμ he₀ ψ₀ t₀ ρ₀ hρ₀ b₀ hψ₀ hρψ₀ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hψ₁
          hρψ₁ zero_le_one Φ₀ Φ₁ hμG hP hPe hΦ₀.exists_contMDiffSection_apply_eq hPG
          (hΦ₀.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΦ₁.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top))
        (sectionChartSobolevEquivariantIndex hν he₀' ψ₀' t₀' ρ₀' hρ₀' b₀' hψ₀' hρψ₀' he₁' ψ₁' t₁'
          ρ₁' hρ₁' b₁' hψ₁' hρψ₁' zero_le_one Ψ₀ Ψ₁ hνH hQ hQe hΨ₀.exists_contMDiffSection_apply_eq
          hQH
          (hΨ₀.continuous_lpSectionRepresentation_apply hνH ENNReal.ofNat_ne_top)
          (hΨ₁.continuous_lpSectionRepresentation_apply hνH ENNReal.ofNat_ne_top)) := by
  -- The external product `R'` of `P` and `Q`, of order `1`.
  obtain ⟨q₁', q₂', R', hR', hR'e, hR'G, hq₁', hq₂', hq₁'pos, hq₂'pos, hq₁'G, hq₂'G, hR'A⟩ :=
    hPe.exists_invariant_and_sectionClassicalPrincipalSymbol_eq_externalProduct hΦ₀ hΦ₁ hΨ₀ hΨ₁
      hE₀ hE₁ hF₀ hF₁ hPG hQe hQH χ
  -- Bring it to order `m`, multiplying its symbol by a positive function.
  obtain ⟨R'', hR'', hR''e, hR''G, ⟨w', hw', hσR''⟩, hind⟩ :=
    hR'e.exists_symbol_eq_smul_and_sectionChartSobolevEquivariantIndex_eq (hμ := hμ.prod hν)
      (he := hee) (ψ := ψe) (t := te) (ρ := ρe) (hρ := hρe) (b := be) (hψ := hψe) (hρψ := hρψe)
      (he' := hed) (φ := ψd) (t' := td) (χ := ρd) (hχ := hρd) (b' := bd) (hφ := hψd)
      (hχφ := hρψd) (hμG := IndependentProd.measurePreserving_smul hμG hνH) zero_le_one hm
      (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁) (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁)
      (hE₀.hermitianSum_externalTensor_rclikeToReal_prodEuclideanChartedSpace hE₁ hF₀ hF₁) hR' hR'G
  -- `R` and `R''` are joined by a homotopy, since the factors of their symbols are.
  exact (sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol_adjoint
    (hμ := hμ.prod hν) (hμG := IndependentProd.measurePreserving_smul hμG hνH) χ χ hq₁0 hq₂0 hq₁pos
    hq₂pos (fun x ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁').1 x))
    (fun y ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂').1 y))
    hq₁'pos hq₂'pos ha hb hw hw' hm hR hRe hR'' hR''e hRA
    (fun p ζ hζ ↦ by rw [hσR'' p ζ hζ, hR'A p ζ hζ]) _ hRG hR''G _ _).trans <|
    hind.trans <| hPe.sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor hΦ₀ hΦ₁
      hΨ₀ hΨ₁ hE₀ hE₁ hF₀ hF₁ hP hPG hQ hQe hQH χ one_pos hq₁' hq₂' hq₁'pos hq₂'pos hq₁'G hq₂'G
      hR' hR'e hR'G hR'A

/-- **The equivariant index is multiplicative for elliptic operators of any orders `≥ 0`.** Let
compact Lie groups `G` and `H` act smoothly on compact manifolds `M₁` and `M₂`, not both of
dimension `0` (`n₁ + n₂ > 0`), preserving finite measures `μ` and `ν` with smooth positive
densities, and smoothly by fibrewise linear isometries (`TauCeti.IsometricBundleAction.IsContMDiff`)
on Hermitian bundles `E₀`, `E₁` over `M₁` and `F₀`, `F₁` over `M₂` with smooth metrics. Let
`P : Γ(E₀) → Γ(E₁)` be a `G`-equivariant elliptic classical pseudodifferential operator of real
order `m₁ ≥ 0`, and `Q : Γ(F₀) → Γ(F₁)` an `H`-equivariant one of real order `m₂ ≥ 0`. Let

`R : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)`

be a `G × H`-equivariant elliptic classical operator of real order `m ≥ 0` on `M₁ × M₂` between the
orthogonal sums, whose principal symbol at nonzero covectors is a positive multiple
`w A_χ(a, a†, b, b†)` of the cut-off external product of the rescaled symbols `a = r₁ σ(P)` and
`b = r₂ σ(Q)`, for functions `r₁`, `r₂` and `w` positive at nonzero covectors, such as
`|ξ| ^ (m - m₁)`, `|η| ^ (m - m₂)` and `1`. The functions `q₁` and `q₂` in the ratios of the cutoff
vanish at the zero covector and are positive at the others. Then

`ind_{G × H} R = ind_G P ⊠ ind_H Q`

in the representation ring of `G × H`.

The functions `r₁`, `r₂`, `w`, `q₁` and `q₂` need not be smooth, homogeneous or invariant: only the
principal symbol of `R` formed with them has these properties. For `m₁ = m₂ = m = 1`,
`r₁ = r₂ = w = 1` and invariant smooth homogeneous `q₁` and `q₂` this is
`sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor`, in the same namespace. -/
theorem sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_eq_smul
    {m₁ m₂ m : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hm : 0 ≤ m)
    (hΦ₀ : Φ₀.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n₁) ∞)
    (hΦ₁ : Φ₁.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n₁) ∞)
    (hΨ₀ : Ψ₀.IsContMDiff IH 𝓘(ℝ, CoordinateSpace n₂) ∞)
    (hΨ₁ : Ψ₁.IsContMDiff IH 𝓘(ℝ, CoordinateSpace n₂) ∞)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m₁)
    (hPe : IsSectionClassicalElliptic m₁ P)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯),
      (∀ x, v x = Φ₀ g x (u (g⁻¹ • x))) → ∀ x, P v x = Φ₁ g x (P u (g⁻¹ • x)))
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯),
      (∀ y, v y = Ψ₀ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₁ h y (Q u (h⁻¹ • y)))
    (χ : ConicCutoff) {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hq₁0 : ∀ x, q₁ x 0 = 0) (hq₂0 : ∀ y, q₂ y 0 = 0) (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ)
    (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    {r₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {r₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ}
    (hr₁ : ∀ x ξ, ξ ≠ 0 → 0 < r₁ x ξ) (hr₂ : ∀ y η, η ≠ 0 → 0 < r₂ y η)
    {w : (p : M₁ × M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace (n₁ + n₂)) p →L[ℝ] ℝ) → ℝ}
    (hw : ∀ p ζ, ζ ≠ 0 → 0 < w p ζ)
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators m)
    (hRe : IsSectionClassicalElliptic m R)
    (hRG : ∀ (g : G × H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ p, v p = (Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
      ∀ p, R v p = (Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁) g p (R u (g⁻¹ • p)))
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R p ζ =
      (w p ζ : ℂ) • ((HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂
          (fun x ξ ↦ (r₁ x ξ : ℂ) • sectionClassicalPrincipalSymbol m₁ P x ξ)
          (sectionSymbolAdjoint V₀ V₁
            (fun x ξ ↦ (r₁ x ξ : ℂ) • sectionClassicalPrincipalSymbol m₁ P x ξ))
          (fun y η ↦ (r₂ y η : ℂ) • sectionClassicalPrincipalSymbol m₂ Q y η)
          (sectionSymbolAdjoint W₀ W₁
            (fun y η ↦ (r₂ y η : ℂ) • sectionClassicalPrincipalSymbol m₂ Q y η)) p ζ ∘ₗ
        (HermitianSum.toProd p).toLinearMap)) :
    sectionChartSobolevEquivariantIndex (hμ.prod hν) hee ψe te ρe hρe be hψe hρψe hed ψd td ρd hρd
        bd hψd hρψd hm ((Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁))
        ((Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁))
        (IndependentProd.measurePreserving_smul hμG hνH) hR hRe
        (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁).exists_contMDiffSection_apply_eq hRG
        ((hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁).continuous_lpSectionRepresentation_apply
          (IndependentProd.measurePreserving_smul hμG hνH) ENNReal.ofNat_ne_top)
        ((hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁).continuous_lpSectionRepresentation_apply
          (IndependentProd.measurePreserving_smul hμG hνH) ENNReal.ofNat_ne_top) =
      contRepRingExternalTensor ℂ G H
        (sectionChartSobolevEquivariantIndex hμ he₀ ψ₀ t₀ ρ₀ hρ₀ b₀ hψ₀ hρψ₀ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hψ₁
          hρψ₁ hm₁ Φ₀ Φ₁ hμG hP hPe hΦ₀.exists_contMDiffSection_apply_eq hPG
          (hΦ₀.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΦ₁.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top))
        (sectionChartSobolevEquivariantIndex hν he₀' ψ₀' t₀' ρ₀' hρ₀' b₀' hψ₀' hρψ₀' he₁' ψ₁' t₁'
          ρ₁' hρ₁' b₁' hψ₁' hρψ₁' hm₂ Ψ₀ Ψ₁ hνH hQ hQe hΨ₀.exists_contMDiffSection_apply_eq
          hQH
          (hΨ₀.continuous_lpSectionRepresentation_apply hνH ENNReal.ofNat_ne_top)
          (hΨ₁.continuous_lpSectionRepresentation_apply hνH ENNReal.ofNat_ne_top)) := by
  -- Bring `P` and `Q` to order `1`, multiplying their symbols by positive functions.
  obtain ⟨P₁, hP₁, hP₁e, hP₁G, ⟨w₁, hw₁, hσP₁⟩, hindP⟩ :=
    hPe.exists_symbol_eq_smul_and_sectionChartSobolevEquivariantIndex_eq (hμ := hμ) (he := he₀)
      (ψ := ψ₀) (t := t₀) (ρ := ρ₀) (hρ := hρ₀) (b := b₀) (hψ := hψ₀) (hρψ := hρψ₀) (he' := he₁)
      (φ := ψ₁) (t' := t₁) (χ := ρ₁) (hχ := hρ₁) (b' := b₁) (hφ := hψ₁) (hχφ := hρψ₁) (hμG := hμG)
      hm₁ zero_le_one hΦ₀ hΦ₁ hE₀ hP hPG
  obtain ⟨Q₁, hQ₁, hQ₁e, hQ₁H, ⟨w₂, hw₂, hσQ₁⟩, hindQ⟩ :=
    hQe.exists_symbol_eq_smul_and_sectionChartSobolevEquivariantIndex_eq (hμ := hν) (he := he₀')
      (ψ := ψ₀') (t := t₀') (ρ := ρ₀') (hρ := hρ₀') (b := b₀') (hψ := hψ₀') (hρψ := hρψ₀')
      (he' := he₁') (φ := ψ₁') (t' := t₁') (χ := ρ₁') (hχ := hρ₁') (b' := b₁') (hφ := hψ₁')
      (hχφ := hρψ₁') (hμG := hνH) hm₂ zero_le_one hΨ₀ hΨ₁ hF₀ hQ hQH
  -- The symbols of `P₁` and `Q₁` are joined by homotopies to the given multiples of those of `P`
  -- and `Q`.
  refine .trans ?_ (congrArg₂ (fun a b ↦ contRepRingExternalTensor ℂ G H a b) hindP hindQ)
  exact hP₁e.sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_bijective hm hΦ₀
    hΦ₁ hΨ₀ hΨ₁ hE₀ hE₁ hF₀ hF₁ hP₁ hP₁G hQ₁ hQ₁e hQ₁H χ hq₁0 hq₂0 hq₁pos hq₂pos
    (fun _ hτ x ξ hξ ↦ by
      rw [hσP₁ x ξ hξ]
      exact LinearMap.bijective_smul_smul_add_smul_smul
        (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x) ξ hξ)
        hτ (hr₁ x ξ hξ) (hw₁ x ξ hξ))
    (fun _ hτ y η hη ↦ by
      rw [hσQ₁ y η hη]
      exact LinearMap.bijective_smul_smul_add_smul_smul
        (isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hQe y) η hη)
        hτ (hr₂ y η hη) (hw₂ y η hη)) hw hR hRe hRG hRA

end IsSectionClassicalElliptic

end TauCeti
