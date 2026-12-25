/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.ExternalProduct.ProductAction
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum.HermitianSum
public import TauCeti.MeasureTheory.Function.LpSection.Action.ContMDiff
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum.Approximation
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Equivariant

/-!
# Multiplicativity of the equivariant index

Let `G` and `H` be compact Lie groups acting smoothly on compact manifolds `M₁` and `M₂`,
preserving measures with smooth positive densities, and smoothly by fibrewise linear isometries on
Hermitian bundles `E₀`, `E₁` over `M₁` and `F₀`, `F₁` over `M₂`. Let `P : Γ(E₀) → Γ(E₁)` be a
`G`-equivariant and `Q : Γ(F₀) → Γ(F₁)` an `H`-equivariant elliptic classical pseudodifferential
operator of order `1`.
The external product of their principal symbols, cut off to be smooth, is the symbol
`A_χ = A_χ(σ_P, σ_P†, σ_Q, σ_Q†)` (`TauCeti.sectionExternalProductCotangentSymbol`) from
`E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` to `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁` over `M₁ × M₂`. This file proves the multiplicative
property of the index of Atiyah and Singer: every `G × H`-equivariant elliptic classical operator
`R` of order `1` with principal symbol `A_χ` has

`ind_{G × H} R = ind_G P ⊠ ind_H Q`

in the representation ring of `G × H`, where `⊠` is the external tensor product of representations
(`TauCeti.contRepRingExternalTensor`).

The proof compares `R` with the even-to-odd block of the graded external product,

`D⁺ = [[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]`,

where `P'` and `Q'` are the formal adjoints. Between orthogonal sums of bundles it is a bounded
operator `T : H¹ → L²` whose equivariant index is `ind_G P ⊠ ind_H Q`, computed from the kernels of
`P`, `P'`, `Q` and `Q'`
(`TauCeti.IsSectionClassicalElliptic.exists_hermitianSum_equivariantIndex_eq`). In general `D⁺` is
not pseudodifferential, since its symbol `A`, the uncut external product, need not be smooth at
covectors which vanish on one factor. But there are classical operators arbitrarily close to `T` in
operator norm whose principal symbol is positive relative to `A`
(`TauCeti.IsSectionClassicalElliptic.exists_norm_sub_lt_and_re_inner_uncut_pos`), and as soon as one
of them is close enough to `T`, the equivariant index of `T` is that of `R`, by
`TauCeti.exists_pos_equivariantIndex_eq_of_re_inner_uncut_pos_hermitianSum_externalTensor`. Its
hypotheses on the symbols hold since the principal symbols of the equivariant operators `P` and `Q`
are equivariant (`TauCeti.apply_sectionClassicalPrincipalSymbol_eq_of_equivariant`).

## Main results

* `IsSectionClassicalElliptic.sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor`:
  `ind_{G × H} R = ind_G P ⊠ ind_H Q` for every equivariant elliptic classical operator `R` whose
  principal symbol is the cut-off external product of those of `P` and `Q`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the multiplicative property of the index).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace TensorProduct TauCeti.IndependentProd

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace
  contMDiffSMul_prodEuclideanChartedSpace

/-! ### The real structures of the external products -/

section RealStructure

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n') N]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  (E : M → Type*) [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  (F : N → Type*) [TopologicalSpace (TotalSpace W F)] [∀ y, NormedAddCommGroup (F y)]
  [∀ y, InnerProductSpace ℂ (F y)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n')]

/-- The complex external product of smooth bundles is a smooth real vector bundle in the product
charts, for some real structure on its fibres. -/
private theorem exists_contMDiffVectorBundle_real_externalTensor :
    ∃ (_ : ∀ p, Module ℝ (ExternalTensor ℂ E F p))
      (_ : VectorBundle ℝ (ProjectiveTensor ℂ V W) (ExternalTensor ℂ E F)),
      ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W) (ExternalTensor ℂ E F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
  ⟨fun _ ↦ Module.complexToReal _, VectorBundle.restrictScalars ℝ ℂ _ _,
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace⟩

end RealStructure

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
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯}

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
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₁, F₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯}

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

/-- The even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q` between the orthogonal sums, with equivariant index
`ind_G P ⊠ ind_H Q`, as in
`TauCeti.IsSectionClassicalElliptic.exists_hermitianSum_equivariantIndex_eq`, for formal adjoints
`P'` and `Q'` of `P` and `Q`. They are elliptic classical operators since `P` and `Q` are. -/
private theorem exists_hermitianSum_equivariantIndex_eq_of_formalAdjoint
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₁) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₁ F₁)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hΦ₀ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯, ∀ x, v x = Φ₀ g x (u (g⁻¹ • x)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯),
      (∀ x, v x = Φ₀ g x (u (g⁻¹ • x))) → ∀ x, P v x = Φ₁ g x (P u (g⁻¹ • x)))
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1) (hQe : IsSectionClassicalElliptic 1 Q)
    (hQQ' : ∀ u v, ∫ y, ⟪Q u y, v y⟫_ℂ ∂ν = ∫ y, ⟪u y, Q' v y⟫_ℂ ∂ν)
    (hΨ₀ : ∀ (h : H) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯, ∀ y, v y = Ψ₀ h y (u (h⁻¹ • y)))
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯),
      (∀ y, v y = Ψ₀ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₁ h y (Q u (h⁻¹ • y)))
    (hcE₀ : ∀ f, Continuous fun g ↦ Φ₀.lpSectionRepresentation hμG 2 g f)
    (hcE₁ : ∀ f, Continuous fun g ↦ Φ₁.lpSectionRepresentation hμG 2 g f)
    (hcF₀ : ∀ f, Continuous fun h ↦ Ψ₀.lpSectionRepresentation hνH 2 h f)
    (hcF₁ : ∀ f, Continuous fun h ↦ Ψ₁.lpSectionRepresentation hνH 2 h f) :
    ∃ T : sectionChartSobolevSpace hee ψe te ρe hρe be 1 →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
          (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν),
      (∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
            ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
            HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯) (u' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯)
          (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₁, E₁⟯)
          (v' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₁, F₁⟯),
        (∀ p, HermitianSum.toProd p (s p) = ((u p.1 ⊗ₜ[ℂ] u' p.2 : ExternalTensor ℂ E₀ F₀ p),
          (v p.1 ⊗ₜ[ℂ] v' p.2 : ExternalTensor ℂ E₁ F₁ p))) →
        LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace hee ψe te ρe hρe be 1 s)) =
          WithLp.toLp 2
            (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u)) (ContMDiffSection.toLp 2 ν u') -
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ v) (ContMDiffSection.toLp 2 ν (Q' v')),
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q u')) +
              LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' v))
                (ContMDiffSection.toLp 2 ν v'))) ∧
      ((sectionChartSobolevToLpSection (μ.prod ν) hee ψe te ρe hρe be (hμ.prod hν) hψe hρψe
          zero_le_one).toLinearMap.domainOperator T.toLinearMap
        (sectionChartSobolevToLpSection_injective hee ψe te ρe hρe be (hμ.prod hν) hψe hρψe
          zero_le_one)).IsClosed ∧
      ∃ (hf : ((sectionChartSobolevToLpSection (μ.prod ν) hee ψe te ρe hρe be (hμ.prod hν) hψe hρψe
          zero_le_one).toLinearMap.domainOperator T.toLinearMap
        (sectionChartSobolevToLpSection_injective hee ψe te ρe hρe be (hμ.prod hν) hψe hρψe
          zero_le_one)).IsEquivariant
          (((Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁)).lpSectionRepresentation
            (IndependentProd.measurePreserving_smul hμG hνH) 2)
          (((Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁)).lpSectionRepresentation
            (IndependentProd.measurePreserving_smul hμG hνH) 2))
        (hF : (LinearPMap.graphSndIntertwiningMap hf).toContinuousLinearMap.IsFredholm),
        ∀ hc hc', (LinearPMap.graphSndIntertwiningMap hf).equivariantIndex hF hc hc' =
          contRepRingExternalTensor ℂ G H
            (sectionChartSobolevEquivariantIndex hμ he₀ ψ₀ t₀ ρ₀ hρ₀ b₀ hψ₀ hρψ₀ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁
              hψ₁ hρψ₁ zero_le_one Φ₀ Φ₁ hμG hP hPe hΦ₀ hPG hcE₀ hcE₁)
            (sectionChartSobolevEquivariantIndex hν he₀' ψ₀' t₀' ρ₀' hρ₀' b₀' hψ₀' hρψ₀' he₁' ψ₁'
              t₁' ρ₁' hρ₁' b₁' hψ₁' hρψ₁' zero_le_one Ψ₀ Ψ₁ hνH hQ hQe hΨ₀ hQH hcF₀ hcF₁) := by
  -- The formal adjoints are elliptic classical operators.
  have hP' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hE₀ hE₁
    hP hPP'
  have hP'e := (isSectionClassicalElliptic_iff_of_forall_integral_inner_eq hμ hE₀ hE₁ hP hPP').2 hPe
  have hQ' := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hν hF₀ hF₁
    hQ hQQ'
  have hQ'e := (isSectionClassicalElliptic_iff_of_forall_integral_inner_eq hν hF₀ hF₁ hQ hQQ').2 hQe
  exact hPe.exists_hermitianSum_equivariantIndex_eq hψe hρψe hcE₀ hcE₁ hcF₀ hcF₁ hE₀ hP hP' hP'e
    hPP' hΦ₀ hPG hF₀ hQ hQe hQ' hQ'e hQQ' hΨ₀ hQH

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

/-- **The equivariant index is multiplicative for external products of elliptic operators.** Let
compact Lie groups `G` and `H` act smoothly on compact manifolds `M₁` and `M₂`, preserving finite
measures `μ` and `ν` with smooth positive densities, and smoothly by fibrewise linear isometries
(`TauCeti.IsometricBundleAction.IsContMDiff`) on Hermitian bundles `E₀`, `E₁` over `M₁` and `F₀`,
`F₁` over `M₂` with smooth metrics. Let `P : Γ(E₀) → Γ(E₁)` be a `G`-equivariant and
`Q : Γ(F₀) → Γ(F₁)` an `H`-equivariant elliptic classical pseudodifferential operator of order `1`,
with formal adjoints `P'` and `Q'`. Let

`R : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)`

be a `G × H`-equivariant elliptic classical operator of order `1` on `M₁ × M₂` between the
orthogonal sums, whose principal symbol at nonzero covectors is the cut-off external product
`A_χ(σ_P, σ_P†, σ_Q, σ_Q†)` of the principal symbols of `P` and `Q`, with `G`- and `H`-invariant
functions `q₁` and `q₂` in the ratios of the cutoff (such functions exist by
`TauCeti.exists_mem_homogeneousCotangentSymbols_invariant`). Then

`ind_{G × H} R = ind_G P ⊠ ind_H Q`

in the representation ring of `G × H`.

The smoothness of the actions gives the strong continuity of the representations on `L²` sections
and the preservation of smooth sections, from which the three indices are defined. The statement
holds for all chart and frame data computing them. -/
theorem IsSectionClassicalElliptic.sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor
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
    (hP : P ∈ sectionClassicalPseudodifferentialOperators 1) (hPe : IsSectionClassicalElliptic 1 P)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯),
      (∀ x, v x = Φ₀ g x (u (g⁻¹ • x))) → ∀ x, P v x = Φ₁ g x (P u (g⁻¹ • x)))
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1) (hQe : IsSectionClassicalElliptic 1 Q)
    (hQQ' : ∀ u v, ∫ y, ⟪Q u y, v y⟫_ℂ ∂ν = ∫ y, ⟪u y, Q' v y⟫_ℂ ∂ν)
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯),
      (∀ y, v y = Ψ₀ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₁ h y (Q u (h⁻¹ • y)))
    (χ : ConicCutoff) {q₁ : (x : M₁) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ) → ℝ}
    {q₂ : (y : M₂) → (TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ) → ℝ} {k : ℝ} (hk : 0 < k)
    (hq₁ : (fun x ξ ↦ (q₁ x ξ : ℂ)) ∈ homogeneousCotangentSymbols n₁ M₁ k)
    (hq₂ : (fun y η ↦ (q₂ y η : ℂ)) ∈ homogeneousCotangentSymbols n₂ M₂ k)
    (hq₁pos : ∀ x ξ, ξ ≠ 0 → 0 < q₁ x ξ) (hq₂pos : ∀ y η, η ≠ 0 → 0 < q₂ y η)
    (hq₁G : ∀ (g : G) x (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n₁) x →L[ℝ] ℝ),
      q₁ (g⁻¹ • x) (ξ.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₁) 𝓘(ℝ, CoordinateSpace n₁)
        (g • · : M₁ → M₁) (g⁻¹ • x))) = q₁ x ξ)
    (hq₂G : ∀ (h : H) y (η : TangentSpace 𝓘(ℝ, CoordinateSpace n₂) y →L[ℝ] ℝ),
      q₂ (h⁻¹ • y) (η.comp (mfderiv 𝓘(ℝ, CoordinateSpace n₂) 𝓘(ℝ, CoordinateSpace n₂)
        (h • · : M₂ → M₂) (h⁻¹ • y))) = q₂ y η)
    {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators 1)
    (hRe : IsSectionClassicalElliptic 1 R)
    (hRG : ∀ (g : G × H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ p, v p = (Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
      ∀ p, R v p = (Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁) g p (R u (g⁻¹ • p)))
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol 1 R p ζ =
      (HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ (sectionClassicalPrincipalSymbol 1 P)
          (sectionSymbolAdjoint V₀ V₁ (sectionClassicalPrincipalSymbol 1 P))
          (sectionClassicalPrincipalSymbol 1 Q)
          (sectionSymbolAdjoint W₀ W₁ (sectionClassicalPrincipalSymbol 1 Q)) p ζ ∘ₗ
        (HermitianSum.toProd p).toLinearMap) :
    sectionChartSobolevEquivariantIndex (hμ.prod hν) hee ψe te ρe hρe be hψe hρψe hed ψd td ρd hρd
        bd hψd hρψd zero_le_one ((Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁))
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
  -- The real smooth structures of the external tensor products.
  refine (exists_contMDiffVectorBundle_real_externalTensor (n := n₁) (n' := n₂) V₀ E₀ W₀
    F₀).elim fun _ h ↦ h.elim fun _ _ ↦ ?_
  refine (exists_contMDiffVectorBundle_real_externalTensor (n := n₁) (n' := n₂) V₁ E₁ W₁
    F₁).elim fun _ h ↦ h.elim fun _ _ ↦ ?_
  refine (exists_contMDiffVectorBundle_real_externalTensor (n := n₁) (n' := n₂) V₁ E₁ W₀
    F₀).elim fun _ h ↦ h.elim fun _ _ ↦ ?_
  refine (exists_contMDiffVectorBundle_real_externalTensor (n := n₁) (n' := n₂) V₀ E₀ W₁
    F₁).elim fun _ h ↦ h.elim fun _ _ ↦ ?_
  borelize (G × H)
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n₁) ∞ G M₁ :=
    ContMDiffSMul.contMDiffConstSMul IG
  have : ContMDiffConstSMul 𝓘(ℝ, CoordinateSpace n₂) ∞ H M₂ :=
    ContMDiffSMul.contMDiffConstSMul IH
  -- The even-to-odd block `T` of `D_P ⊗ 1 + Γ ⊗ D_Q`, with equivariant index `ind P ⊠ ind Q`.
  refine
    (exists_hermitianSum_equivariantIndex_eq_of_formalAdjoint (hμ := hμ) (hν := hν) (hee := hee)
      (te := te) (hρe := hρe) (be := be) (hψe := hψe) (hρψe := hρψe) (he₀ := he₀) (t₀ := t₀)
      (hρ₀ := hρ₀) (b₀ := b₀) (hψ₀ := hψ₀) (hρψ₀ := hρψ₀) (he₁ := he₁) (t₁ := t₁) (hρ₁ := hρ₁)
      (b₁ := b₁) (hψ₁ := hψ₁) (hρψ₁ := hρψ₁) (he₀' := he₀') (t₀' := t₀') (hρ₀' := hρ₀')
      (b₀' := b₀') (hψ₀' := hψ₀') (hρψ₀' := hρψ₀') (he₁' := he₁') (t₁' := t₁') (hρ₁' := hρ₁')
      (b₁' := b₁') (hψ₁' := hψ₁') (hρψ₁' := hρψ₁')
      hE₀ hE₁ hF₀ hF₁ hP hPe hPP' hΦ₀.exists_contMDiffSection_apply_eq hPG hQ hQe hQQ'
      hΨ₀.exists_contMDiffSection_apply_eq hQH
      (hΦ₀.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
      (hΦ₁.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
      (hΨ₀.continuous_lpSectionRepresentation_apply hνH ENNReal.ofNat_ne_top)
      (hΨ₁.continuous_lpSectionRepresentation_apply hνH ENNReal.ofNat_ne_top)).elim
      fun T hT ↦ hT.2.2.elim fun hTf h ↦ h.elim fun hTF hTi ↦ ?_
  -- Classical operators within `δ` of `T` and positive relative to `A` compute its index by `R`.
  refine
    (exists_pos_equivariantIndex_eq_of_re_inner_uncut_pos_hermitianSum_externalTensor
      (he' := hed) (φ := ψd) (t' := td) (θ := ρd) (hθ := hρd) (β' := bd) (hφ := hψd) (hθφ := hρψd)
      hΦ₀ hΦ₁ hΨ₀ hΨ₁ one_pos hT.2.1 hTf hTF).elim fun δ hδ ↦ ?_
  -- There is such an operator `X`.
  refine (hPe.exists_norm_sub_lt_and_re_inner_uncut_pos hμ hν hE₀ hE₁ hF₀ hF₁ one_pos hP hPP' hQ hQe
    hQQ' hψe hρψe hψd hρψd T hT.1 hδ.1 (t' := td) (hθ := hρd) (β' := bd)).elim fun X hX ↦ ?_
  -- The principal symbols of the equivariant operators `P` and `Q` are equivariant.
  exact (hδ.2 X hX.1 hX.2.1 χ hk hq₁ hq₂ hq₁pos hq₂pos hq₁G hq₂G
    (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := P))
    (sectionClassicalPrincipalSymbol_mem_sectionHomogeneousCotangentSymbols (P := Q))
    (fun x _ ↦ isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hPe x) _)
    (fun y _ ↦ isSectionClassicalEllipticAt_iff.1 (isSectionClassicalElliptic_iff.1 hQe y) _)
    (fun g ↦ apply_sectionClassicalPrincipalSymbol_eq_of_equivariant Φ₀ Φ₁ g
      (hΦ₀.exists_contMDiffSection_apply_eq g) (hΦ₁.exists_contMDiffSection_apply_eq g) (hPG g) 1)
    (fun h ↦ apply_sectionClassicalPrincipalSymbol_eq_of_equivariant Ψ₀ Ψ₁ h
      (hΨ₀.exists_contMDiffSection_apply_eq h) (hΨ₁.exists_contMDiffSection_apply_eq h) (hQH h) 1)
    hE₀ hE₁ hF₀ hF₁ hR hRe hRG hRA hX.2.2).symm.trans (hTi _ _)

end TauCeti
