/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Power.EquivariantIndex
public import TauCeti.MeasureTheory.Function.LpSection.Action.ExternalTensor

/-!
# The equivariant index of the external product of two elliptic operators

Let `P : Γ(E) → Γ(F)` be a `G`-equivariant elliptic classical pseudodifferential operator of order
`m` between Hermitian bundles over a compact manifold `M`, and `Q : Γ(E₂) → Γ(F₂)` an
`H`-equivariant one of order `m₂` over a compact manifold `N`, each with an equivariant formal
adjoint `P'`, `Q'`. Their order-zero normalizations

`T₁ = P (1 + P' P)^(-1/2) : L²(E) → L²(F)`, `T₂ = Q (1 + Q' Q)^(-1/2) : L²(E₂) → L²(F₂)`

are bounded equivariant Fredholm operators with the equivariant indices of `P` and `Q`
(`TauCeti.IsSectionClassicalElliptic.exists_equivariantIndex_comp_negPow_id_add_comp_eq`). This
file shows that their external product block

`D = [[T₁ ⊗ 1, -(1 ⊗ T₂†)], [1 ⊗ T₂, T₁† ⊗ 1]] :`
`L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`

on the `L²` sections of external tensor products over `M × N`
(`ContIntertwiningMap.lpSectionExternalProductBlock`) is Fredholm, with equivariant index for
`G × H` the external product of the equivariant indices of `P` and `Q`
(`TauCeti.IsSectionClassicalElliptic.exists_equivariantIndex_lpSectionExternalProductBlock_eq`):

`ind_{G × H} D = ind_G P ⊠ ind_H Q`.

This is the product formula of Atiyah and Singer for the bounded realization of the product of two
equivariant elliptic operators. It does not show that `D` is the realization of a classical
pseudodifferential operator on `M × N`.

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_equivariantIndex_lpSectionExternalProductBlock_eq`:
  the external product block of the normalizations of `P` and `Q` is Fredholm with equivariant
  index `ind_G P ⊠ ind_H Q`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the external product of a `G`-equivariant and an `H`-equivariant elliptic operator
  and the multiplicativity of its index in `R(G × H)`).
-/

public section

noncomputable section

open Bundle MeasureTheory LinearPMap
open scoped NNReal ContDiff Manifold Distributions InnerProductSpace ContRepresentation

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
  {m : ℝ} {hm : 0 ≤ m}
  {G : Type*} [Group G] [MulAction G M] [TopologicalSpace G] {Φ : IsometricBundleAction ℂ V E G}
  {Ψ : IsometricBundleAction ℂ W F G} {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ}
  (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
  (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
  (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
    (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
  (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
  (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)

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
  {m₂ : ℝ} {hm₂ : 0 ≤ m₂}
  {H : Type*} [Group H] [MulAction H N] [TopologicalSpace H]
  {Φ₂ : IsometricBundleAction ℂ V₂ E₂ H}
  {Ψ₂ : IsometricBundleAction ℂ W₂ F₂ H} {hνH : ∀ h : H, MeasurePreserving (h • ·) ν ν}
  (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂) (hQe : IsSectionClassicalElliptic m₂ Q)
  (hΦ₂ : ∀ (h : H) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
    ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯, ∀ y, v y = Φ₂ h y (u (h⁻¹ • y)))
  (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
    (∀ y, v y = Φ₂ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₂ h y (Q u (h⁻¹ • y)))
  (hcE₂ : ∀ f, Continuous fun h ↦ Φ₂.lpSectionRepresentation hνH 2 h f)
  (hcF₂ : ∀ f, Continuous fun h ↦ Ψ₂.lpSectionRepresentation hνH 2 h f)
  [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
  [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]

include hP hPe hΦ hPG hQ hQe hΦ₂ hQH

/-- **The equivariant index of the external product of two elliptic operators.** On compact
manifolds `M` and `N`, let `P : Γ(E) → Γ(F)` be a `G`-equivariant elliptic classical
pseudodifferential operator of order `m ≥ 0` with `2 m` a positive natural number, and
`Q : Γ(E₂) → Γ(F₂)` an `H`-equivariant one of order `m₂`, with equivariant formal adjoints `P'` and
`Q'`. The bounded normalizations `T₁ = P (1 + P' P)^(-1/2)` on `L²(E, μ)` and
`T₂ = Q (1 + Q' Q)^(-1/2)` on `L²(E₂, ν)` have an external product block
`D : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)` for `μ ⊗ ν` which is Fredholm, with
equivariant index `ind_{G × H} D = ind_G P ⊠ ind_H Q`. -/
theorem IsSectionClassicalElliptic.exists_equivariantIndex_lpSectionExternalProductBlock_eq
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) {k : ℕ}
    (hk : m + m = k + 1)
    (hP'G : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯),
      (∀ y, v y = Ψ g y (u (g⁻¹ • y))) → ∀ y, P' v y = Φ g y (P' u (g⁻¹ • y)))
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hF₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ W₂ F₂)
    {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯}
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) {k₂ : ℕ}
    (hk₂ : m₂ + m₂ = k₂ + 1)
    (hQ'H : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯),
      (∀ y, v y = Ψ₂ h y (u (h⁻¹ • y))) → ∀ y, Q' v y = Φ₂ h y (Q' u (h⁻¹ • y))) :
    ∃ (T₁ : Φ.lpSectionRepresentation hμG 2 →ⁱL Ψ.lpSectionRepresentation hμG 2)
      (T₂ : Φ₂.lpSectionRepresentation hνH 2 →ⁱL Ψ₂.lpSectionRepresentation hνH 2),
      (∀ f, ∃ hf : (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he ψ t ρ hρ b hψ hρψ
          (LinearMap.id + P' ∘ₗ P) (add_nonneg hm hm)).negPow
            (hPe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm) hE hF
              hP hPP' hk)
            (hPe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp (add_nonneg hm hm)
              hE hF hP hPP' hk) 2⁻¹ f ∈
          (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
            hm).domain,
        T₁ f = sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P hm
          ⟨_, hf⟩) ∧
      (∀ f, ∃ hf : (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂ ψ₂ t₂ ρ₂
          hρ₂ b₂ hψ₂ hρψ₂ (LinearMap.id + Q' ∘ₗ Q) (add_nonneg hm₂ hm₂)).negPow
            (hQe.isSelfAdjoint_sectionChartSobolevRealization_id_add_comp (add_nonneg hm₂ hm₂) hE₂
              hF₂ hQ hQQ' hk₂)
            (hQe.hasCompactResolvent_sectionChartSobolevRealization_id_add_comp (add_nonneg hm₂ hm₂)
              hE₂ hF₂ hQ hQQ' hk₂) 2⁻¹ f ∈
          (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂
            hχφ₂ Q hm₂).domain,
        T₂ f = sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂'
          hφ₂ hχφ₂ Q hm₂ ⟨_, hf⟩) ∧
      ∃ hD : (T₁.lpSectionExternalProductBlock hμG hνH T₂).toContinuousLinearMap.IsFredholm,
        (T₁.lpSectionExternalProductBlock hμG hνH T₂).equivariantIndex hD
            (ContRepresentation.continuous_withLpProd_apply
              (IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG
                hνH Φ Φ₂ hcE hcE₂)
              (IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG
                hνH Ψ Ψ₂ hcF hcF₂))
            (ContRepresentation.continuous_withLpProd_apply
              (IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG
                hνH Ψ Φ₂ hcF hcE₂)
              (IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG
                hνH Φ Ψ₂ hcE hcF₂)) =
          contRepRingExternalTensor ℂ G H
            (sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm
              Φ Ψ hμG hP hPe hΦ hPG hcE hcF)
            (sectionChartSobolevEquivariantIndex hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂
              b₂' hφ₂ hχφ₂ hm₂ Φ₂ Ψ₂ hνH hQ hQe hΦ₂ hQH hcE₂ hcF₂) := by
  obtain ⟨T₁, hT₁, -, hF₁, hi₁⟩ := hPe.exists_equivariantIndex_comp_negPow_id_add_comp_eq
      (he := he) (ψ := ψ) (t := t) (ρ := ρ) (hρ := hρ) (b := b) (hψ := hψ) (hρψ := hρψ)
      (he' := he') (φ := φ) (t' := t') (χ := χ) (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ)
      (hm := hm) (hμ := hμ) hP hΦ hPG hcE hcF hE hF hPP' hk hP'G
  obtain ⟨T₂, hT₂, -, hF₂, hi₂⟩ := hQe.exists_equivariantIndex_comp_negPow_id_add_comp_eq
      (he := he₂) (ψ := ψ₂) (t := t₂) (ρ := ρ₂) (hρ := hρ₂) (b := b₂) (hψ := hψ₂)
      (hρψ := hρψ₂) (he' := he₂') (φ := φ₂) (t' := t₂') (χ := χ₂) (hχ := hχ₂) (b' := b₂')
      (hφ := hφ₂) (hχφ := hχφ₂) (hm := hm₂) (hμ := hν) hQ hΦ₂ hQH hcE₂ hcF₂ hE₂ hF₂ hQQ' hk₂ hQ'H
  refine ⟨T₁, T₂, hT₁, hT₂,
    ContIntertwiningMap.isFredholm_lpSectionExternalProductBlock hμG hνH hF₁ hF₂, ?_⟩
  rw [ContIntertwiningMap.equivariantIndex_lpSectionExternalProductBlock hμG hνH hF₁ hF₂ hcE hcF
    hcE₂ hcF₂, hi₁, hi₂]

end TauCeti
