/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.GradedTensorSum
public import TauCeti.MeasureTheory.Function.LpSection.Action.GradedTensorSum
public import TauCeti.RepresentationTheory.Continuous.EquivariantIndex.GradedTensorSum

/-!
# The equivariant index of `D_P ⊗ 1 + Γ ⊗ D_Q` for two equivariant elliptic operators

Let a group `G` act on a compact manifold `M`, preserving a measure `μ` with a smooth positive
density, and on Hermitian bundles `E` and `F` over `M` by fibrewise linear isometries, with
strongly continuous representations on `L²(E, μ)` and `L²(F, μ)`. Let `P : Γ(E) → Γ(F)` be a
`G`-equivariant elliptic classical pseudodifferential operator of order `m > 0` with an elliptic
classical formal adjoint `P'`, and let `H`, `N`, `ν`, `E₂`, `F₂` and `Q : Γ(E₂) → Γ(F₂)` of order
`m₂ > 0`, with formal adjoint `Q'`, be data of the same kind. The equivariant indices
`ind_G P = [ker P] - [coker P]` and `ind_H Q` are virtual representations of `G` and `H`
(`TauCeti.sectionChartSobolevEquivariantIndex`).

The Hermitian dilations `D_P = [[0, P'], [P, 0]]` and `D_Q = [[0, Q'], [Q, 0]]` of the `L²`
realizations of `P` and `Q`, graded by `Γ = 1 ⊕ -1`, combine into the self-adjoint operator

`D = D_P ⊗ 1 + Γ ⊗ D_Q`

on `(L²(E) ⊕ L²(F)) ⊗̂ (L²(E₂) ⊕ L²(F₂))` (`HilbertBasis.gradedTensorSum`), whose even-to-odd block
`D⁺` for the total grading `Γ ⊗ Γ` has index `ind P · ind Q`
(`TauCeti.IsSectionClassicalElliptic.index_evenToOddPart_gradedTensorSum_hermitianDilation`). This
file refines that product formula to the representation ring of `G × H`, acting on the tensor
product by the external tensor product of the `L²` representations. The operator `D` is Fredholm
on its graph space
(`TauCeti.IsSectionClassicalElliptic.isFredholm_graphSnd_gradedTensorSum_hermitianDilation`), so
`D⁺` is a Fredholm intertwining map, and its equivariant index
(`LinearPMap.evenToOddEquivariantIndex`) is

`ind_{G × H} D⁺ = ind_G P ⊠ ind_H Q`

(`TauCeti.IsSectionClassicalElliptic.evenToOddEquivariantIndex_gradedTensorSum_hermitianDilation`).
This is the multiplicativity of the equivariant index of Atiyah and Singer, §9, for the unbounded
product of two equivariant elliptic operators. It is the abstract formula
`HilbertBasis.equivariantIndex_evenToOddIntertwiningMap_gradedTensorSum_of_hermitianDilation`
applied to the realizations of `P` and `Q`, which are closed, densely defined, equivariant
(`TauCeti.IsSectionClassicalElliptic.isEquivariant_sectionChartSobolevRealization`) and Fredholm
on their graph spaces. Their Hermitian dilations have compact resolvent, so finite-dimensional
kernels, and `D` has compact resolvent, so closed range. The equivariant index of the realization
of `P` on its graph space is `ind_G P` (`TauCeti.sectionChartSobolevEquivariantIndex_def`).

The bounded counterpart, for the external product block of the order-zero normalizations
`P (1 + P' P)^{-1/2}` and `Q (1 + Q' Q)^{-1/2}`, is
`TauCeti.IsSectionClassicalElliptic.exists_equivariantIndex_lpSectionExternalProductBlock_eq`.

The even-to-odd block of `D`, read on the `L²` sections over `M × N` of the even bundles
`E ⊠ E₂ ⊕ F ⊠ F₂` and the odd bundles `F ⊠ E₂ ⊕ E ⊠ F₂`, is the external product block
`K = [[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]` (`HilbertBasis.lpSectionExternalProductBlock`). It
commutes with the representations of `G × H` on these sections
(`HilbertBasis.isEquivariant_lpSectionExternalProductBlock`), is Fredholm on its graph space
(`HilbertBasis.isFredholm_graphSnd_lpSectionExternalProductBlock`), and has the same equivariant
index
(`TauCeti.IsSectionClassicalElliptic.equivariantIndex_graphSndIntertwiningMap_lpSectionExternalProductBlock`):
`ind_{G × H} K = ind_G P ⊠ ind_H Q`. These are the representations on which the equivariant index
of a classical operator between the even and odd bundles is taken.

## Main results

* `TauCeti.IsSectionClassicalElliptic.evenToOddEquivariantIndex_gradedTensorSum_hermitianDilation`:
  `ind_{G × H} D⁺ = ind_G P ⊠ ind_H Q`.
*
  `TauCeti.IsSectionClassicalElliptic.equivariantIndex_graphSndIntertwiningMap_lpSectionExternalProductBlock`:
  `ind_{G × H} K = ind_G P ⊠ ind_H Q` for the external product block on `L²` sections.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the product `D_P ⊗ 1 + Γ ⊗ D_Q` of a `G`-equivariant and an `H`-equivariant elliptic
  operator and the multiplicativity of its index in `R(G × H)`).
-/

public section

noncomputable section

open Bundle MeasureTheory UniformSpace
open scoped ContDiff Manifold Distributions InnerProductSpace TensorProduct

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
  {m : ℝ} {hm : 0 ≤ m}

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
  {m₂ : ℝ} {hm₂ : 0 ≤ m₂}

-- Hilbert bases `v` and `w` of eigenvectors of the Hermitian dilations `D_P` and `D_Q`, with real
-- eigenvalues `λ` and `μ`.
variable {ιv ιw : Type*}
  {v : HilbertBasis ιv ℂ (WithLp 2 (LpSection ℂ V E 2 μ × LpSection ℂ W F 2 μ))} {lam : ιv → ℝ}
  (hv : ∀ i, ∃ hi : v i ∈ (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ
      b' hφ hχφ P hm).hermitianDilation.domain,
    (sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm).hermitianDilation ⟨v i, hi⟩ = (lam i : ℂ) • v i)
  {w : HilbertBasis ιw ℂ (WithLp 2 (LpSection ℂ V₂ E₂ 2 ν × LpSection ℂ W₂ F₂ 2 ν))}
  {mu : ιw → ℝ}
  (hw : ∀ j, ∃ hj : w j ∈ (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂'
      φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂).hermitianDilation.domain,
    (sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂
      hχφ₂ Q hm₂).hermitianDilation ⟨w j, hj⟩ = (mu j : ℂ) • w j)

include hv hw

-- A group `G` acting on `M`, `E` and `F`, and a group `H` acting on `N`, `E₂` and `F₂`, preserving
-- the measures, with strongly continuous representations on the `L²` sections.
variable {G H : Type*} [Group G] [MulAction G M] [TopologicalSpace G] [Group H] [MulAction H N]
  [TopologicalSpace H] {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  {hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ} {Φ₂ : IsometricBundleAction ℂ V₂ E₂ H}
  {Ψ₂ : IsometricBundleAction ℂ W₂ F₂ H} {hνH : ∀ h : H, MeasurePreserving (h • ·) ν ν}
  (hcE : ∀ f, Continuous fun g ↦ Φ.lpSectionRepresentation hμG 2 g f)
  (hcF : ∀ f, Continuous fun g ↦ Ψ.lpSectionRepresentation hμG 2 g f)
  (hcE₂ : ∀ f, Continuous fun h ↦ Φ₂.lpSectionRepresentation hνH 2 h f)
  (hcF₂ : ∀ f, Continuous fun h ↦ Ψ₂.lpSectionRepresentation hνH 2 h f)

include hcE hcF hcE₂ hcF₂

/-- **The equivariant index of `D_P ⊗ 1 + Γ ⊗ D_Q` is multiplicative.** Let `E` and `E₂` carry
smooth Hermitian metrics. Let `P : Γ(E) → Γ(F)` be a `G`-equivariant elliptic classical
pseudodifferential operator of order `m > 0` with an elliptic classical formal adjoint `P'`, and
`Q : Γ(E₂) → Γ(F₂)` an `H`-equivariant one of order `m₂ > 0` with an elliptic classical formal
adjoint `Q'`, for actions by fibrewise isometries preserving the measures, with strongly
continuous representations on the `L²` sections. The graded tensor sum `D = D_P ⊗ 1 + Γ ⊗ D_Q` of
the Hermitian dilations of their realizations commutes with the external tensor product of these
representations, and the even-to-odd block `D⁺` of `D` for the total grading `Γ ⊗ Γ₂` has
equivariant index (`LinearPMap.evenToOddEquivariantIndex`)

`ind_{G × H} D⁺ = ind_G P ⊠ ind_H Q`

in the representation ring of `G × H`. -/
theorem IsSectionClassicalElliptic.evenToOddEquivariantIndex_gradedTensorSum_hermitianDilation
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm₀ : 0 < m)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) (hm₂₀ : 0 < m₂)
    (hΦ₂ : ∀ (h : H) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯, ∀ y, v y = Φ₂ h y (u (h⁻¹ • y)))
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      (∀ y, v y = Φ₂ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₂ h y (Q u (h⁻¹ • y))) :
    LinearPMap.evenToOddEquivariantIndex
        (fun _ _ ↦ HilbertBasis.mapLCompletion_mem_graph_gradedTensorSum_of_hermitianDilation
          (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
            hχφ P hm)
          (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂'
            χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hv hw)
        (HilbertBasis.isEquivariant_gradedTensorSum_of_hermitianDilation
          (hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
            hχφ hm hP)
          (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
            hχφ P hm)
          (hQe.isClosed_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂'
            χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ)
          (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂'
            χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂) hv hw
          (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
            hφ hχφ hm Φ Ψ hμG hP hΦ hPG)
          (hQe.isEquivariant_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
            t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ Φ₂ Ψ₂ hνH hQ hΦ₂ hQH)
          (Φ.isUnitary_lpSectionRepresentation hμG) (Ψ.isUnitary_lpSectionRepresentation hμG)
          (Φ₂.isUnitary_lpSectionRepresentation hνH) (Ψ₂.isUnitary_lpSectionRepresentation hνH))
        (ContRepresentation.commute_mapLCompletion_withLpProdMap_id_neg_externalTensorCompletion
          (Φ.lpSectionRepresentation hμG 2) (Ψ.lpSectionRepresentation hμG 2)
          (Φ₂.lpSectionRepresentation hνH 2) (Ψ₂.lpSectionRepresentation hνH 2))
        (ContinuousLinearMap.involutive_of_mul_self_eq_one
          (TensorProduct.mapLCompletion_mul_self_eq_one
            ContinuousLinearMap.withLpProdMap_id_neg_mul_self
            ContinuousLinearMap.withLpProdMap_id_neg_mul_self))
        (hPe.isFredholm_graphSnd_gradedTensorSum_hermitianDilation hv hw hE hP hP' hP'e hPP' hm₀ hE₂
          hQ hQe hQ' hQ'e hQQ' hm₂₀)
        (ContRepresentation.continuous_externalTensorCompletion_withLpProd_apply hcE hcF hcE₂ hcF₂
          (Φ.isUnitary_lpSectionRepresentation hμG) (Ψ.isUnitary_lpSectionRepresentation hμG)
          (Φ₂.isUnitary_lpSectionRepresentation hνH) (Ψ₂.isUnitary_lpSectionRepresentation hνH)) =
      contRepRingExternalTensor ℂ G H
        (sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ hPG hcE hcF)
        (sectionChartSobolevEquivariantIndex hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂'
          hφ₂ hχφ₂ hm₂ Φ₂ Ψ₂ hνH hQ hQe hΦ₂ hQH hcE₂ hcF₂) := by
  have hPc := hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ hm hP
  have hQc := hQe.isClosed_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
    t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ
  have hPd := dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b'
    hφ hχφ P hm
  have hQd := dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂
    t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ Q hm₂
  have hPG' := hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
    hχ b' hφ hχφ hm Φ Ψ hμG hP hΦ hPG
  have hQH' := hQe.isEquivariant_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂'
    φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ Φ₂ Ψ₂ hνH hQ hΦ₂ hQH
  -- The Hermitian dilations have compact resolvent, so finite-dimensional kernels.
  have := (hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ
    hρψ he' φ t' χ hχ b' hφ hχφ hE hP hPe hP' hP'e hPP' hm₀).finiteDimensional_ker
  have := (hasCompactResolvent_hermitianDilation_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂
    b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hE₂ hQ hQe hQ' hQ'e hQQ' hm₂₀).finiteDimensional_ker
  -- The realizations are Fredholm on their graph spaces.
  have hFP : (LinearPMap.graphSndIntertwiningMap hPG').toContinuousLinearMap.IsFredholm := by
    rw [LinearPMap.toContinuousLinearMap_graphSndIntertwiningMap]
    exact hPe.isFredholm_graphSnd_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ
      hχ b' hφ hχφ hm hP
  have hFQ : (LinearPMap.graphSndIntertwiningMap hQH').toContinuousLinearMap.IsFredholm := by
    rw [LinearPMap.toContinuousLinearMap_graphSndIntertwiningMap]
    exact hQe.isFredholm_graphSnd_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂
      he₂' φ₂ t₂' χ₂ hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ
  rw [LinearPMap.evenToOddEquivariantIndex_def,
    sectionChartSobolevEquivariantIndex_def hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
      hμG hP hPe hΦ hPG hcE hcF hPG' hFP,
    sectionChartSobolevEquivariantIndex_def hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂'
      hφ₂ hχφ₂ hm₂ Φ₂ Ψ₂ hνH hQ hQe hΦ₂ hQH hcE₂ hcF₂ hQH' hFQ]
  -- The Fredholm property of `D⁺`, left to unification, is the one in the goal.
  exact HilbertBasis.equivariantIndex_evenToOddIntertwiningMap_gradedTensorSum_of_hermitianDilation
    hPc hPd hQc hQd hv hw hPG' hQH' (Φ.isUnitary_lpSectionRepresentation hμG)
    (Ψ.isUnitary_lpSectionRepresentation hμG) (Φ₂.isUnitary_lpSectionRepresentation hνH)
    (Ψ₂.isUnitary_lpSectionRepresentation hνH)
    (hPe.hasCompactResolvent_gradedTensorSum_hermitianDilation hv hw hE hP hP' hP'e hPP' hm₀ hE₂ hQ
      hQe hQ' hQ'e hQQ' hm₂₀).isClosed_range _ hFP hFQ hcE hcF hcE₂ hcF₂

section ExternalProductBlock

open scoped TauCeti.IndependentProd

/-- **The equivariant index of the external product block of `P` and `Q` on `L²` sections.** In
the setting of
`TauCeti.IsSectionClassicalElliptic.evenToOddEquivariantIndex_gradedTensorSum_hermitianDilation`,
the even-to-odd block of `D = D_P ⊗ 1 + Γ ⊗ D_Q`, read on the `L²` sections of the external tensor
products over `M × N`, is the operator

`K = [[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]] : L²(E ⊠ E₂) ⊕ L²(F ⊠ F₂) → L²(F ⊠ E₂) ⊕ L²(E ⊠ F₂)`

(`HilbertBasis.lpSectionExternalProductBlock`). Given that it commutes with the actions of `G × H`
on these sections (the hypothesis `hK`, proved by
`HilbertBasis.isEquivariant_lpSectionExternalProductBlock`) and is Fredholm on its graph space (the
hypothesis `hKF`, proved by `HilbertBasis.isFredholm_graphSnd_lpSectionExternalProductBlock` from
`TauCeti.IsSectionClassicalElliptic.isFredholm_graphSnd_gradedTensorSum_hermitianDilation`), its
equivariant index as an intertwining map on its graph space, which does not depend on these proofs,
is the external product of the equivariant indices of `P` and `Q`:

`ind_{G × H} K = ind_G P ⊠ ind_H Q`.

These are the representations of `G × H` on the `L²` sections of the even and odd bundles over
`M × N` on which the equivariant index of a classical operator between these bundles is taken. -/
theorem
  IsSectionClassicalElliptic.equivariantIndex_graphSndIntertwiningMap_lpSectionExternalProductBlock
    [∀ x, FiniteDimensional ℂ (E x)] [∀ x, FiniteDimensional ℂ (F x)]
    [∀ y, FiniteDimensional ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)]
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hP' : P' ∈ sectionClassicalPseudodifferentialOperators m)
    (hP'e : IsSectionClassicalElliptic m P')
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ) (hm₀ : 0 < m)
    (hΦ : ∀ (g : G) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯, ∀ y, v y = Φ g y (u (g⁻¹ • y)))
    (hPG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
      (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, P v y = Ψ g y (P u (g⁻¹ • y)))
    (hE₂ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₂ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQ' : Q' ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQ'e : IsSectionClassicalElliptic m₂ Q')
    (hQQ' : ∀ u v, ∫ x, ⟪Q u x, v x⟫_ℂ ∂ν = ∫ x, ⟪u x, Q' v x⟫_ℂ ∂ν) (hm₂₀ : 0 < m₂)
    (hΦ₂ : ∀ (h : H) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      ∃ v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯, ∀ y, v y = Φ₂ h y (u (h⁻¹ • y)))
    (hQH : ∀ (h : H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
      (∀ y, v y = Φ₂ h y (u (h⁻¹ • y))) → ∀ y, Q v y = Ψ₂ h y (Q u (h⁻¹ • y)))
    (hK : (v.lpSectionExternalProductBlock w lam mu).IsEquivariant
      (((Φ.externalTensor Φ₂).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμG hνH) 2).withLpProd 2
        ((Ψ.externalTensor Ψ₂).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμG hνH) 2))
      (((Ψ.externalTensor Φ₂).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμG hνH) 2).withLpProd 2
        ((Φ.externalTensor Ψ₂).lpSectionRepresentation
          (IndependentProd.measurePreserving_smul hμG hνH) 2)))
    (hKF : (LinearPMap.graphSndIntertwiningMap hK).toContinuousLinearMap.IsFredholm) :
    (LinearPMap.graphSndIntertwiningMap hK).equivariantIndex hKF
        (LinearPMap.continuous_graphSpaceRepresentation_apply hK
          (ContRepresentation.continuous_withLpProd_apply
            (IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH
              Φ Φ₂ hcE hcE₂)
            (IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH
              Ψ Ψ₂ hcF hcF₂))
          (ContRepresentation.continuous_withLpProd_apply
            (IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH
              Ψ Φ₂ hcF hcE₂)
            (IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH
              Φ Ψ₂ hcE hcF₂)))
        (ContRepresentation.continuous_withLpProd_apply
          (IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH
            Ψ Φ₂ hcF hcE₂)
          (IsometricBundleAction.continuous_lpSectionRepresentation_externalTensor_apply hμG hνH
            Φ Ψ₂ hcE hcF₂)) =
      contRepRingExternalTensor ℂ G H
        (sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm Φ Ψ
          hμG hP hPe hΦ hPG hcE hcF)
        (sectionChartSobolevEquivariantIndex hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂ b₂'
          hφ₂ hχφ₂ hm₂ Φ₂ Ψ₂ hνH hQ hQe hΦ₂ hQH hcE₂ hcF₂) :=
  (HilbertBasis.equivariantIndex_graphSndIntertwiningMap_lpSectionExternalProductBlock
    (hPe.isClosed_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ hm
      hP)
    (dense_domain_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ hχφ P
      hm)
    (hQe.isClosed_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
      hχ₂ b₂' hφ₂ hχφ₂ hm₂ hQ)
    (dense_domain_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂ hχ₂
      b₂' hφ₂ hχφ₂ Q hm₂) hv hw
    (hPe.isEquivariant_sectionChartSobolevRealization hμ he ψ t ρ hρ b hψ hρψ he' φ t' χ hχ b' hφ
      hχφ hm Φ Ψ hμG hP hΦ hPG)
    (hQe.isEquivariant_sectionChartSobolevRealization hν he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ₂ hρψ₂ he₂' φ₂ t₂' χ₂
      hχ₂ b₂' hφ₂ hχφ₂ hm₂ Φ₂ Ψ₂ hνH hQ hΦ₂ hQH)
    (hPe.isFredholm_graphSnd_gradedTensorSum_hermitianDilation hv hw hE hP hP' hP'e hPP' hm₀ hE₂ hQ
      hQe hQ' hQ'e hQQ' hm₂₀) hcE hcF hcE₂ hcF₂ hK hKF).trans
    (hPe.evenToOddEquivariantIndex_gradedTensorSum_hermitianDilation hv hw hcE hcF hcE₂ hcF₂ hE hP
      hP' hP'e hPP' hm₀ hΦ hPG hE₂ hQ hQe hQ' hQ'e hQQ' hm₂₀ hΦ₂ hQH)

end ExternalProductBlock

end TauCeti
