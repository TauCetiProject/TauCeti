/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.RealOrder
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.Multiplicative
import TauCeti.Analysis.Pseudodifferential.Manifold.PrincipalSymbol.InvariantWeight
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.DimensionZero
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.Equivariant
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Invariant
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
import TauCeti.LinearAlgebra.LinearMap.Segment

/-!
# Multiplicativity of the equivariant index for elliptic operators of any real orders

Let compact Lie groups `G` and `H` act smoothly on compact manifolds `M₁` and `M₂`, and on Hermitian
bundles `E₀`, `E₁` over `M₁` and `F₀`, `F₁` over `M₂` with smooth metrics. Let `P : Γ(E₀) → Γ(E₁)`
and `Q : Γ(F₀) → Γ(F₁)` be equivariant elliptic classical pseudodifferential operators of real
orders `m₁` and `m₂`, and let `R` be an equivariant elliptic operator of real order `m` on `M₁ × M₂`
with the principal symbol of the external product of `P` and `Q`, up to positive factors. This file
proves

`ind_{G × H} R = ind_G P ⊠ ind_H Q`

in the representation ring of `G × H`
(`TauCeti.IsSectionClassicalElliptic.sectionEquivariantIndex_eq_contRepRingExternalTensor`), for the
equivariant index `TauCeti.sectionEquivariantIndex`. The orders `m₁`, `m₂` and `m` are arbitrary
real numbers, possibly negative, and no invariant measures, charts or frames enter the statement.
The groups may be trivial, and then this is the multiplicativity of the index.

## The argument

Each of `P`, `Q` and `R` is brought to order `1` by composition with an invertible equivariant
operator, which keeps the equivariant index and multiplies the principal symbol by a positive
function (`IsSectionClassicalElliptic.exists_symbol_eq_smul_and_sectionEquivariantIndex_eq`). The
positive factor of `R` is absorbed in `w`, and the rescaled symbols `a` and `b` of `P` and `Q` are
joined to the symbols of the new operators `P₁` and `Q₁` by straight-line homotopies through
bijective maps. Invariant measures on `M₁` and `M₂` with smooth positive densities exist since `G`
and `H` are compact, and for operators of order `1` the equivariant index is the equivariant index
in `L²` formed with them and with chart and frame data. With invariant smooth homogeneous weights in
the cutoffs, the external product of the symbols of `P₁` and `Q₁` is the principal symbol of an
equivariant elliptic operator `R'` of order `1`
(`TauCeti.exists_sectionClassicalPrincipalSymbol_eq_and_apply_eq_hermitianSum_externalTensor`), and
`ind R' = ind P₁ ⊠ ind Q₁`
(`sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor` in the namespace
`TauCeti.IsSectionClassicalElliptic`). Since the equivariant index of an operator whose principal
symbol is a positive multiple of an external product is invariant under homotopies of the factors
through bijective maps
(`TauCeti.sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol_adjoint`),
`R` brought to order `1` has the equivariant index of `R'`.

The comparison of `R` with `R'` needs `M₁ × M₂` to have positive dimension. In dimension `0` the
equivariant index depends only on the bundles, and the formula holds for every equivariant `R`; see
the file `DimensionZero.lean` in the parent directory.

## Main results

* `TauCeti.IsSectionClassicalElliptic.sectionEquivariantIndex_eq_contRepRingExternalTensor`: the
  equivariant index of the external product is the external tensor product of the equivariant
  indices, for all real orders.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9, pp. 526–530 (the multiplicative property of the index, for the external product of
  elliptic operators of any orders, and the reduction of the factors to order one).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace TensorProduct TauCeti.IndependentProd

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace
  contMDiffSMul_prodEuclideanChartedSpace

section NonnegOrder

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

variable [CompactSpace M]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G] [IsTopologicalGroup G] [CompactSpace G] [MulAction G M]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] [ContinuousFiberNorm V E] [ContinuousFiberNorm W F]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- For an invariant measure `μ` and an equivariant elliptic operator `P` of order `k ≥ 0`, a
statement `p` holds if it follows from the equality of the equivariant index of `P` with that of its
realization in `L²`, formed with some chart and frame data. -/
private theorem of_sectionChartSobolevEquivariantIndex_eq_sectionEquivariantIndex {p : Prop} {k : ℝ}
    (hk : 0 ≤ k)
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators k) (hPe : IsSectionClassicalElliptic k P)
    (hPG : hΦ.sectionRepresentation.IsIntertwiningMap hΨ.sectionRepresentation P)
    (h : ∀ {N : ℕ} {c : Fin N → M}
      {ψ : ∀ i, 𝓓(⟨(chartAt (CoordinateSpace n) (c i)).target,
        (chartAt (CoordinateSpace n) (c i)).open_target⟩, ℝ)}
      {ρ : Fin N → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
      {hψ : ∀ x, ∑ i, (chartAt (CoordinateSpace n) (c i)).cutoffPullback
        (IsManifold.chart_mem_maximalAtlas (c i)) (ψ i) 1 x = 1}
      {hρ : ∀ i, tsupport (ρ i) ⊆ (trivializationAt V E (c i)).baseSet}
      {hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((chartAt (CoordinateSpace n) (c i)).symm y) = 1}
      {N' : ℕ} {c' : Fin N' → M}
      {φ : ∀ j, 𝓓(⟨(chartAt (CoordinateSpace n) (c' j)).target,
        (chartAt (CoordinateSpace n) (c' j)).open_target⟩, ℝ)}
      {χ : Fin N' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
      {hφ : ∀ x, ∑ j, (chartAt (CoordinateSpace n) (c' j)).cutoffPullback
        (IsManifold.chart_mem_maximalAtlas (c' j)) (φ j) 1 x = 1}
      {hχ : ∀ j, tsupport (χ j) ⊆ (trivializationAt W F (c' j)).baseSet}
      {hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((chartAt (CoordinateSpace n) (c' j)).symm y) = 1},
      sectionChartSobolevEquivariantIndex hμ (fun i ↦ IsManifold.chart_mem_maximalAtlas (c i)) ψ
          (fun i ↦ trivializationAt V E (c i)) ρ hρ (Module.finBasis ℂ V) hψ hρψ
          (fun j ↦ IsManifold.chart_mem_maximalAtlas (c' j)) φ
          (fun j ↦ trivializationAt W F (c' j)) χ hχ (Module.finBasis ℂ W) hφ hχφ hk Φ Ψ hμG hP
          hPe hΦ.exists_contMDiffSection_apply_eq
          ((hΦ.isIntertwiningMap_sectionRepresentation_iff hΨ).1 hPG)
          (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) =
        sectionEquivariantIndex hΦ hΨ k P → p) : p := by
  obtain ⟨_, _, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  obtain ⟨_, _, φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  exact h (sectionChartSobolevEquivariantIndex_eq_sectionEquivariantIndex hμ _ ψ _ ρ hρ _ hψ hρψ _ φ
    _ χ hχ _ hφ hχφ hk hμG hΦ hΨ hP hPe _)

end NonnegOrder

section Homotopy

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
    [NeZero (n₁ + n₂)]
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
`R` of order `1` has `ind R = ind P ⊠ ind Q` in `L²` if its principal symbol is a positive multiple
of the cut-off external product of families `a` and `b` which the straight-line homotopies join to
`σ(P)` and `σ(Q)` through bijective maps at nonzero covectors. -/
private theorem sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_bijective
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
    (hR : R ∈ sectionClassicalPseudodifferentialOperators 1)
    (hRe : IsSectionClassicalElliptic 1 R)
    (hRG : ∀ (g : G × H) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n₁ + n₂));
        ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
        HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯),
      (∀ p, v p = (Φ₀.externalTensor Ψ₀).hermitianSum (Φ₁.externalTensor Ψ₁) g p (u (g⁻¹ • p))) →
      ∀ p, R v p = (Φ₁.externalTensor Ψ₀).hermitianSum (Φ₀.externalTensor Ψ₁) g p (R u (g⁻¹ • p)))
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol 1 R p ζ =
      (w p ζ : ℂ) • ((HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap)) :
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
  rcases eq_or_ne (n₁ + n₂) 0 with hn | hn
  · exact hPe.sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_dim_eq_zero hn
      zero_le_one zero_le_one zero_le_one _ _ _ _ hP _ hPG hQ hQe _ hQH hR hRe _ hRG
  have : NeZero (n₁ + n₂) := ⟨hn⟩
  -- The external product `R'` of `P` and `Q`, of order `1`.
  obtain ⟨q₁', q₂', R', hR', hR'e, hR'G, hq₁', hq₂', hq₁'pos, hq₂'pos, hq₁'G, hq₂'G, hR'A⟩ :=
    hPe.exists_invariant_and_sectionClassicalPrincipalSymbol_eq_externalProduct hΦ₀ hΦ₁ hΨ₀ hΨ₁
      hE₀ hE₁ hF₀ hF₁ hPG hQe hQH χ
  -- `R` and `R'` are joined by a homotopy, since the factors of their symbols are.
  exact (sectionChartSobolevEquivariantIndex_eq_of_sectionExternalProductCotangentSymbol_adjoint
    (hμ := hμ.prod hν) (hμG := IndependentProd.measurePreserving_smul hμG hνH) χ χ hq₁0 hq₂0 hq₁pos
    hq₂pos (fun x ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₁').1 x))
    (fun y ↦ Complex.ofReal_eq_zero.1 ((mem_homogeneousCotangentSymbols_iff.1 hq₂').1 y))
    hq₁'pos hq₂'pos ha hb hw (s₁ := fun _ _ ↦ 1) (fun _ _ _ ↦ one_pos) zero_le_one hR hRe hR' hR'e
    hRA (fun p ζ hζ ↦ by rw [hR'A p ζ hζ, Complex.ofReal_one, one_smul]) _ hRG hR'G _ _).trans <|
    hPe.sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor hΦ₀ hΦ₁ hΨ₀ hΨ₁ hE₀ hE₁
      hF₀ hF₁ hP hPG hQ hQe hQH χ one_pos hq₁' hq₂' hq₁'pos hq₂'pos hq₁'G hq₂'G hR' hR'e hR'G hR'A

end IsSectionClassicalElliptic

end Homotopy

variable {n₁ n₂ : ℕ} {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace (CoordinateSpace n₁) M₁]
  [T2Space M₁] [IsManifold 𝓘(ℝ, CoordinateSpace n₁) ∞ M₁] [CompactSpace M₁]
  [TopologicalSpace M₂] [ChartedSpace (CoordinateSpace n₂) M₂]
  [T2Space M₂] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ M₂] [CompactSpace M₂]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M₁ → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n₁)]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M₁ → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n₁)]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : M₂ → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle W₀ F₀]
  [VectorBundle ℝ W₀ F₀] [VectorBundle ℂ W₀ F₀]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n₂)]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : M₂ → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle W₁ F₁]
  [VectorBundle ℝ W₁ F₁] [VectorBundle ℂ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n₂)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₁); V₁, E₁⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₁, F₁⟯}

-- The real smooth structures of the orthogonal sums are hypotheses, as in the theorem for orders
-- `≥ 0` applied below.
variable
  [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))
    𝓘(ℝ, CoordinateSpace (n₁ + n₂))]

-- The groups `G` and `H` and their isometric actions on the bundles.
variable {G : Type*} [Group G] [TopologicalSpace G] [MulAction G M₁]
  {H : Type*} [Group H] [TopologicalSpace H] [MulAction H M₂]
  {Φ₀ : IsometricBundleAction ℂ V₀ E₀ G} {Φ₁ : IsometricBundleAction ℂ V₁ E₁ G}
  {Ψ₀ : IsometricBundleAction ℂ W₀ F₀ H} {Ψ₁ : IsometricBundleAction ℂ W₁ F₁ H}

-- `G` and `H` are compact Lie groups acting smoothly on `M₁` and `M₂`.
variable {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [IsTopologicalGroup G] [ChartedSpace HG G] [LieGroup IG ∞ G] [CompactSpace G]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n₁) ∞ G M₁]
  {EH : Type*} [NormedAddCommGroup EH] [NormedSpace ℝ EH]
  {HH : Type*} [TopologicalSpace HH] {IH : ModelWithCorners ℝ EH HH} [IH.Boundaryless]
  [IsTopologicalGroup H] [ChartedSpace HH H] [LieGroup IH ∞ H] [CompactSpace H]
  [ContMDiffSMul IH 𝓘(ℝ, CoordinateSpace n₂) ∞ H M₂]

namespace IsSectionClassicalElliptic

-- Elaboration over the bundles on `M₁ × M₂` is expensive, so the proof is split into the following
-- lemmas to keep each declaration within the default heartbeat limit.

section Measure

variable [SecondCountableTopology M₁] [MeasurableSpace M₁] [BorelSpace M₁] {μ : Measure M₁}
  [IsFiniteMeasure μ] [SecondCountableTopology M₂] [MeasurableSpace M₂] [BorelSpace M₂]
  {ν : Measure M₂} [IsFiniteMeasure ν] [ContinuousFiberNorm V₀ E₀] [ContinuousFiberNorm V₁ E₁]
  [ContinuousFiberNorm W₀ F₀] [ContinuousFiberNorm W₁ F₁] [T2Space G] [T2Space H]
  [FiniteDimensional ℝ EG] [FiniteDimensional ℝ EH]

/-- `sectionEquivariantIndex_eq_contRepRingExternalTensor_of_order_one` for given invariant
measures `μ` and `ν` with smooth positive densities. -/
private theorem sectionEquivariantIndex_eq_contRepRingExternalTensor_of_order_one_of_measure
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n₁) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n₂) ν)
    (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ) (hνH : ∀ h : H, MeasurePreserving (h • ·) ν ν)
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
    (hPG : hΦ₀.sectionRepresentation.IsIntertwiningMap hΦ₁.sectionRepresentation P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQe : IsSectionClassicalElliptic 1 Q)
    (hQH : hΨ₀.sectionRepresentation.IsIntertwiningMap hΨ₁.sectionRepresentation Q)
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
    (hR : R ∈ sectionClassicalPseudodifferentialOperators 1)
    (hRe : IsSectionClassicalElliptic 1 R)
    (hRG : (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁).sectionRepresentation.IsIntertwiningMap
      (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁).sectionRepresentation R)
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol 1 R p ζ =
      (w p ζ : ℂ) • ((HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap)) :
    sectionEquivariantIndex (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁)
        (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁) 1 R =
      contRepRingExternalTensor ℂ G H (sectionEquivariantIndex hΦ₀ hΦ₁ 1 P)
        (sectionEquivariantIndex hΨ₀ hΨ₁ 1 Q) := by
  -- The three equivariant indices are those in `L²`, for some chart and frame data.
  refine of_sectionChartSobolevEquivariantIndex_eq_sectionEquivariantIndex zero_le_one hμ hμG hΦ₀
    hΦ₁ hP hPe hPG fun hindP ↦ ?_
  refine of_sectionChartSobolevEquivariantIndex_eq_sectionEquivariantIndex zero_le_one hν hνH hΨ₀
    hΨ₁ hQ hQe hQH fun hindQ ↦ ?_
  refine of_sectionChartSobolevEquivariantIndex_eq_sectionEquivariantIndex zero_le_one (hμ.prod hν)
    (IndependentProd.measurePreserving_smul hμG hνH) _ _ hR hRe hRG fun hindR ↦ ?_
  exact hindR.symm.trans <|
    (hPe.sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_bijective hΦ₀ hΦ₁
      hΨ₀ hΨ₁ hE₀ hE₁ hF₀ hF₁ hP _ hQ hQe _ χ hq₁0 hq₂0 hq₁pos hq₂pos ha hb hw hR hRe _
      hRA).trans <| congrArg₂ (contRepRingExternalTensor ℂ G H · ·) hindP hindQ

end Measure

/-- The multiplicativity of the equivariant index for `P`, `Q` and `R` of order `1`: the theorem
`sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_bijective` for invariant
measures with smooth positive densities, which exist since `G` and `H` are compact. -/
private theorem sectionEquivariantIndex_eq_contRepRingExternalTensor_of_order_one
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
    (hPG : hΦ₀.sectionRepresentation.IsIntertwiningMap hΦ₁.sectionRepresentation P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQe : IsSectionClassicalElliptic 1 Q)
    (hQH : hΨ₀.sectionRepresentation.IsIntertwiningMap hΨ₁.sectionRepresentation Q)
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
    (hR : R ∈ sectionClassicalPseudodifferentialOperators 1)
    (hRe : IsSectionClassicalElliptic 1 R)
    (hRG : (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁).sectionRepresentation.IsIntertwiningMap
      (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁).sectionRepresentation R)
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol 1 R p ζ =
      (w p ζ : ℂ) • ((HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap)) :
    sectionEquivariantIndex (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁)
        (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁) 1 R =
      contRepRingExternalTensor ℂ G H (sectionEquivariantIndex hΦ₀ hΦ₁ 1 P)
        (sectionEquivariantIndex hΨ₀ hΨ₁ 1 Q) := by
  borelize M₁ M₂
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n₁) M₁
  have := ChartedSpace.secondCountable_of_sigmaCompact (CoordinateSpace n₂) M₂
  have : T2Space G := IG.t2Space_of_lieGroup ∞
  have : T2Space H := IH.t2Space_of_lieGroup ∞
  have : FiniteDimensional ℝ EG := .of_locallyCompact_manifold (𝕜 := ℝ) G IG
  have : FiniteDimensional ℝ EH := .of_locallyCompact_manifold (𝕜 := ℝ) H IH
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hE₀
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hE₁
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hF₀
  have := ContinuousFiberNorm.of_isContMDiffRiemannianBundle_rclikeToReal hF₁
  obtain ⟨μ, hμ, _, hμG⟩ := exists_hasSmoothPositiveDensity_measurePreserving_smul
    (E := CoordinateSpace n₁) (M := M₁) IG G
  obtain ⟨ν, hν, _, hνH⟩ := exists_hasSmoothPositiveDensity_measurePreserving_smul
    (E := CoordinateSpace n₂) (M := M₂) IH H
  exact sectionEquivariantIndex_eq_contRepRingExternalTensor_of_order_one_of_measure hμ hν hμG
    hνH hΦ₀ hΦ₁ hΨ₀ hΨ₁ hE₀ hE₁ hF₀ hF₁ hP hPe hPG hQ hQe hQH χ hq₁0 hq₂0 hq₁pos hq₂pos ha hb hw hR
    hRe hRG hRA

/-- The multiplicativity of the equivariant index for `P` and `Q` of order `1` and `R` of any real
order: `R` is brought to order `1`. -/
private theorem sectionEquivariantIndex_eq_contRepRingExternalTensor_of_bijective {m : ℝ}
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
    (hPG : hΦ₀.sectionRepresentation.IsIntertwiningMap hΦ₁.sectionRepresentation P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators 1)
    (hQe : IsSectionClassicalElliptic 1 Q)
    (hQH : hΨ₀.sectionRepresentation.IsIntertwiningMap hΨ₁.sectionRepresentation Q)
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
    (hRG : (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁).sectionRepresentation.IsIntertwiningMap
      (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁).sectionRepresentation R)
    (hRA : ∀ p ζ, ζ ≠ 0 → sectionClassicalPrincipalSymbol m R p ζ =
      (w p ζ : ℂ) • ((HermitianSum.toProd p).symm.toLinearMap ∘ₗ
        sectionExternalProductCotangentSymbol χ q₁ q₂ a (sectionSymbolAdjoint V₀ V₁ a) b
          (sectionSymbolAdjoint W₀ W₁ b) p ζ ∘ₗ (HermitianSum.toProd p).toLinearMap)) :
    sectionEquivariantIndex (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁)
        (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁) m R =
      contRepRingExternalTensor ℂ G H (sectionEquivariantIndex hΦ₀ hΦ₁ 1 P)
        (sectionEquivariantIndex hΨ₀ hΨ₁ 1 Q) := by
  -- Bring `R` to order `1`, multiplying its symbol by a positive function.
  obtain ⟨R₀, hR₀, hR₀e, hR₀G, ⟨w₀, hw₀, hσR₀⟩, hindR⟩ :=
    hRe.exists_symbol_eq_smul_and_sectionEquivariantIndex_eq
      (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁) (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁)
      (hE₀.hermitianSum_externalTensor_rclikeToReal_prodEuclideanChartedSpace hE₁ hF₀ hF₁) hR hRG 1
  exact hindR.symm.trans <|
    sectionEquivariantIndex_eq_contRepRingExternalTensor_of_order_one hΦ₀ hΦ₁ hΨ₀ hΨ₁ hE₀ hE₁ hF₀
      hF₁ hP hPe hPG hQ hQe hQH χ hq₁0 hq₂0 hq₁pos hq₂pos ha hb
      (w := fun p ζ ↦ w₀ p ζ * w p ζ) (fun p ζ hζ ↦ mul_pos (hw₀ p ζ hζ) (hw p ζ hζ)) hR₀ hR₀e
      hR₀G fun p ζ hζ ↦ by rw [hσR₀ p ζ hζ, hRA p ζ hζ, smul_smul, Complex.ofReal_mul]

/-- **The equivariant index is multiplicative for elliptic operators of any real orders.** Let
compact Lie groups `G` and `H` act smoothly on compact manifolds `M₁` and `M₂`, and smoothly by
fibrewise linear isometries (`TauCeti.IsometricBundleAction.IsContMDiff`) on Hermitian bundles `E₀`,
`E₁` over `M₁` and `F₀`, `F₁` over `M₂` with smooth metrics. Let `P : Γ(E₀) → Γ(E₁)` be a
`G`-equivariant elliptic classical pseudodifferential operator of real order `m₁`, and
`Q : Γ(F₀) → Γ(F₁)` an `H`-equivariant one of real order `m₂`. Let

`R : Γ(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → Γ(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁)`

be a `G × H`-equivariant elliptic classical operator of real order `m` on `M₁ × M₂` between the
orthogonal sums, whose principal symbol at nonzero covectors is a positive multiple
`w A_χ(a, a†, b, b†)` of the cut-off external product of the rescaled symbols `a = r₁ σ(P)` and
`b = r₂ σ(Q)`, for functions `r₁`, `r₂` and `w` positive at nonzero covectors, such as
`|ξ| ^ (m - m₁)`, `|η| ^ (m - m₂)` and `1`. The functions `q₁` and `q₂` in the ratios of the cutoff
vanish at the zero covector and are positive at the others. Then

`ind_{G × H} R = ind_G P ⊠ ind_H Q`

in the representation ring of `G × H`. The orders `m₁`, `m₂` and `m` may be negative. -/
theorem sectionEquivariantIndex_eq_contRepRingExternalTensor
    {m₁ m₂ m : ℝ}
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
    (hPG : hΦ₀.sectionRepresentation.IsIntertwiningMap hΦ₁.sectionRepresentation P)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m₂)
    (hQe : IsSectionClassicalElliptic m₂ Q)
    (hQH : hΨ₀.sectionRepresentation.IsIntertwiningMap hΨ₁.sectionRepresentation Q)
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
    (hRG : (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁).sectionRepresentation.IsIntertwiningMap
      (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁).sectionRepresentation R)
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
    sectionEquivariantIndex (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁)
        (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁) m R =
      contRepRingExternalTensor ℂ G H (sectionEquivariantIndex hΦ₀ hΦ₁ m₁ P)
        (sectionEquivariantIndex hΨ₀ hΨ₁ m₂ Q) := by
  -- Bring `P` and `Q` to order `1`, multiplying their symbols by positive functions.
  obtain ⟨P₁, hP₁, hP₁e, hP₁G, ⟨w₁, hw₁, hσP₁⟩, hindP⟩ :=
    hPe.exists_symbol_eq_smul_and_sectionEquivariantIndex_eq hΦ₀ hΦ₁ hE₀ hP hPG 1
  obtain ⟨Q₁, hQ₁, hQ₁e, hQ₁H, ⟨w₂, hw₂, hσQ₁⟩, hindQ⟩ :=
    hQe.exists_symbol_eq_smul_and_sectionEquivariantIndex_eq hΨ₀ hΨ₁ hF₀ hQ hQH 1
  -- The given multiples of the symbols of `P` and `Q` are joined to those of `P₁` and `Q₁` by
  -- straight-line homotopies through bijective maps.
  refine .trans ?_ <| congrArg₂ (contRepRingExternalTensor ℂ G H · ·) hindP hindQ
  exact sectionEquivariantIndex_eq_contRepRingExternalTensor_of_bijective hΦ₀ hΦ₁ hΨ₀ hΨ₁ hE₀ hE₁
    hF₀ hF₁ hP₁ hP₁e hP₁G hQ₁ hQ₁e hQ₁H χ hq₁0 hq₂0 hq₁pos hq₂pos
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
