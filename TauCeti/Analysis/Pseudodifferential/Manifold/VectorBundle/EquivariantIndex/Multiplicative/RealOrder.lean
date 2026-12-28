/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.RealOrder
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.EquivariantIndex.Multiplicative.ArbitraryOrder
import TauCeti.Geometry.Lie.Basic
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Invariant
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Hermitian
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame

/-!
# Multiplicativity of the equivariant index for elliptic operators of any real orders

Let compact Lie groups `G` and `H` act smoothly on compact manifolds `M₁` and `M₂`, not both of
dimension `0`, and on Hermitian bundles `E₀`, `E₁` over `M₁` and `F₀`, `F₁` over `M₂` with smooth
metrics. Let `P : Γ(E₀) → Γ(E₁)` and `Q : Γ(F₀) → Γ(F₁)` be equivariant elliptic classical
pseudodifferential operators of real orders `m₁` and `m₂`, and let `R` be an equivariant elliptic
operator of real order `m` on `M₁ × M₂` with the principal symbol of the external product of `P` and
`Q`, up to positive factors. This file proves

`ind_{G × H} R = ind_G P ⊠ ind_H Q`

in the representation ring of `G × H`
(`TauCeti.IsSectionClassicalElliptic.sectionEquivariantIndex_eq_contRepRingExternalTensor`), for the
equivariant index `TauCeti.sectionEquivariantIndex`. The orders `m₁`, `m₂` and `m` are arbitrary
real numbers, possibly negative, and no invariant measures, charts or frames enter the statement.
The groups may be trivial, and then this is the multiplicativity of the index.

## The argument

For orders `≥ 0` and the equivariant indices in `L²`, formed with invariant measures and with chart
and frame data, this is
`sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_eq_smul`, in the namespace
`TauCeti.IsSectionClassicalElliptic`.
Each of `P`, `Q` and `R` is brought to order `0` by composition with an invertible equivariant
operator, which keeps the equivariant index and multiplies the principal symbol by a positive
function (`IsSectionClassicalElliptic.exists_symbol_eq_smul_and_sectionEquivariantIndex_eq`). These
functions are absorbed in the positive factors relating the symbol of `R` to those of `P` and `Q`.
Invariant measures on `M₁` and `M₂` with smooth positive densities exist since `G` and `H` are
compact.

## Main results

* `TauCeti.IsSectionClassicalElliptic.sectionEquivariantIndex_eq_contRepRingExternalTensor`: the
  equivariant index of the external product is the external tensor product of the equivariant
  indices, for all real orders.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  484–530, §9 (the multiplicative property of the index, for the external product of elliptic
  operators of any orders).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions InnerProductSpace TensorProduct TauCeti.IndependentProd

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace
  contMDiffSMul_prodEuclideanChartedSpace

section OrderZero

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

/-- If the principal symbol of `N` is that of `P` multiplied by a positive function `w` of the
nonzero covectors, then `r σ(P) = (r / w) σ(N)`, also at the zero covectors, where both symbols
vanish. -/
private theorem smul_sectionClassicalPrincipalSymbol_eq_div_smul {m k : ℝ}
    {P N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {r w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ}
    (hw : ∀ x ξ, ξ ≠ 0 → 0 < w x ξ)
    (hN : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol k N x ξ =
      (w x ξ : ℂ) • sectionClassicalPrincipalSymbol m P x ξ) :
    (fun x ξ ↦ (r x ξ : ℂ) • sectionClassicalPrincipalSymbol m P x ξ) =
      fun x ξ ↦ ((r x ξ / w x ξ : ℝ) : ℂ) • sectionClassicalPrincipalSymbol k N x ξ := by
  funext x ξ
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp only [sectionClassicalPrincipalSymbol_zero_covector, smul_zero]
  · rw [hN x ξ hξ, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ (hw x ξ hξ).ne']

variable [CompactSpace M]
  {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless] [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G] [IsTopologicalGroup G] [CompactSpace G] [MulAction G M]
  [ContMDiffSMul IG 𝓘(ℝ, CoordinateSpace n) ∞ G M]

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] [ContinuousFiberNorm V E] [ContinuousFiberNorm W F]
  {Φ : IsometricBundleAction ℂ V E G} {Ψ : IsometricBundleAction ℂ W F G}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- For an invariant measure `μ`, an equivariant elliptic operator `P` of any real order has the
equivariant index of the realization in `L²` of an operator `N` of order `0`, formed with some chart
and frame data, whose principal symbol is that of `P` multiplied by a positive function `w` of the
nonzero covectors. -/
private theorem exists_order_zero_sectionChartSobolevEquivariantIndex_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hμG : ∀ g : G, MeasurePreserving (g • ·) μ μ)
    (hΦ : Φ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hΨ : Ψ.IsContMDiff IG 𝓘(ℝ, CoordinateSpace n) ∞)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hPe : IsSectionClassicalElliptic m P)
    (hPG : hΦ.sectionRepresentation.IsIntertwiningMap hΨ.sectionRepresentation P) :
    ∃ (N : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
      (hN : N ∈ sectionClassicalPseudodifferentialOperators 0)
      (hNe : IsSectionClassicalElliptic 0 N)
      (hNG : ∀ (g : G) (u v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯),
        (∀ y, v y = Φ g y (u (g⁻¹ • y))) → ∀ y, N v y = Ψ g y (N u (g⁻¹ • y)))
      (w : (x : M) → (TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) → ℝ)
      (_ : ∀ x ξ, ξ ≠ 0 → 0 < w x ξ)
      (_ : ∀ x ξ, ξ ≠ 0 → sectionClassicalPrincipalSymbol 0 N x ξ =
        (w x ξ : ℂ) • sectionClassicalPrincipalSymbol m P x ξ)
      (ι : ℕ) (e : Fin ι → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
      (t : Fin ι → Trivialization V (π V E)) (_ : ∀ i, MemTrivializationAtlas (t i))
      (ρ : Fin ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯) (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet)
      (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
      (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
      (ι' : ℕ) (e' : Fin ι' → OpenPartialHomeomorph M (CoordinateSpace n))
      (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ))
      (t' : Fin ι' → Trivialization W (π W F)) (_ : ∀ j, MemTrivializationAtlas (t' j))
      (χ : Fin ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
      (hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet)
      (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
      (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1),
      sectionEquivariantIndex hΦ hΨ m P =
        sectionChartSobolevEquivariantIndex hμ he ψ t ρ hρ (Module.finBasis ℂ V) hψ hρψ he' φ t' χ
          hχ (Module.finBasis ℂ W) hφ hχφ le_rfl Φ Ψ hμG hN hNe
          hΦ.exists_contMDiffSection_apply_eq hNG
          (hΦ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top)
          (hΨ.continuous_lpSectionRepresentation_apply hμG ENNReal.ofNat_ne_top) := by
  obtain ⟨N, hN, hNe, hNG, ⟨w, hw, hσ⟩, hind⟩ :=
    hPe.exists_symbol_eq_smul_and_sectionEquivariantIndex_eq hΦ hΨ hE hP hPG 0
  obtain ⟨_, c, ψ, ρ, hψ, hρ, hρψ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := V) (V := E)
  obtain ⟨_, c', φ, χ, hφ, hχ, hχφ⟩ :=
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace n) (M := M)
      (F := W) (V := F)
  have hNG' := (hΦ.isIntertwiningMap_sectionRepresentation_iff hΨ).1 hNG
  exact ⟨N, hN, hNe, hNG', w, hw, hσ, _, _, _, ψ, _, fun _ ↦ inferInstance, ρ, hρ, hψ, hρψ, _, _, _,
    φ, _, fun _ ↦ inferInstance, χ, hχ, hφ, hχφ,
    hind.symm.trans (sectionChartSobolevEquivariantIndex_eq_sectionEquivariantIndex hμ _ ψ _ ρ hρ _
      hψ hρψ _ φ _ χ hχ _ hφ hχφ le_rfl hμG hΦ hΨ hN hNe hNG').symm⟩

end OrderZero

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
variable [NeZero (n₁ + n₂)]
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

/-- **The equivariant index is multiplicative for elliptic operators of any real orders.** Let
compact Lie groups `G` and `H` act smoothly on compact manifolds `M₁` and `M₂`, not both of
dimension `0` (`n₁ + n₂ > 0`), and smoothly by fibrewise linear isometries
(`TauCeti.IsometricBundleAction.IsContMDiff`) on Hermitian bundles `E₀`, `E₁` over `M₁` and `F₀`,
`F₁` over `M₂` with smooth metrics. Let `P : Γ(E₀) → Γ(E₁)` be a `G`-equivariant elliptic classical
pseudodifferential operator of real order `m₁`, and `Q : Γ(F₀) → Γ(F₁)` an `H`-equivariant one of
real order `m₂`. Let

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
  -- The indices in the goal are expensive to compare, so keep the goal as a hypothesis.
  by_contra h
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
  -- Bring `P`, `Q` and `R` to order `0`, multiplying their symbols by positive functions, and
  -- compute their equivariant indices in `L²` for the invariant measures `μ`, `ν` and `μ ⊗ ν`.
  have hP' := exists_order_zero_sectionChartSobolevEquivariantIndex_eq hμ hμG hΦ₀ hΦ₁ hE₀ hP hPe hPG
  have hQ' := exists_order_zero_sectionChartSobolevEquivariantIndex_eq hν hνH hΨ₀ hΨ₁ hF₀ hQ hQe hQH
  have hR' := exists_order_zero_sectionChartSobolevEquivariantIndex_eq (hμ.prod hν)
    (IndependentProd.measurePreserving_smul hμG hνH) (hΦ₀.hermitianSum_externalTensor hΦ₁ hΨ₀ hΨ₁)
    (hΦ₁.hermitianSum_externalTensor hΦ₀ hΨ₀ hΨ₁)
    (hE₀.hermitianSum_externalTensor_rclikeToReal_prodEuclideanChartedSpace hE₁ hF₀ hF₁) hR hRe hRG
  obtain ⟨P₀, hP₀, hP₀e, hP₀G, w₁, hw₁, hσP₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hindP⟩ := hP'
  obtain ⟨Q₀, hQ₀, hQ₀e, hQ₀H, w₂, hw₂, hσQ₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hindQ⟩ := hQ'
  obtain ⟨R₀, hR₀, hR₀e, hR₀G, w₃, hw₃, hσR₀, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hindR⟩ := hR'
  rw [smul_sectionClassicalPrincipalSymbol_eq_div_smul hw₁ hσP₀,
    smul_sectionClassicalPrincipalSymbol_eq_div_smul hw₂ hσQ₀] at hRA
  rw [hindP, hindQ, hindR] at h
  exact h <| hP₀e.sectionChartSobolevEquivariantIndex_eq_contRepRingExternalTensor_of_eq_smul le_rfl
    le_rfl le_rfl hΦ₀ hΦ₁ hΨ₀ hΨ₁ hE₀ hE₁ hF₀ hF₁ hP₀ hP₀G hQ₀ hQ₀e hQ₀H χ hq₁0 hq₂0 hq₁pos hq₂pos
    (fun x ξ hξ ↦ div_pos (hr₁ x ξ hξ) (hw₁ x ξ hξ))
    (fun y η hη ↦ div_pos (hr₂ y η hη) (hw₂ y η hη))
    (w := fun p ζ ↦ w₃ p ζ * w p ζ) (fun p ζ hζ ↦ mul_pos (hw₃ p ζ hζ) (hw p ζ hζ)) hR₀ hR₀e hR₀G
    fun p ζ hζ ↦ by rw [hσR₀ p ζ hζ, hRA p ζ hζ, smul_smul, Complex.ofReal_mul]

end IsSectionClassicalElliptic

end TauCeti
