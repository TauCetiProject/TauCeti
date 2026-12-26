/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PrincipalSymbol.ExternalProduct.Uncut
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.HermitianSum
public import TauCeti.Geometry.Manifold.Measure.SmoothDensity.Prod
public import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart.BlockApproximation.Elliptic
import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
import TauCeti.MeasureTheory.Function.LpSection.ExternalTensor.ContMDiff

/-!
# Classical approximations of the even-to-odd block of an external product of elliptic operators

Let `M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ'`, with finite measures `μ` and `ν`
with smooth positive densities and `M × N` charted on `ℝⁿ⁺ⁿ'` by products of charts
(`TauCeti.prodEuclideanChartedSpace`). Let `P : Γ(E₀) → Γ(E₁)` over `M` and `Q : Γ(F₀) → Γ(F₁)`
over `N` be elliptic classical pseudodifferential operators of the same positive order `m` between
Hermitian bundles with smooth metrics, and let `P'` and `Q'` be formal adjoints of `P` and `Q`. The
even-to-odd block of the graded external product `D_P ⊗ 1 + Γ ⊗ D_Q` is

`T = [[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]`,

from sections of `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁` to sections of `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`. In general it is not a
pseudodifferential operator on `M × N`: its symbol, the uncut external product
`A = A(σ_P, σ_P†, σ_Q, σ_Q†)` of the principal symbols
(`TauCeti.sectionUncutExternalProductCotangentSymbol`), need not be smooth at covectors with a zero
component.

This file proves that `T` is nevertheless a norm limit of classical operators positive relative to
`A`. Let `T : H^m(M × N; E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → L²(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁, μ × ν)` be any bounded operator
which acts by the matrix above on pairs of external products of smooth sections. For every `δ > 0`
there is a classical pseudodifferential operator `X` of order `m` within `δ` of `T` in the operator
norm `H^m → L²` such that `0 < re ⟪A(p, ζ) w, σ_m(X)(p, ζ) w⟫` for every nonzero covector `ζ` and
every `w ≠ 0` (`TauCeti.IsSectionClassicalElliptic.exists_norm_sub_lt_and_re_inner_uncut_pos`).
These are the two properties required of an approximation in
`TauCeti.exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos`,
which compares the equivariant index of `T` with that of a quantization of a cut-off external
product.

The proof reads the Sobolev space `H^m` of the orthogonal sum as the product of those of its
summands. The entries of `T` then act on external products of sections as `P ⊗ 1`, `-(1 ⊗ Q')`,
`1 ⊗ Q` and `P' ⊗ 1`, and are approximated in
`TauCeti.IsSectionClassicalElliptic.exists_blockLinearMap_norm_sub_lt_and_re_inner_uncut_pos`; close
entries give a close block operator
(`exists_norm_comp_sectionChartSobolevExtension_sub_sectionChartSobolevHermitianSumBlock_lt`,
in the namespace `TauCeti`).

## Main results

* `TauCeti.IsSectionClassicalElliptic.exists_norm_sub_lt_and_re_inner_uncut_pos`: the even-to-odd
  block is a limit, in the operator norm `H^m → L²`, of classical operators of order `m` whose
  principal symbols are positive relative to the uncut external product of the principal symbols.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the external product of elliptic operators).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold TensorProduct Distributions InnerProductSpace

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace

/-! ### The real structures of the external products

The fibres of the external products are complex tensor products. Their real structure is the
restriction of scalars, for which the external products are smooth real vector bundles. -/

section RealStructure

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n') N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : N → Type*} [TopologicalSpace (TotalSpace W F)] [∀ y, NormedAddCommGroup (F y)]
  [∀ y, InnerProductSpace ℂ (F y)] [∀ y, FiniteDimensional ℂ (F y)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]

/-- The real structure of a fibre of a complex external product, by restriction of scalars. -/
@[instance_reducible]
private def externalTensorModuleReal (p : M × N) : Module ℝ (ExternalTensor ℂ E F p) :=
  Module.complexToReal _

attribute [local instance] externalTensorModuleReal

omit [∀ x, FiniteDimensional ℂ (E x)] [VectorBundle ℝ V E] [∀ y, FiniteDimensional ℂ (F y)]
  [VectorBundle ℝ W F] in
/-- A complex external product is a real vector bundle, by restriction of scalars. -/
private theorem vectorBundle_real_externalTensor :
    VectorBundle ℝ (ProjectiveTensor ℂ V W) (ExternalTensor ℂ E F) :=
  VectorBundle.restrictScalars ℝ ℂ _ _

attribute [local instance] vectorBundle_real_externalTensor

omit [∀ x, FiniteDimensional ℂ (E x)] [∀ y, FiniteDimensional ℂ (F y)] in
/-- A complex external product of smooth bundles is a smooth real vector bundle in the product
charts. -/
private theorem contMDiffVectorBundle_externalTensor
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n')] :
    ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W) (ExternalTensor ℂ E F)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
  ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace

attribute [local instance] contMDiffVectorBundle_externalTensor

/-- The isomorphism `H⁰ ≃ L²` of a complex external product, read on the external product of two
smooth sections. -/
private theorem sectionChartSobolevSpaceZeroEquivLpSection_symm_prodTmul
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M] [T2Space M]
    [SecondCountableTopology M]
    [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N] [CompactSpace N] [T2Space N]
    [SecondCountableTopology N]
    [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
    [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n')] [ContinuousFiberNorm W F]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    [MeasurableSpace N] [BorelSpace N] {ν : Measure N} [IsFiniteMeasure ν]
    {κ ι : Type*} [Fintype κ] [Fintype ι]
    {c : κ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
    {hc : ∀ k, c k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
    {ψ : ∀ k, 𝓓(⟨(c k).target, (c k).open_target⟩, ℝ)}
    {t : κ → Trivialization (ProjectiveTensor ℂ V W) (π _ (ExternalTensor ℂ E F))}
    [∀ k, MemTrivializationAtlas (t k)]
    {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
    {hρ : ∀ k, tsupport (ρ k) ⊆ (t k).baseSet}
    {β : Module.Basis ι ℂ (ProjectiveTensor ℂ V W)}
    (hμν : HasSmoothPositiveDensity (CoordinateSpace (n + n')) (μ.prod ν))
    (hψ : ∀ p, ∑ k, (c k).cutoffPullback (hc k) (ψ k) 1 p = 1)
    (hρψ : ∀ k, ∀ z ∈ tsupport (ψ k), ρ k ((c k).symm z) = 1)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W, F⟯)
    (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V W, ExternalTensor ℂ E F⟯)
    (hw : ∀ p, w p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E F p)) :
    (sectionChartSobolevSpaceZeroEquivLpSection (μ.prod ν) hc ψ t ρ hρ β hμν hψ hρψ).symm
        (LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν v)) =
      toSectionChartSobolevSpace hc ψ t ρ hρ β 0 w := by
  rw [← ContMDiffSection.toLp_eq_prodTmul u v w hw]
  exact sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp ..

end RealStructure

attribute [local instance] externalTensorModuleReal vectorBundle_real_externalTensor
  contMDiffVectorBundle_externalTensor

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M]
  [TopologicalSpace N] [ChartedSpace (CoordinateSpace n') N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N] [CompactSpace N]
  [SecondCountableTopology N]
  {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℂ V₀] [FiniteDimensional ℂ V₀]
  {E₀ : M → Type*} [TopologicalSpace (TotalSpace V₀ E₀)] [∀ x, NormedAddCommGroup (E₀ x)]
  [∀ x, InnerProductSpace ℂ (E₀ x)] [∀ x, FiniteDimensional ℂ (E₀ x)] [FiberBundle V₀ E₀]
  [VectorBundle ℝ V₀ E₀] [VectorBundle ℂ V₀ E₀]
  [ContMDiffVectorBundle ∞ V₀ E₀ 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V₀ E₀]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [∀ x, FiniteDimensional ℂ (E₁ x)] [FiberBundle V₁ E₁]
  [VectorBundle ℝ V₁ E₁] [VectorBundle ℂ V₁ E₁]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V₁ E₁]
  {W₀ : Type*} [NormedAddCommGroup W₀] [NormedSpace ℂ W₀] [FiniteDimensional ℂ W₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace W₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle W₀ F₀]
  [VectorBundle ℝ W₀ F₀] [VectorBundle ℂ W₀ F₀]
  [ContMDiffVectorBundle ∞ W₀ F₀ 𝓘(ℝ, CoordinateSpace n')] [ContinuousFiberNorm W₀ F₀]
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle W₁ F₁]
  [VectorBundle ℝ W₁ F₁] [VectorBundle ℂ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n')] [ContinuousFiberNorm W₁ F₁]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsFiniteMeasure μ]
  [MeasurableSpace N] [BorelSpace N] {ν : Measure N} [IsFiniteMeasure ν]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
  {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯}
  {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯}
  {Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯}
  {m : ℝ}

-- The real smooth structures of the two orthogonal sums are hypotheses: instance search does not
-- find them from the summands, whose fibres carry the real structure of a tensor product of
-- modules.
variable [VectorBundle ℝ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁))
    𝓘(ℝ, CoordinateSpace (n + n'))]
  [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))
    𝓘(ℝ, CoordinateSpace (n + n'))]
  -- chart and frame data of `E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁`
  {κ ι : Type*} [Fintype κ] [Fintype ι]
  {e : κ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)}
  {t : κ → Trivialization (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
    (π (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)
      (HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)))}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : κ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet}
  {β : Module.Basis ι ℂ (ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁)}
  -- chart and frame data of `E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁`
  {κ' ι' : Type*} [Fintype κ'] [Fintype ι']
  {e' : κ' → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
  {t' : κ' → Trivialization (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (π (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
      (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)))}
  [∀ j, MemTrivializationAtlas (t' j)] {θ : κ' → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hθ : ∀ j, tsupport (θ j) ⊆ (t' j).baseSet}
  {β' : Module.Basis ι' ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)}

section Entries

variable
  -- chart and frame data of `E₀ ⊠ F₀`
  {κ₀₀ : Type*} [Fintype κ₀₀] {d₀₀ : ℕ}
  {c₀₀ : κ₀₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀₀ : ∀ k, c₀₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀₀ : ∀ k, 𝓓(⟨(c₀₀ k).target, (c₀₀ k).open_target⟩, ℝ)}
  {t₀₀ : κ₀₀ → Trivialization (ProjectiveTensor ℂ V₀ W₀) (π _ (ExternalTensor ℂ E₀ F₀))}
  [∀ k, MemTrivializationAtlas (t₀₀ k)]
  {ρ₀₀ : κ₀₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀₀ : ∀ k, tsupport (ρ₀₀ k) ⊆ (t₀₀ k).baseSet}
  {β₀₀ : Module.Basis (Fin d₀₀) ℂ (ProjectiveTensor ℂ V₀ W₀)}
  (hψ₀₀ : ∀ p, ∑ k, (c₀₀ k).cutoffPullback (hc₀₀ k) (ψ₀₀ k) 1 p = 1)
  (hρψ₀₀ : ∀ k, ∀ z ∈ tsupport (ψ₀₀ k), ρ₀₀ k ((c₀₀ k).symm z) = 1)
  -- chart and frame data of `E₁ ⊠ F₁`
  {κ₁₁ : Type*} [Fintype κ₁₁] {d₁₁ : ℕ}
  {c₁₁ : κ₁₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁₁ : ∀ k, c₁₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁₁ : ∀ k, 𝓓(⟨(c₁₁ k).target, (c₁₁ k).open_target⟩, ℝ)}
  {t₁₁ : κ₁₁ → Trivialization (ProjectiveTensor ℂ V₁ W₁) (π _ (ExternalTensor ℂ E₁ F₁))}
  [∀ k, MemTrivializationAtlas (t₁₁ k)]
  {ρ₁₁ : κ₁₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁₁ : ∀ k, tsupport (ρ₁₁ k) ⊆ (t₁₁ k).baseSet}
  {β₁₁ : Module.Basis (Fin d₁₁) ℂ (ProjectiveTensor ℂ V₁ W₁)}
  (hψ₁₁ : ∀ p, ∑ k, (c₁₁ k).cutoffPullback (hc₁₁ k) (ψ₁₁ k) 1 p = 1)
  (hρψ₁₁ : ∀ k, ∀ z ∈ tsupport (ψ₁₁ k), ρ₁₁ k ((c₁₁ k).symm z) = 1)
  -- chart and frame data of `E₁ ⊠ F₀`
  {κ₁₀ : Type*} [Fintype κ₁₀] {d₁₀ : ℕ}
  {c₁₀ : κ₁₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁₀ : ∀ k, c₁₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁₀ : ∀ k, 𝓓(⟨(c₁₀ k).target, (c₁₀ k).open_target⟩, ℝ)}
  {t₁₀ : κ₁₀ → Trivialization (ProjectiveTensor ℂ V₁ W₀) (π _ (ExternalTensor ℂ E₁ F₀))}
  [∀ k, MemTrivializationAtlas (t₁₀ k)]
  {ρ₁₀ : κ₁₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁₀ : ∀ k, tsupport (ρ₁₀ k) ⊆ (t₁₀ k).baseSet}
  {β₁₀ : Module.Basis (Fin d₁₀) ℂ (ProjectiveTensor ℂ V₁ W₀)}
  (hψ₁₀ : ∀ p, ∑ k, (c₁₀ k).cutoffPullback (hc₁₀ k) (ψ₁₀ k) 1 p = 1)
  (hρψ₁₀ : ∀ k, ∀ z ∈ tsupport (ψ₁₀ k), ρ₁₀ k ((c₁₀ k).symm z) = 1)
  -- chart and frame data of `E₀ ⊠ F₁`
  {κ₀₁ : Type*} [Fintype κ₀₁] {d₀₁ : ℕ}
  {c₀₁ : κ₀₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀₁ : ∀ k, c₀₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀₁ : ∀ k, 𝓓(⟨(c₀₁ k).target, (c₀₁ k).open_target⟩, ℝ)}
  {t₀₁ : κ₀₁ → Trivialization (ProjectiveTensor ℂ V₀ W₁) (π _ (ExternalTensor ℂ E₀ F₁))}
  [∀ k, MemTrivializationAtlas (t₀₁ k)]
  {ρ₀₁ : κ₀₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀₁ : ∀ k, tsupport (ρ₀₁ k) ⊆ (t₀₁ k).baseSet}
  {β₀₁ : Module.Basis (Fin d₀₁) ℂ (ProjectiveTensor ℂ V₀ W₁)}
  (hψ₀₁ : ∀ p, ∑ k, (c₀₁ k).cutoffPullback (hc₀₁ k) (ψ₀₁ k) 1 p = 1)
  (hρψ₀₁ : ∀ k, ∀ z ∈ tsupport (ψ₀₁ k), ρ₀₁ k ((c₀₁ k).symm z) = 1)

omit [VectorBundle ℝ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))]
  [ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
    (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁))
    𝓘(ℝ, CoordinateSpace (n + n'))] in
/-- A bounded operator `T : H^m(E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → L²(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁, μ × ν)` which acts on
pairs of external products of smooth sections by the matrix `[[P ⊗ 1, -(1 ⊗ Q')], [1 ⊗ Q, P' ⊗ 1]]`
is a block operator whose entries `Tᵢⱼ` act on external products of smooth sections by the entries
of this matrix. -/
private theorem exists_eq_sectionChartSobolevHermitianSumBlock_and_forall_eq
    (hψ : ∀ p, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 p = 1)
    (hρψ : ∀ i, ∀ z ∈ tsupport (ψ i), ρ i ((e i).symm z) = 1)
    (T : sectionChartSobolevSpace he ψ t ρ hρ β m →L[ℂ]
      LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν))
    (hT : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
          ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
          HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
        (u₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (v₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯)
        (u₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) (v₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
      (∀ p, HermitianSum.toProd p (σ p) = ((u₀ p.1 ⊗ₜ[ℂ] v₀ p.2 : ExternalTensor ℂ E₀ F₀ p),
        (u₁ p.1 ⊗ₜ[ℂ] v₁ p.2 : ExternalTensor ℂ E₁ F₁ p))) →
      LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace he ψ t ρ hρ β m σ)) =
        WithLp.toLp 2
          (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u₀)) (ContMDiffSection.toLp 2 ν v₀) -
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₁) (ContMDiffSection.toLp 2 ν (Q' v₁)),
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₀) (ContMDiffSection.toLp 2 ν (Q v₀)) +
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' u₁))
              (ContMDiffSection.toLp 2 ν v₁))) :
    ∃ (T₁₁ : sectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀) 2 (μ.prod ν))
      (T₁₂ : sectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V₁ W₀) (ExternalTensor ℂ E₁ F₀) 2 (μ.prod ν))
      (T₂₁ : sectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁) 2 (μ.prod ν))
      (T₂₂ : sectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m →L[ℂ]
        LpSection ℂ (ProjectiveTensor ℂ V₀ W₁) (ExternalTensor ℂ E₀ F₁) 2 (μ.prod ν)),
      T = sectionChartSobolevHermitianSumBlock he ψ t ρ hρ β hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ hc₁₁ ψ₁₁ t₁₁
        ρ₁₁ hρ₁₁ β₁₁ hψ hρψ hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ (μ.prod ν) T₁₁ T₁₂ T₂₁ T₂₂ ∧
      (∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ W₀,
            ExternalTensor ℂ E₀ F₀⟯)
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯)
          (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯),
        (∀ p, w p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        T₁₁ (toSectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m w) =
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u)) (ContMDiffSection.toLp 2 ν v) ∧
          T₂₁ (toSectionChartSobolevSpace hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ m w) =
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q v))) ∧
      (∀ (w : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ W₁,
            ExternalTensor ℂ E₁ F₁⟯)
          (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯)
          (v : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
        (∀ p, w p = (u p.1 ⊗ₜ[ℂ] v p.2 : ExternalTensor ℂ E₁ F₁ p)) →
        T₁₂ (toSectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m w) =
            -LpSection.prodTmul (ContMDiffSection.toLp 2 μ u) (ContMDiffSection.toLp 2 ν (Q' v)) ∧
          T₂₂ (toSectionChartSobolevSpace hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ m w) =
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' u))
              (ContMDiffSection.toLp 2 ν v)) := by
  -- The values of the entries on `w` are those of `T` on the pairs `(w, 0)` and `(0, w)`.
  refine ⟨_, _, _, _, (sectionChartSobolevHermitianSumBlock_entries he ψ t ρ hρ β hc₀₀ ψ₀₀ t₀₀ ρ₀₀
    hρ₀₀ β₀₀ hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ hψ hρψ hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ (μ.prod ν) T).symm,
    fun w u v hw ↦ ?_, fun w u v hw ↦ ?_⟩
  · have hTw := hT (HermitianSum.inlLinearMap (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)
      _ _ _ ∞ w) u v 0 0 fun p ↦ by simp [hw]
    have hV := sectionChartSobolevSpaceHermitianSumEquiv_symm_toSectionChartSobolevSpace he ψ t ρ hρ
      β hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ hψ hρψ hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ m w 0
    simp only [map_zero, add_zero] at hTw hV
    exact ⟨by simp [hV, hTw], by simp [hV, hTw]⟩
  · have hTw := hT (HermitianSum.inrLinearMap (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)
      _ _ _ ∞ w) 0 0 u v fun p ↦ by simp [hw]
    have hV := sectionChartSobolevSpaceHermitianSumEquiv_symm_toSectionChartSobolevSpace he ψ t ρ hρ
      β hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ hψ hρψ hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ m 0 w
    simp only [map_zero, zero_add] at hTw hV
    exact ⟨by simp [hV, hTw], by simp [hV, hTw]⟩

include t₀₀ hρ₀₀ β₀₀ hψ₀₀ hρψ₀₀ t₁₁ hρ₁₁ β₁₁ hψ₁₁ hρψ₁₁ t₁₀ hρ₁₀ β₁₀ hψ₁₀ hρψ₁₀ t₀₁ hρ₀₁ β₀₁ hψ₀₁
  hρψ₀₁ in
/-- `TauCeti.IsSectionClassicalElliptic.exists_norm_sub_lt_and_re_inner_uncut_pos` for given chart
and frame data of the four external products `Eᵢ ⊠ Fⱼ`, through which the entries of `T` are
read. -/
private theorem exists_norm_sub_lt_and_re_inner_uncut_pos_of_chartData
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n') ν)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ W₁ F₁) (hm : 0 < m)
    (hPe : IsSectionClassicalElliptic m P) (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hQQ' : ∀ u v, ∫ y, ⟪Q u y, v y⟫_ℂ ∂ν = ∫ y, ⟪u y, Q' v y⟫_ℂ ∂ν)
    (hψ : ∀ p, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 p = 1)
    (hρψ : ∀ i, ∀ z ∈ tsupport (ψ i), ρ i ((e i).symm z) = 1)
    (hφ : ∀ p, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 p = 1)
    (hθφ : ∀ j, ∀ z ∈ tsupport (φ j), θ j ((e' j).symm z) = 1)
    (T : sectionChartSobolevSpace he ψ t ρ hρ β m →L[ℂ]
      LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν))
    (hT : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
          ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
          HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
        (u₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (v₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯)
        (u₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) (v₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
      (∀ p, HermitianSum.toProd p (σ p) = ((u₀ p.1 ⊗ₜ[ℂ] v₀ p.2 : ExternalTensor ℂ E₀ F₀ p),
        (u₁ p.1 ⊗ₜ[ℂ] v₁ p.2 : ExternalTensor ℂ E₁ F₁ p))) →
      LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace he ψ t ρ hρ β m σ)) =
        WithLp.toLp 2
          (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u₀)) (ContMDiffSection.toLp 2 ν v₀) -
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₁) (ContMDiffSection.toLp 2 ν (Q' v₁)),
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₀) (ContMDiffSection.toLp 2 ν (Q v₀)) +
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' u₁)) (ContMDiffSection.toLp 2 ν v₁)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
          ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
          HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
          ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
          HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯,
      X ∈ sectionClassicalPseudodifferentialOperators m ∧
      ‖(sectionChartSobolevSpaceZeroEquivLpSection (μ.prod ν) he' φ t' θ hθ β' (hμ.prod hν) hφ hθφ :
            sectionChartSobolevSpace he' φ t' θ hθ β' 0 →L[ℂ]
              LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
                (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν)) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ β he' φ t' θ hθ β' X m 0 - T‖ < δ ∧
      ∀ (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ), ζ ≠ 0 →
        ∀ w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p, w ≠ 0 →
        0 < RCLike.re ⟪(HermitianSum.toProd p).symm
          (sectionUncutExternalProductCotangentSymbol (sectionClassicalPrincipalSymbol m P)
            (sectionSymbolAdjoint V₀ V₁ (sectionClassicalPrincipalSymbol m P))
            (sectionClassicalPrincipalSymbol m Q)
            (sectionSymbolAdjoint W₀ W₁ (sectionClassicalPrincipalSymbol m Q)) p ζ
            (HermitianSum.toProd p w)), sectionClassicalPrincipalSymbol m X p ζ w⟫_ℂ := by
  -- `T` is the block operator of its entries `Tᵢⱼ`, whose values on pure tensors are known.
  obtain ⟨T₁₁, T₁₂, T₂₁, T₂₂, hTB, hT₁, hT₂⟩ :=
    exists_eq_sectionChartSobolevHermitianSumBlock_and_forall_eq (t₀₀ := t₀₀) (hρ₀₀ := hρ₀₀)
      (β₀₀ := β₀₀) (t₁₁ := t₁₁) (hρ₁₁ := hρ₁₁) (β₁₁ := β₁₁) hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ hψ hρψ T hT
  rw [hTB]
  -- It suffices to approximate the entries, read in `H⁰`.
  refine exists_norm_comp_sectionChartSobolevExtension_sub_sectionChartSobolevHermitianSumBlock_lt
    he ψ t ρ hρ β hc₀₀ ψ₀₀ t₀₀ ρ₀₀ hρ₀₀ β₀₀ hc₁₁ ψ₁₁ t₁₁ ρ₁₁ hρ₁₁ β₁₁ hψ hρψ hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁
    (μ.prod ν) (hμ := hμ.prod hν)
    (hφ₁ := hψ₁₀) (hχφ₁ := hρψ₁₀) (hφ₂ := hψ₀₁) (hχφ₂ := hρψ₀₁) (hχ₁ := hρ₁₀) (b'₁ := β₁₀)
    (hχ₂ := hρ₀₁) (b'₂ := β₀₁) le_rfl T₁₁ T₁₂ T₂₁ T₂₂ (fun hδ' ↦ ?_) hδ
  have hJ₁₀ := sectionChartSobolevSpaceZeroEquivLpSection_symm_prodTmul (hρ := hρ₁₀) (β := β₁₀)
    (hμ.prod hν) hψ₁₀ hρψ₁₀
  have hJ₀₁ := sectionChartSobolevSpaceZeroEquivLpSection_symm_prodTmul (hρ := hρ₀₁) (β := β₀₁)
    (hμ.prod hν) hψ₀₁ hρψ₀₁
  set J₁₀ := sectionChartSobolevSpaceZeroEquivLpSection (μ.prod ν) hc₁₀ ψ₁₀ t₁₀ ρ₁₀ hρ₁₀ β₁₀
    (hμ.prod hν) hψ₁₀ hρψ₁₀
  set J₀₁ := sectionChartSobolevSpaceZeroEquivLpSection (μ.prod ν) hc₀₁ ψ₀₁ t₀₁ ρ₀₁ hρ₀₁ β₀₁
    (hμ.prod hν) hψ₀₁ hρψ₀₁
  choose X₁₁ X₁₂ X₂₁ X₂₂ h₁₁ h₁₂ h₂₁ h₂₂ hX hpos using
    hPe.exists_blockLinearMap_norm_sub_lt_and_re_inner_uncut_pos hμ hν hE₀ hE₁ hF₀ hF₁ rfl rfl rfl
      rfl hm hP hPP' hQ hQe hQQ' hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ (J₁₀.symm.toContinuousLinearMap ∘L T₁₁)
      (J₁₀.symm.toContinuousLinearMap ∘L T₁₂) (J₀₁.symm.toContinuousLinearMap ∘L T₂₁)
      (J₀₁.symm.toContinuousLinearMap ∘L T₂₂)
      (fun w w' u v hw hw' ↦ (congrArg _ (hT₁ w u v hw).1).trans (hJ₁₀ (P u) v w' hw'))
      (fun w w' u v hw hw' ↦ (congrArg _ (hT₂ w u v hw).1).trans <|
        (map_neg _ _).trans <| congrArg _ (hJ₁₀ u (Q' v) w' hw'))
      (fun w w' u v hw hw' ↦ (congrArg _ (hT₁ w u v hw).2).trans (hJ₀₁ u (Q v) w' hw'))
      (fun w w' u v hw hw' ↦ (congrArg _ (hT₂ w u v hw).2).trans (hJ₀₁ (P' u) v w' hw'))
      hδ'
  refine ⟨X₁₁, X₁₂, X₂₁, X₂₂, h₁₁, h₁₂, h₂₁, h₂₂, hX, fun p ζ hζ w hw ↦ ?_⟩
  -- `hpos` reads the symbol on the fibres of the direct sums, the goal on those of the orthogonal
  -- sums. `HermitianSum.toProd` is the identity between them, so both sides reduce to the same
  -- term.
  have h := hpos p ζ hζ w hw
  simp only [HermitianSum.toProd_symm_apply, HermitianSum.toProd_apply] at h ⊢
  exact h

end Entries

/-- **Classical approximations of the even-to-odd block of an external product.** Let `P` over `M`
and `Q` over `N` be elliptic classical pseudodifferential operators of the same order `m > 0`
between bundles with smooth Hermitian metrics, on compact manifolds with finite measures `μ` and `ν`
with smooth positive densities, and let `P'` and `Q'` be their formal adjoints. Let
`T : H^m(M × N; E₀ ⊠ F₀ ⊕ E₁ ⊠ F₁) → L²(E₁ ⊠ F₀ ⊕ E₀ ⊠ F₁, μ × ν)` be a bounded operator with

`T (u₀ ⊠ v₀, u₁ ⊠ v₁) = (P u₀ ⊠ v₀ - u₁ ⊠ Q' v₁, u₀ ⊠ Q v₀ + P' u₁ ⊠ v₁)`

for smooth sections `u₀`, `v₀`, `u₁`, `v₁` of `E₀`, `F₀`, `E₁`, `F₁`. Then for every `δ > 0` there
is a classical pseudodifferential operator `X` of order `m` on `M × N` whose extension
`H^m → H⁰ = L²` is within `δ` of `T` in operator norm, and whose principal symbol is positive
relative to the uncut external product `A = A(σ_P, σ_P†, σ_Q, σ_Q†)`:
`0 < re ⟪A(p, ζ) w, σ_m(X)(p, ζ) w⟫` for every nonzero covector `ζ` and every `w ≠ 0`, for the
orthogonal sums of the Hermitian metrics. -/
theorem IsSectionClassicalElliptic.exists_norm_sub_lt_and_re_inner_uncut_pos
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hν : HasSmoothPositiveDensity (CoordinateSpace n') ν)
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hE₁ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₁ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₁ E₁)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ W₀ F₀)
    (hF₁ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₁ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ W₁ F₁) (hm : 0 < m)
    (hPe : IsSectionClassicalElliptic m P) (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, P' v x⟫_ℂ ∂μ)
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m) (hQe : IsSectionClassicalElliptic m Q)
    (hQQ' : ∀ u v, ∫ y, ⟪Q u y, v y⟫_ℂ ∂ν = ∫ y, ⟪u y, Q' v y⟫_ℂ ∂ν)
    (hψ : ∀ p, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 p = 1)
    (hρψ : ∀ i, ∀ z ∈ tsupport (ψ i), ρ i ((e i).symm z) = 1)
    (hφ : ∀ p, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 p = 1)
    (hθφ : ∀ j, ∀ z ∈ tsupport (φ j), θ j ((e' j).symm z) = 1)
    (T : sectionChartSobolevSpace he ψ t ρ hρ β m →L[ℂ]
      LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
        (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν))
    (hT : ∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
          ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
          HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯)
        (u₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (v₀ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₀, F₀⟯)
        (u₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) (v₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); W₁, F₁⟯),
      (∀ p, HermitianSum.toProd p (σ p) = ((u₀ p.1 ⊗ₜ[ℂ] v₀ p.2 : ExternalTensor ℂ E₀ F₀ p),
        (u₁ p.1 ⊗ₜ[ℂ] v₁ p.2 : ExternalTensor ℂ E₁ F₁ p))) →
      LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace he ψ t ρ hρ β m σ)) =
        WithLp.toLp 2
          (LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P u₀)) (ContMDiffSection.toLp 2 ν v₀) -
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₁) (ContMDiffSection.toLp 2 ν (Q' v₁)),
          LpSection.prodTmul (ContMDiffSection.toLp 2 μ u₀) (ContMDiffSection.toLp 2 ν (Q v₀)) +
            LpSection.prodTmul (ContMDiffSection.toLp 2 μ (P' u₁)) (ContMDiffSection.toLp 2 ν v₁)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ X : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
          ProjectiveTensor ℂ V₀ W₀ × ProjectiveTensor ℂ V₁ W₁,
          HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁)⟯ →ₗ[ℂ]
        Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n'));
          ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁,
          HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)⟯,
      X ∈ sectionClassicalPseudodifferentialOperators m ∧
      ‖(sectionChartSobolevSpaceZeroEquivLpSection (μ.prod ν) he' φ t' θ hθ β' (hμ.prod hν) hφ hθφ :
            sectionChartSobolevSpace he' φ t' θ hθ β' 0 →L[ℂ]
              LpSection ℂ (ProjectiveTensor ℂ V₁ W₀ × ProjectiveTensor ℂ V₀ W₁)
                (HermitianSum ℂ (ExternalTensor ℂ E₁ F₀) (ExternalTensor ℂ E₀ F₁)) 2 (μ.prod ν)) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ β he' φ t' θ hθ β' X m 0 - T‖ < δ ∧
      ∀ (p : M × N) (ζ : TangentSpace 𝓘(ℝ, CoordinateSpace (n + n')) p →L[ℝ] ℝ), ζ ≠ 0 →
        ∀ w : HermitianSum ℂ (ExternalTensor ℂ E₀ F₀) (ExternalTensor ℂ E₁ F₁) p, w ≠ 0 →
        0 < RCLike.re ⟪(HermitianSum.toProd p).symm
          (sectionUncutExternalProductCotangentSymbol (sectionClassicalPrincipalSymbol m P)
            (sectionSymbolAdjoint V₀ V₁ (sectionClassicalPrincipalSymbol m P))
            (sectionClassicalPrincipalSymbol m Q)
            (sectionSymbolAdjoint W₀ W₁ (sectionClassicalPrincipalSymbol m Q)) p ζ
            (HermitianSum.toProd p w)), sectionClassicalPrincipalSymbol m X p ζ w⟫_ℂ := by
  -- Chart and frame data of the four external products.
  choose N₀₀ c₀₀ ψ₀₀ ρ₀₀ hψ₀₀ hρ₀₀ hρψ₀₀ using
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace (n + n'))
      (M := M × N) (F := ProjectiveTensor ℂ V₀ W₀) (V := ExternalTensor ℂ E₀ F₀)
  choose N₁₁ c₁₁ ψ₁₁ ρ₁₁ hψ₁₁ hρ₁₁ hρψ₁₁ using
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace (n + n'))
      (M := M × N) (F := ProjectiveTensor ℂ V₁ W₁) (V := ExternalTensor ℂ E₁ F₁)
  choose N₁₀ c₁₀ ψ₁₀ ρ₁₀ hψ₁₀ hρ₁₀ hρψ₁₀ using
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace (n + n'))
      (M := M × N) (F := ProjectiveTensor ℂ V₁ W₀) (V := ExternalTensor ℂ E₁ F₀)
  choose N₀₁ c₀₁ ψ₀₁ ρ₀₁ hψ₀₁ hρ₀₁ hρψ₀₁ using
    exists_sum_cutoffPullback_eq_one_and_baseSet_cutoff (EM := CoordinateSpace (n + n'))
      (M := M × N) (F := ProjectiveTensor ℂ V₀ W₁) (V := ExternalTensor ℂ E₀ F₁)
  exact exists_norm_sub_lt_and_re_inner_uncut_pos_of_chartData hψ₀₀ hρψ₀₀ hψ₁₁ hρψ₁₁ hψ₁₀ hρψ₁₀ hψ₀₁
    hρψ₀₁ (hρ₀₀ := hρ₀₀) (β₀₀ := Module.finBasis ℂ _) (hρ₁₁ := hρ₁₁) (β₁₁ := Module.finBasis ℂ _)
    (hρ₁₀ := hρ₁₀) (β₁₀ := Module.finBasis ℂ _) (hρ₀₁ := hρ₀₁) (β₀₁ := Module.finBasis ℂ _)
    hμ hν hE₀ hE₁ hF₀ hF₁ hm hPe hP hPP' hQ hQe hQQ' hψ hρψ hφ hθφ T hT hδ

end TauCeti
