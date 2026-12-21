/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HermitianSum
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
public import TauCeti.MeasureTheory.Function.LpSection.HermitianSum

/-!
# Sobolev spaces of an orthogonal direct sum of Hermitian bundles

Let `M` be a compact manifold modelled on `ℝⁿ` and `E₁`, `E₂` smooth complex vector bundles over
`M` with finite-dimensional model fibres and Hermitian fibres, and `E₁ ⊕ E₂` their orthogonal direct
sum `TauCeti.HermitianSum ℂ E₁ E₂`. Read the Sobolev spaces `H^s(M; E₁ ⊕ E₂)`, `H^s(M; E₁)` and
`H^s(M; E₂)` (`TauCeti.sectionChartSobolevSpace`) through three independent choices of chart and
frame data whose chart cutoffs add up to `1`. This file shows that

`H^s(M; E₁ ⊕ E₂) ≃ H^s(M; E₁) × H^s(M; E₂)`

as Banach spaces, for every real order `s`, through the isomorphism sending the class of a smooth
section `u` to the pair of classes of its components `(u₁, u₂)`
(`TauCeti.sectionChartSobolevSpaceHermitianSumEquiv`). Its components are the extensions to the
Sobolev spaces of the projections `Γ(E₁ ⊕ E₂) → Γ(Eⱼ)`, and its inverse is the sum of the
extensions of the inclusions `Γ(Eⱼ) → Γ(E₁ ⊕ E₂)`; these are classical pseudodifferential
operators of order `0`
(`TauCeti.HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators` and its
analogues), so they act on every `H^s`. The isomorphism is not an isometry, since the chart
norms depend on the chart data. It is compatible with

* the inclusions `H^s ⊆ H^r` for `r ≤ s`
  (`TauCeti.sectionChartSobolevSpaceHermitianSumEquiv_sectionChartSobolevInclusion`);
* the unitary `L²(E₁ ⊕ E₂, μ) ≃ L²(E₁, μ) ⊕₂ L²(E₂, μ)` of `TauCeti.LpSection.hermitianSumEquiv`,
  for a measure `μ` with a smooth positive density and `s ≥ 0`, through the maps
  `H^s ⊆ H⁰ ≃ L²` of the three bundles
  (`TauCeti.hermitianSumEquiv_sectionChartSobolevToLpSection`);
* the extensions of classical pseudodifferential operators: an operator `P` of order `m` out of
  `Γ(E₁ ⊕ E₂)` acts on `H^s(M; E₁ ⊕ E₂)` as the sum of the operators `P ∘ inⱼ` on the two
  components
  (`TauCeti.sectionChartSobolevExtension_eq_add_sectionChartSobolevSpaceHermitianSumEquiv`),
  and an operator `P` into `Γ(E₁ ⊕ E₂)` has as components of its extension the extensions of
  `prⱼ ∘ P` (`TauCeti.sectionChartSobolevSpaceHermitianSumEquiv_sectionChartSobolevExtension`).
  Together these read the extension of an operator between two orthogonal sums as the `2 × 2`
  matrix of the extensions of its entries `prᵢ ∘ P ∘ inⱼ`.

The Hilbert-space operators built from elliptic operators on several bundles, such as Hermitian
dilations `[[0, P*], [P, 0]]` and the even-to-odd block of `D_P ⊗ 1 + Γ ⊗ D_Q` for two elliptic
operators `P` and `Q`, act on products of `L²` and Sobolev spaces of the summands, whereas
classical pseudodifferential operators and their equivariant indices are taken between the
orthogonal sums. These isomorphisms move bounded operators `H^s → L²` between the two descriptions,
and the matrix description above reduces estimates for the extension of a classical operator
between orthogonal sums, such as its distance to a block operator, to estimates for its entries.

## Main definitions

* `TauCeti.sectionChartSobolevSpaceHermitianSumEquiv`: the isomorphism
  `H^s(M; E₁ ⊕ E₂) ≃L[ℂ] H^s(M; E₁) × H^s(M; E₂)`.

## Main results

* `TauCeti.sectionChartSobolevSpaceHermitianSumEquiv_toSectionChartSobolevSpace`,
  `TauCeti.sectionChartSobolevSpaceHermitianSumEquiv_symm_toSectionChartSobolevSpace`: the
  isomorphism and its inverse on smooth sections.
* `TauCeti.sectionChartSobolevSpaceHermitianSumEquiv_sectionChartSobolevInclusion`: compatibility
  with the inclusions `H^s ⊆ H^r`.
* `TauCeti.hermitianSumEquiv_sectionChartSobolevToLpSection`: compatibility with
  `L²(E₁ ⊕ E₂, μ) ≃ L²(E₁, μ) ⊕₂ L²(E₂, μ)`.
* `TauCeti.sectionChartSobolevExtension_eq_add_sectionChartSobolevSpaceHermitianSumEquiv`,
  `TauCeti.sectionChartSobolevSpaceHermitianSumEquiv_sectionChartSobolevExtension`: extensions of
  operators out of and into an orthogonal sum.

## References

* M. E. Taylor, *Partial Differential Equations I*, 2nd ed., Springer, 2011, Chapter 4, §3
  (Sobolev spaces of sections of vector bundles over compact manifolds, defined through charts,
  local frames and a partition of unity).
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff Manifold Distributions

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V₁ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [FiniteDimensional ℂ V₁]
  {E₁ : M → Type*} [TopologicalSpace (TotalSpace V₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
  [∀ x, InnerProductSpace ℂ (E₁ x)] [FiberBundle V₁ E₁] [VectorBundle ℝ V₁ E₁]
  [VectorBundle ℂ V₁ E₁] [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : M → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
  [∀ x, InnerProductSpace ℂ (E₂ x)] [FiberBundle V₂ E₂] [VectorBundle ℝ V₂ E₂]
  [VectorBundle ℂ V₂ E₂] [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)]
  -- chart and frame data of `E₁ ⊕ E₂`
  {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
  (t : ι → Trivialization (V₁ × V₂) (π (V₁ × V₂) (HermitianSum ℂ E₁ E₂)))
  [∀ i, MemTrivializationAtlas (t i)] (ρ : ι → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet) (b : Module.Basis κ ℂ (V₁ × V₂))
  -- chart and frame data of `E₁`
  {ι₁ κ₁ : Type*} [Fintype ι₁] [Fintype κ₁] {e₁ : ι₁ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₁ : ∀ i, e₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ₁ : ∀ i, 𝓓(⟨(e₁ i).target, (e₁ i).open_target⟩, ℝ)) (t₁ : ι₁ → Trivialization V₁ (π V₁ E₁))
  [∀ i, MemTrivializationAtlas (t₁ i)] (ρ₁ : ι₁ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₁ : ∀ i, tsupport (ρ₁ i) ⊆ (t₁ i).baseSet) (b₁ : Module.Basis κ₁ ℂ V₁)
  -- chart and frame data of `E₂`
  {ι₂ κ₂ : Type*} [Fintype ι₂] [Fintype κ₂] {e₂ : ι₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  (he₂ : ∀ i, e₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
  (ψ₂ : ∀ i, 𝓓(⟨(e₂ i).target, (e₂ i).open_target⟩, ℝ)) (t₂ : ι₂ → Trivialization V₂ (π V₂ E₂))
  [∀ i, MemTrivializationAtlas (t₂ i)] (ρ₂ : ι₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
  (hρ₂ : ∀ i, tsupport (ρ₂ i) ⊆ (t₂ i).baseSet) (b₂ : Module.Basis κ₂ ℂ V₂)
  (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
  (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1)
  (hψ₁ : ∀ x, ∑ i, (e₁ i).cutoffPullback (he₁ i) (ψ₁ i) 1 x = 1)
  (hρψ₁ : ∀ i, ∀ y ∈ tsupport (ψ₁ i), ρ₁ i ((e₁ i).symm y) = 1)
  (hψ₂ : ∀ x, ∑ i, (e₂ i).cutoffPullback (he₂ i) (ψ₂ i) 1 x = 1)
  (hρψ₂ : ∀ i, ∀ y ∈ tsupport (ψ₂ i), ρ₂ i ((e₂ i).symm y) = 1)

/-- The projection `Γ(E₁ ⊕ E₂) → Γ(E₁)`. -/
local notation "pr₁" => HermitianSum.fstLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞

/-- The projection `Γ(E₁ ⊕ E₂) → Γ(E₂)`. -/
local notation "pr₂" => HermitianSum.sndLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞

/-- The inclusion `Γ(E₁) → Γ(E₁ ⊕ E₂)`. -/
local notation "in₁" => HermitianSum.inlLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞

/-- The inclusion `Γ(E₂) → Γ(E₁ ⊕ E₂)`. -/
local notation "in₂" => HermitianSum.inrLinearMap E₁ E₂ V₁ V₂ 𝓘(ℝ, CoordinateSpace n) ∞

/-! ### The isomorphism -/

include hψ hρψ in
/-- The extension of the projection `Γ(E₁ ⊕ E₂) → Γ(E₁)` acts on smooth sections as the
projection. -/
private theorem sectionChartSobolevExtension_fstLinearMap_toSectionChartSobolevSpace (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) :
    sectionChartSobolevExtension he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ pr₁ s s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s (pr₁ u) :=
  sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
    HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators hψ hρψ
    (sub_zero s).ge u

include hψ hρψ in
/-- The extension of the projection `Γ(E₁ ⊕ E₂) → Γ(E₂)` acts on smooth sections as the
projection. -/
private theorem sectionChartSobolevExtension_sndLinearMap_toSectionChartSobolevSpace (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) :
    sectionChartSobolevExtension he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ pr₂ s s
        (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s (pr₂ u) :=
  sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
    HermitianSum.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators hψ hρψ
    (sub_zero s).ge u

include hψ₁ hρψ₁ in
/-- The extension of the inclusion `Γ(E₁) → Γ(E₁ ⊕ E₂)` acts on smooth sections as the
inclusion. -/
private theorem sectionChartSobolevExtension_inlLinearMap_toSectionChartSobolevSpace (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) :
    sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he ψ t ρ hρ b in₁ s s
        (toSectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s (in₁ u) :=
  sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
    HermitianSum.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators hψ₁ hρψ₁
    (sub_zero s).ge u

include hψ₂ hρψ₂ in
/-- The extension of the inclusion `Γ(E₂) → Γ(E₁ ⊕ E₂)` acts on smooth sections as the
inclusion. -/
private theorem sectionChartSobolevExtension_inrLinearMap_toSectionChartSobolevSpace (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯) :
    sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he ψ t ρ hρ b in₂ s s
        (toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s u) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s (in₂ u) :=
  sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem
    HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators hψ₂ hρψ₂
    (sub_zero s).ge u

/-- The pair of the extensions of the projections, `H^s(M; E₁ ⊕ E₂) → H^s(M; E₁) × H^s(M; E₂)`. -/
local notation "𝒫" s => ContinuousLinearMap.prod
  (sectionChartSobolevExtension he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ pr₁ s s)
  (sectionChartSobolevExtension he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ pr₂ s s)

/-- The sum of the extensions of the inclusions, `H^s(M; E₁) × H^s(M; E₂) → H^s(M; E₁ ⊕ E₂)`. -/
local notation "𝒮" s => ContinuousLinearMap.coprod
  (sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he ψ t ρ hρ b in₁ s s)
  (sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he ψ t ρ hρ b in₂ s s)

include hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ in
/-- The components of the sum of the extensions of the inclusions are the identity: on smooth
sections, the components of `in₁ u₁` are `(u₁, 0)` and those of `in₂ u₂` are `(0, u₂)`. -/
private theorem prod_comp_coprod (s : ℝ) : (𝒫 s).comp (𝒮 s) = .id ℂ _ := by
  refine ContinuousLinearMap.prod_ext (LinearMap.rangeClosure_ext _ fun u ↦ ?_)
    (LinearMap.rangeClosure_ext _ fun u ↦ ?_) <;>
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, map_zero, add_zero, zero_add,
    sectionChartSobolevExtension_inlLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁
      hρ₁ b₁ hψ₁ hρψ₁,
    sectionChartSobolevExtension_inrLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂
      hρ₂ b₂ hψ₂ hρψ₂,
    sectionChartSobolevExtension_fstLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁
      hρ₁ b₁ hψ hρψ,
    sectionChartSobolevExtension_sndLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂
      hρ₂ b₂ hψ hρψ, HermitianSum.fstLinearMap_inlLinearMap, HermitianSum.sndLinearMap_inlLinearMap,
    HermitianSum.fstLinearMap_inrLinearMap, HermitianSum.sndLinearMap_inrLinearMap]

include hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ in
/-- The sum of the extensions of the inclusions inverts the pair of the extensions of the
projections: on smooth sections, `in₁ (pr₁ u) + in₂ (pr₂ u) = u`. -/
private theorem coprod_comp_prod (s : ℝ) : (𝒮 s).comp (𝒫 s) = .id ℂ _ :=
  LinearMap.rangeClosure_ext _ fun u ↦ by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      sectionChartSobolevExtension_fstLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₁ ψ₁ t₁
        ρ₁ hρ₁ b₁ hψ hρψ,
      sectionChartSobolevExtension_sndLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₂ ψ₂ t₂
        ρ₂ hρ₂ b₂ hψ hρψ,
      sectionChartSobolevExtension_inlLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₁ ψ₁ t₁
        ρ₁ hρ₁ b₁ hψ₁ hρψ₁,
      sectionChartSobolevExtension_inrLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₂ ψ₂ t₂
        ρ₂ hρ₂ b₂ hψ₂ hρψ₂, ← map_add,
      HermitianSum.inlLinearMap_fstLinearMap_add_inrLinearMap_sndLinearMap]

/-- **The Sobolev spaces of an orthogonal direct sum.** For chart and frame data of `E₁ ⊕ E₂`,
`E₁` and `E₂` whose chart cutoffs add up to `1`, with each `ρᵢ` equal to `1` on `eᵢ⁻¹(supp ψᵢ)`,
the Sobolev space `H^s(M; E₁ ⊕ E₂)` is isomorphic as a Banach space to
`H^s(M; E₁) × H^s(M; E₂)`, for every real `s`: the class of a smooth section is sent to the pair
of classes of its components
(`TauCeti.sectionChartSobolevSpaceHermitianSumEquiv_toSectionChartSobolevSpace`), and a pair of
classes of smooth sections `(u₁, u₂)` to the class of the section `(u₁, u₂)` of the sum
(`TauCeti.sectionChartSobolevSpaceHermitianSumEquiv_symm_toSectionChartSobolevSpace`). -/
def sectionChartSobolevSpaceHermitianSumEquiv (s : ℝ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s ≃L[ℂ]
      sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s ×
        sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s :=
  .ofContinuousLinearMap (𝒫 s) (𝒮 s)
    (prod_comp_coprod he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂
      hρψ₂ s)
    (coprod_comp_prod he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂
      hρψ₂ s)

/-- The isomorphism `H^s(M; E₁ ⊕ E₂) ≃ H^s(M; E₁) × H^s(M; E₂)` is the pair of the extensions of
the projections `Γ(E₁ ⊕ E₂) → Γ(Eⱼ)`. -/
theorem sectionChartSobolevSpaceHermitianSumEquiv_apply (s : ℝ)
    (w : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂
        b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w =
      (sectionChartSobolevExtension he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ pr₁ s s w,
        sectionChartSobolevExtension he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ pr₂ s s w) :=
  (rfl)

/-- The inverse of the isomorphism `H^s(M; E₁ ⊕ E₂) ≃ H^s(M; E₁) × H^s(M; E₂)` is the sum of the
extensions of the inclusions `Γ(Eⱼ) → Γ(E₁ ⊕ E₂)`. -/
theorem sectionChartSobolevSpaceHermitianSumEquiv_symm_apply (s : ℝ)
    (w : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s ×
      sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s) :
    (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂
        b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s).symm w =
      sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he ψ t ρ hρ b in₁ s s w.1 +
        sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he ψ t ρ hρ b in₂ s s w.2 :=
  (rfl)

/-- The isomorphism `H^s(M; E₁ ⊕ E₂) ≃ H^s(M; E₁) × H^s(M; E₂)` sends the class of a smooth
section to the pair of classes of its components. -/
@[simp]
theorem sectionChartSobolevSpaceHermitianSumEquiv_toSectionChartSobolevSpace (s : ℝ)
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) :
    sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂
        b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s (toSectionChartSobolevSpace he ψ t ρ hρ b s u) =
      (toSectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s (pr₁ u),
        toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s (pr₂ u)) := by
  rw [sectionChartSobolevSpaceHermitianSumEquiv_apply,
    sectionChartSobolevExtension_fstLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₁ ψ₁ t₁
      ρ₁ hρ₁ b₁ hψ hρψ,
    sectionChartSobolevExtension_sndLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₂ ψ₂ t₂
      ρ₂ hρ₂ b₂ hψ hρψ]

/-- The inverse of the isomorphism `H^s(M; E₁ ⊕ E₂) ≃ H^s(M; E₁) × H^s(M; E₂)` sends a pair of
classes of smooth sections `(u₁, u₂)` to the class of the section `(u₁, u₂)` of the sum. -/
@[simp]
theorem sectionChartSobolevSpaceHermitianSumEquiv_symm_toSectionChartSobolevSpace (s : ℝ)
    (u₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) (u₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯) :
    (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂
        b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s).symm
        (toSectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s u₁,
          toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s u₂) =
      toSectionChartSobolevSpace he ψ t ρ hρ b s (in₁ u₁ + in₂ u₂) := by
  rw [sectionChartSobolevSpaceHermitianSumEquiv_symm_apply,
    sectionChartSobolevExtension_inlLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₁ ψ₁ t₁
      ρ₁ hρ₁ b₁ hψ₁ hρψ₁,
    sectionChartSobolevExtension_inrLinearMap_toSectionChartSobolevSpace he ψ t ρ hρ b he₂ ψ₂ t₂
      ρ₂ hρ₂ b₂ hψ₂ hρψ₂, map_add]

/-- **Compatibility with the inclusions.** For `r ≤ s`, the isomorphisms
`H^s(M; E₁ ⊕ E₂) ≃ H^s(M; E₁) × H^s(M; E₂)` and `H^r(M; E₁ ⊕ E₂) ≃ H^r(M; E₁) × H^r(M; E₂)`
intertwine the inclusion `H^s(M; E₁ ⊕ E₂) ⊆ H^r(M; E₁ ⊕ E₂)` with the inclusions of the two
factors. -/
theorem sectionChartSobolevSpaceHermitianSumEquiv_sectionChartSobolevInclusion {r s : ℝ}
    (h : r ≤ s) (w : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂
        b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ r (sectionChartSobolevInclusion he ψ t ρ hρ b h w) =
      Prod.map (sectionChartSobolevInclusion he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ h)
        (sectionChartSobolevInclusion he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ h)
        (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂
          hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w) := by
  refine (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b s).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  simp

/-! ### Compatibility with `L²` -/

section L2

variable [CompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  (μ : Measure M) [IsFiniteMeasure μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
  [ContinuousFiberNorm V₁ E₁] [ContinuousFiberNorm V₂ E₂]

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ V₁] [FiniteDimensional ℂ V₂]
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n)] in
/-- The unitary `L²(E₁ ⊕ E₂, μ) ≃ L²(E₁, μ) ⊕₂ L²(E₂, μ)` sends the class of a smooth section to
the pair of classes of its components. -/
private theorem hermitianSumEquiv_toLp
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯) :
    LpSection.hermitianSumEquiv (ContMDiffSection.toLp 2 μ u) =
      WithLp.toLp 2 (ContMDiffSection.toLp 2 μ (pr₁ u), ContMDiffSection.toLp 2 μ (pr₂ u)) := by
  rw [← LinearIsometryEquiv.eq_symm_apply]
  refine LpSection.ext _ _ ?_
  filter_upwards [LpSection.coeFn_hermitianSumEquiv_symm (WithLp.toLp 2
      (ContMDiffSection.toLp 2 μ (pr₁ u), ContMDiffSection.toLp 2 μ (pr₂ u))),
    ContMDiffSection.coeFn_toLp 2 μ u, ContMDiffSection.coeFn_toLp 2 μ (pr₁ u),
    ContMDiffSection.coeFn_toLp 2 μ (pr₂ u)] with x h hu hu₁ hu₂
  rw [h, hu, WithLp.toLp_fst, WithLp.toLp_snd, hu₁, hu₂, HermitianSum.fstLinearMap_apply,
    HermitianSum.sndLinearMap_apply, Prod.mk.eta, LinearEquiv.symm_apply_apply]

/-- **Compatibility with `L²`.** For a finite measure `μ` with a smooth positive density and
`s ≥ 0`, the isomorphism `H^s(M; E₁ ⊕ E₂) ≃ H^s(M; E₁) × H^s(M; E₂)` is compatible with the unitary
`L²(E₁ ⊕ E₂, μ) ≃ L²(E₁, μ) ⊕₂ L²(E₂, μ)` (`TauCeti.LpSection.hermitianSumEquiv`) through the maps
`H^s ⊆ H⁰ ≃ L²` (`TauCeti.sectionChartSobolevToLpSection`) of the three bundles. -/
theorem hermitianSumEquiv_sectionChartSobolevToLpSection {s : ℝ} (hs : 0 ≤ s)
    (w : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    LpSection.hermitianSumEquiv (sectionChartSobolevToLpSection μ he ψ t ρ hρ b hμ hψ hρψ hs w) =
      WithLp.toLp 2
        (sectionChartSobolevToLpSection μ he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ hμ hψ₁ hρψ₁ hs
          (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂
            ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).1,
        sectionChartSobolevToLpSection μ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hμ hψ₂ hρψ₂ hs
          (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂
            ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).2) := by
  refine (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b s).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  simp only [sectionChartSobolevToLpSection_toSectionChartSobolevSpace,
    sectionChartSobolevSpaceHermitianSumEquiv_toSectionChartSobolevSpace, hermitianSumEquiv_toLp]

end L2

/-! ### Extensions of operators out of and into an orthogonal sum -/

section Extension

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ι' → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis κ' ℂ W} {m s q : ℝ}

/-- **Operators out of an orthogonal sum.** Let `P : Γ(E₁ ⊕ E₂) → Γ(F)` be a classical
pseudodifferential operator of order `m` and `q ≤ s - m`. On `H^s(M; E₁ ⊕ E₂)`, read as
`H^s(M; E₁) × H^s(M; E₂)` through `TauCeti.sectionChartSobolevSpaceHermitianSumEquiv`, the extension
of `P` to `H^s → H^q` is the sum of the extensions of `P ∘ in₁` and `P ∘ in₂` on the two
components. -/
theorem sectionChartSobolevExtension_eq_add_sectionChartSobolevSpaceHermitianSumEquiv
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hq : q ≤ s - m)
    (w : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s q w =
      sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he' φ t' χ hχ b' (P ∘ₗ in₁) s q
          (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂
            ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).1 +
        sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he' φ t' χ hχ b' (P ∘ₗ in₂) s q
          (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂
            ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).2 := by
  have h₁ : P ∘ₗ in₁ ∈ sectionClassicalPseudodifferentialOperators m := by
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators hP
      HermitianSum.inlLinearMap_mem_sectionClassicalPseudodifferentialOperators
  have h₂ : P ∘ₗ in₂ ∈ sectionClassicalPseudodifferentialOperators m := by
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators hP
      HermitianSum.inrLinearMap_mem_sectionClassicalPseudodifferentialOperators
  -- On smooth sections this is `P u = P (in₁ (pr₁ u)) + P (in₂ (pr₂ u))`.
  refine (denseRange_toSectionChartSobolevSpace he ψ t ρ hρ b s).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [sectionChartSobolevSpaceHermitianSumEquiv_toSectionChartSobolevSpace,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hψ hρψ hq,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem h₁ hψ₁ hρψ₁ hq,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem h₂ hψ₂ hρψ₂ hq, ← map_add,
    LinearMap.comp_apply, LinearMap.comp_apply, ← map_add,
    HermitianSum.inlLinearMap_fstLinearMap_add_inrLinearMap_sndLinearMap]

/-- **Operators into an orthogonal sum.** Let `P : Γ(F) → Γ(E₁ ⊕ E₂)` be a classical
pseudodifferential operator of order `m` and `q ≤ s - m`. Read in `H^q(M; E₁) × H^q(M; E₂)` through
`TauCeti.sectionChartSobolevSpaceHermitianSumEquiv`, the extension of `P` to `H^s → H^q` has as
components the extensions of `pr₁ ∘ P` and `pr₂ ∘ P`. -/
theorem sectionChartSobolevSpaceHermitianSumEquiv_sectionChartSobolevExtension
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hφ : ∀ x, ∑ j, (e' j).cutoffPullback (he' j) (φ j) 1 x = 1)
    (hχφ : ∀ j, ∀ y ∈ tsupport (φ j), χ j ((e' j).symm y) = 1) (hq : q ≤ s - m)
    (w : sectionChartSobolevSpace he' φ t' χ hχ b' s) :
    sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂
        b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ q
        (sectionChartSobolevExtension he' φ t' χ hχ b' he ψ t ρ hρ b P s q w) =
      (sectionChartSobolevExtension he' φ t' χ hχ b' he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ (pr₁ ∘ₗ P) s q w,
        sectionChartSobolevExtension he' φ t' χ hχ b' he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ (pr₂ ∘ₗ P) s q w) := by
  have h₁ : pr₁ ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators m := by
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators
      HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators hP
  have h₂ : pr₂ ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators m := by
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators
      HermitianSum.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators hP
  refine (denseRange_toSectionChartSobolevSpace he' φ t' χ hχ b' s).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun u ↦ ?_
  rw [sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem hP hφ hχφ hq,
    sectionChartSobolevSpaceHermitianSumEquiv_toSectionChartSobolevSpace,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem h₁ hφ hχφ hq,
    sectionChartSobolevExtension_toSectionChartSobolevSpace_of_mem h₂ hφ hχφ hq,
    LinearMap.comp_apply, LinearMap.comp_apply]

end Extension

end TauCeti
