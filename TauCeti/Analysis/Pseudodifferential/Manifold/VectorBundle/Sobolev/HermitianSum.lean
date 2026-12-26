/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.HermitianSum
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.L2
public import TauCeti.MeasureTheory.Function.LpSection.HermitianSum.ContMDiff
import TauCeti.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.Normed.Operator.ContinuousLinearEquiv.Comp
import TauCeti.Analysis.Normed.Operator.Prod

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

**Block operators into `L²`.** Four bounded operators `Tᵢⱼ : H^s(M; Eⱼ) → L²(Fᵢ, μ)` into the `L²`
spaces of Hermitian bundles `F₁`, `F₂` form a block operator
`[[T₁₁, T₁₂], [T₂₁, T₂₂]] : H^s(M; E₁ ⊕ E₂) → L²(F₁ ⊕ F₂, μ)`
(`TauCeti.sectionChartSobolevHermitianSumBlock`), which is additive in its entries and whose norm is
at most the sum of the norms of the entries times the norm `‖V‖` of the isomorphism
`V : H^s(M; E₁ ⊕ E₂) ≃ H^s(M; E₁) × H^s(M; E₂)`
(`TauCeti.norm_sectionChartSobolevHermitianSumBlock_le`). Every bounded operator
`H^s(M; E₁ ⊕ E₂) → L²(F₁ ⊕ F₂, μ)` is the block operator of its entries
(`TauCeti.sectionChartSobolevHermitianSumBlock_entries`). The extension
`H^s(M; E₁ ⊕ E₂) → H⁰(M; F₁ ⊕ F₂)` of a classical operator `P : Γ(E₁ ⊕ E₂) → Γ(F₁ ⊕ F₂)` of order
`m ≤ s`, read in `L²(F₁ ⊕ F₂, μ)`, is the block operator of the extensions of its entries
`prᵢ ∘ P ∘ inⱼ`, read in `L²(Fᵢ, μ)`
(`TauCeti.comp_sectionChartSobolevExtension_eq_sectionChartSobolevHermitianSumBlock`). Hence the
distance from `P` to a block operator `[[Tᵢⱼ]]` in operator norm `H^s → L²` is at most `‖V‖` times
the sum of the distances from the entries of `P` to the `Tᵢⱼ`
(`TauCeti.norm_comp_sectionChartSobolevExtension_sub_sectionChartSobolevHermitianSumBlock_le`).
The constant `‖V‖` depends only on `s` and the chart and frame data of `E₁ ⊕ E₂`, `E₁` and `E₂`, so
approximating each entry of a block operator by classical operators, in operator norm
`H^s → L²`, approximates the block operator by the classical operator with these entries
(`exists_norm_comp_sectionChartSobolevExtension_sub_sectionChartSobolevHermitianSumBlock_lt`,
in the namespace `TauCeti`). For instance, approximating the even-to-odd block of
`D_P ⊗ 1 + Γ ⊗ D_Q`, whose four entries act between the summands, by classical operators between the
orthogonal sums reduces to approximating its entries.

In particular every bounded operator `T : H^s(M; E₁ ⊕ E₂) → L²(F₁ ⊕ F₂, μ)` has entries, read as
operators `Aᵢⱼ : H^s(M; Eⱼ) → H⁰(M; Fᵢ)`, such that `Aᵢⱼ` sends the class of a smooth section `u`
of `Eⱼ` to the class of a smooth section `v` of `Fᵢ` whenever the `i`-th component of `T` on the
class of `inⱼ u` is the class of `v`, and a classical operator whose entries are close enough to
the `Aᵢⱼ` is close to `T`
(`TauCeti.exists_entries_forall_norm_comp_sectionChartSobolevExtension_sub_lt`).

## Main definitions

* `TauCeti.sectionChartSobolevSpaceHermitianSumEquiv`: the isomorphism
  `H^s(M; E₁ ⊕ E₂) ≃L[ℂ] H^s(M; E₁) × H^s(M; E₂)`.
* `TauCeti.sectionChartSobolevHermitianSumBlock`: the block operator
  `[[T₁₁, T₁₂], [T₂₁, T₂₂]] : H^s(M; E₁ ⊕ E₂) → L²(F₁ ⊕ F₂, μ)`.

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
* `TauCeti.sectionChartSobolevHermitianSumBlock_entries`: a bounded operator between orthogonal
  sums is the block operator of its entries.
* `TauCeti.hermitianSumEquiv_sectionChartSobolevHermitianSumBlock_inlLinearMap`,
  `TauCeti.hermitianSumEquiv_sectionChartSobolevHermitianSumBlock_inrLinearMap`: the columns of a
  block operator on classes of smooth sections.
* `TauCeti.norm_sectionChartSobolevHermitianSumBlock_le`: the norm of a block operator.
* `TauCeti.comp_sectionChartSobolevExtension_eq_sectionChartSobolevHermitianSumBlock`: a classical
  operator between orthogonal sums is the block operator of its entries.
* `TauCeti.norm_comp_sectionChartSobolevExtension_sub_sectionChartSobolevHermitianSumBlock_le`: the
  distance from a classical operator between orthogonal sums to a block operator is controlled by
  the distances of the entries.
* `exists_norm_comp_sectionChartSobolevExtension_sub_sectionChartSobolevHermitianSumBlock_lt`,
  in the namespace `TauCeti`: approximations of the entries give approximations of a block operator.
* `TauCeti.exists_entries_forall_norm_comp_sectionChartSobolevExtension_sub_lt`: approximating an
  operator between orthogonal sums by classical operators through its entries.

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

include hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ in
/-- The components of the sum of the extensions of the inclusions are the identity: on smooth
sections, the components of `in₁ u₁` are `(u₁, 0)` and those of `in₂ u₂` are `(0, u₂)`. -/
private theorem prod_comp_coprod (s : ℝ) :
    ((sectionChartSobolevExtension he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ pr₁ s s).prod
      (sectionChartSobolevExtension he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ pr₂ s s)).comp
      ((sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he ψ t ρ hρ b in₁ s s).coprod
        (sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he ψ t ρ hρ b in₂ s s)) = .id ℂ _ := by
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
private theorem coprod_comp_prod (s : ℝ) :
    ((sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he ψ t ρ hρ b in₁ s s).coprod
      (sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he ψ t ρ hρ b in₂ s s)).comp
      ((sectionChartSobolevExtension he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ pr₁ s s).prod
        (sectionChartSobolevExtension he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ pr₂ s s)) = .id ℂ _ :=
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
  .ofContinuousLinearMap
    ((sectionChartSobolevExtension he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ pr₁ s s).prod
      (sectionChartSobolevExtension he ψ t ρ hρ b he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ pr₂ s s))
    ((sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he ψ t ρ hρ b in₁ s s).coprod
      (sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he ψ t ρ hρ b in₂ s s))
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
    sectionChartSobolevSpaceHermitianSumEquiv_toSectionChartSobolevSpace,
    LpSection.hermitianSumEquiv_toLp]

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

/-! ### Block operators into `L²` -/

section Block

variable [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] (μ : Measure M)
  {W₁ : Type*} [NormedAddCommGroup W₁] [NormedSpace ℂ W₁]
  {F₁ : M → Type*} [TopologicalSpace (TotalSpace W₁ F₁)] [∀ x, NormedAddCommGroup (F₁ x)]
  [∀ x, InnerProductSpace ℂ (F₁ x)] [FiberBundle W₁ F₁] [VectorBundle ℂ W₁ F₁]
  [ContinuousFiberNorm W₁ F₁]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂]
  {F₂ : M → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ x, NormedAddCommGroup (F₂ x)]
  [∀ x, InnerProductSpace ℂ (F₂ x)] [FiberBundle W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContinuousFiberNorm W₂ F₂]
  {s : ℝ}

include hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ in
/-- **Block operators from the Sobolev spaces of an orthogonal direct sum into `L²`.** For bounded
operators `Tᵢⱼ : H^s(M; Eⱼ) → L²(Fᵢ, μ)`, the operator
`[[T₁₁, T₁₂], [T₂₁, T₂₂]] : H^s(M; E₁ ⊕ E₂) → L²(F₁ ⊕ F₂, μ)` which sends `w`, with components
`(w₁, w₂)` in `H^s(M; E₁) × H^s(M; E₂)` (`TauCeti.sectionChartSobolevSpaceHermitianSumEquiv`), to
the section of `F₁ ⊕ F₂` with components `T₁₁ w₁ + T₁₂ w₂` and `T₂₁ w₁ + T₂₂ w₂`
(`TauCeti.hermitianSumEquiv_sectionChartSobolevHermitianSumBlock`). -/
def sectionChartSobolevHermitianSumBlock
    (T₁₁ : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s →L[ℂ] LpSection ℂ W₁ F₁ 2 μ)
    (T₁₂ : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s →L[ℂ] LpSection ℂ W₁ F₁ 2 μ)
    (T₂₁ : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s →L[ℂ] LpSection ℂ W₂ F₂ 2 μ)
    (T₂₂ : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s →L[ℂ] LpSection ℂ W₂ F₂ 2 μ) :
    sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      LpSection ℂ (W₁ × W₂) (HermitianSum ℂ F₁ F₂) 2 μ :=
  (LpSection.hermitianSumEquiv (𝕜 := ℂ) (V₁ := W₁) (V₂ := W₂) (E₁ := F₁) (E₂ := F₂)
      (μ := μ)).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    ((WithLp.prodContinuousLinearEquiv 2 ℂ (LpSection ℂ W₁ F₁ 2 μ)
        (LpSection ℂ W₂ F₂ 2 μ)).symm :
      LpSection ℂ W₁ F₁ 2 μ × LpSection ℂ W₂ F₂ 2 μ →L[ℂ] _) ∘L
      ((T₁₁.coprod T₁₂).prod (T₂₁.coprod T₂₂)) ∘L
        (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂
          hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s :
          sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
            sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s ×
              sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s)

variable
  {T₁₁ T₁₁' : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s →L[ℂ] LpSection ℂ W₁ F₁ 2 μ}
  {T₁₂ T₁₂' : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s →L[ℂ] LpSection ℂ W₁ F₁ 2 μ}
  {T₂₁ T₂₁' : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s →L[ℂ] LpSection ℂ W₂ F₂ 2 μ}
  {T₂₂ T₂₂' : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s →L[ℂ] LpSection ℂ W₂ F₂ 2 μ}

/-- The block operator `[[T₁₁, T₁₂], [T₂₁, T₂₂]]` sends `w` to the section of `F₁ ⊕ F₂` with
components `T₁₁ w₁ + T₁₂ w₂` and `T₂₁ w₁ + T₂₂ w₂`, for the components `(w₁, w₂)` of `w`. -/
theorem sectionChartSobolevHermitianSumBlock_apply (w : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ
        hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁ T₁₂ T₂₁ T₂₂ w =
      LpSection.hermitianSumEquiv.symm (WithLp.toLp 2
        (T₁₁ (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂
            t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).1 +
          T₁₂ (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂
            t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).2,
        T₂₁ (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂
            t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).1 +
          T₂₂ (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂
            t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).2)) :=
  (rfl)

/-- Read in `L²(F₁, μ) ⊕₂ L²(F₂, μ)` (`TauCeti.LpSection.hermitianSumEquiv`), the block operator
`[[T₁₁, T₁₂], [T₂₁, T₂₂]]` sends `w` to `(T₁₁ w₁ + T₁₂ w₂, T₂₁ w₁ + T₂₂ w₂)`, for the components
`(w₁, w₂)` of `w`. -/
@[simp]
theorem hermitianSumEquiv_sectionChartSobolevHermitianSumBlock
    (w : sectionChartSobolevSpace he ψ t ρ hρ b s) :
    LpSection.hermitianSumEquiv (sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁
        hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁ T₁₂ T₂₁ T₂₂ w) =
      WithLp.toLp 2
        (T₁₁ (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂
            t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).1 +
          T₁₂ (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂
            t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).2,
        T₂₁ (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂
            t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).1 +
          T₂₂ (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂
            t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s w).2) := by
  rw [sectionChartSobolevHermitianSumBlock_apply, LinearIsometryEquiv.apply_symm_apply]

/-- On the class of a section `(u, 0)` with `u ∈ Γ(E₁)`, the block operator
`[[T₁₁, T₁₂], [T₂₁, T₂₂]]` is the first column `(T₁₁ [u], T₂₁ [u])`. -/
theorem hermitianSumEquiv_sectionChartSobolevHermitianSumBlock_inlLinearMap
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯) :
    LpSection.hermitianSumEquiv (sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁
        hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁ T₁₂ T₂₁ T₂₂
        (toSectionChartSobolevSpace he ψ t ρ hρ b s (in₁ u))) =
      WithLp.toLp 2 (T₁₁ (toSectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s u),
        T₂₁ (toSectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s u)) := by
  simp [hermitianSumEquiv_sectionChartSobolevHermitianSumBlock]

/-- On the class of a section `(0, u)` with `u ∈ Γ(E₂)`, the block operator
`[[T₁₁, T₁₂], [T₂₁, T₂₂]]` is the second column `(T₁₂ [u], T₂₂ [u])`. -/
theorem hermitianSumEquiv_sectionChartSobolevHermitianSumBlock_inrLinearMap
    (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯) :
    LpSection.hermitianSumEquiv (sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁
        hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁ T₁₂ T₂₁ T₂₂
        (toSectionChartSobolevSpace he ψ t ρ hρ b s (in₂ u))) =
      WithLp.toLp 2 (T₁₂ (toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s u),
        T₂₂ (toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s u)) := by
  simp [hermitianSumEquiv_sectionChartSobolevHermitianSumBlock]

/-- The block operator is additive in its entries. -/
theorem sectionChartSobolevHermitianSumBlock_add :
    sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ
        hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ (T₁₁ + T₁₁') (T₁₂ + T₁₂') (T₂₁ + T₂₁') (T₂₂ + T₂₂') =
      sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂
          hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁ T₁₂ T₂₁ T₂₂ +
        sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂
          hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁' T₁₂' T₂₁' T₂₂' := by
  ext1 w
  refine LpSection.hermitianSumEquiv.injective ?_
  simp only [add_apply, map_add,
    hermitianSumEquiv_sectionChartSobolevHermitianSumBlock, ← WithLp.toLp_add, Prod.mk_add_mk]
  congr 2 <;> abel

/-- The block operator commutes with subtraction of the entries. -/
theorem sectionChartSobolevHermitianSumBlock_sub :
    sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ
        hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ (T₁₁ - T₁₁') (T₁₂ - T₁₂') (T₂₁ - T₂₁') (T₂₂ - T₂₂') =
      sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂
          hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁ T₁₂ T₂₁ T₂₂ -
        sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂
          hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁' T₁₂' T₂₁' T₂₂' := by
  ext1 w
  refine LpSection.hermitianSumEquiv.injective ?_
  simp only [sub_apply, map_sub,
    hermitianSumEquiv_sectionChartSobolevHermitianSumBlock, ← WithLp.toLp_sub, Prod.mk_sub_mk]
  congr 2 <;> abel

/-- **Bounded operators between orthogonal sums are block operators.** Every bounded operator
`T : H^s(M; E₁ ⊕ E₂) → L²(F₁ ⊕ F₂, μ)` is the block operator of its entries: the entry
`H^s(M; Eⱼ) → L²(Fᵢ, μ)` includes `H^s(M; Eⱼ)` in `H^s(M; E₁) × H^s(M; E₂) ≃ H^s(M; E₁ ⊕ E₂)`,
applies `T` and takes the component in `L²(Fᵢ, μ)`. -/
theorem sectionChartSobolevHermitianSumBlock_entries
    (T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      LpSection ℂ (W₁ × W₂) (HermitianSum ℂ F₁ F₂) 2 μ) :
    letI V := sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂
      ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s
    letI L : LpSection ℂ (W₁ × W₂) (HermitianSum ℂ F₁ F₂) 2 μ →L[ℂ]
        WithLp 2 (LpSection ℂ W₁ F₁ 2 μ × LpSection ℂ W₂ F₂ 2 μ) :=
      LpSection.hermitianSumEquiv.toContinuousLinearEquiv.toContinuousLinearMap
    sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ
        hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ
        (WithLp.fstL 2 ℂ _ _ ∘L L ∘L T ∘L V.symm.toContinuousLinearMap ∘L .inl ℂ _ _)
        (WithLp.fstL 2 ℂ _ _ ∘L L ∘L T ∘L V.symm.toContinuousLinearMap ∘L .inr ℂ _ _)
        (WithLp.sndL 2 ℂ _ _ ∘L L ∘L T ∘L V.symm.toContinuousLinearMap ∘L .inl ℂ _ _)
        (WithLp.sndL 2 ℂ _ _ ∘L L ∘L T ∘L V.symm.toContinuousLinearMap ∘L .inr ℂ _ _) = T := by
  ext1 w
  refine LpSection.hermitianSumEquiv.injective ?_
  rw [hermitianSumEquiv_sectionChartSobolevHermitianSumBlock]
  set V := sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂
    hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s
  -- `w` is the sum of the inclusions of its two components.
  have hw : V.symm ((V w).1, 0) + V.symm (0, (V w).2) = w := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, V.symm_apply_apply]
  conv_rhs => rw [← hw, map_add, map_add]
  exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))

/-- **The norm of a block operator.** The norm of `[[T₁₁, T₁₂], [T₂₁, T₂₂]]` is at most the sum of
the norms of its entries, times the norm of the isomorphism
`H^s(M; E₁ ⊕ E₂) ≃ H^s(M; E₁) × H^s(M; E₂)`, which depends only on the chart and frame data of the
three bundles and on `s`. -/
theorem norm_sectionChartSobolevHermitianSumBlock_le :
    ‖sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ
        hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁ T₁₂ T₂₁ T₂₂‖ ≤
      ‖(sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂
          hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s :
          sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
            sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s ×
              sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s)‖ *
        (‖T₁₁‖ + ‖T₁₂‖ + ‖T₂₁‖ + ‖T₂₂‖) := by
  set V := (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂
    ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s).toContinuousLinearMap
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  -- Each component is a coproduct of two entries applied to `V w`.
  have h₁ := ((T₁₁.coprod T₁₂).le_opNorm (V w)).trans (mul_le_mul
    (ContinuousLinearMap.opNorm_coprod_le T₁₁ T₁₂) (V.le_opNorm w) (norm_nonneg _) (by positivity))
  have h₂ := ((T₂₁.coprod T₂₂).le_opNorm (V w)).trans (mul_le_mul
    (ContinuousLinearMap.opNorm_coprod_le T₂₁ T₂₂) (V.le_opNorm w) (norm_nonneg _) (by positivity))
  rw [ContinuousLinearMap.coprod_apply] at h₁ h₂
  rw [← LpSection.hermitianSumEquiv.norm_map,
    hermitianSumEquiv_sectionChartSobolevHermitianSumBlock]
  calc _ ≤ _ := WithLp.prod_norm_le_norm_fst_add_norm_snd _
    _ ≤ _ := add_le_add h₁ h₂
    _ = _ := by ring

/-! ### Classical operators between orthogonal sums as block operators -/

variable [CompactSpace M] [IsFiniteMeasure μ] [FiniteDimensional ℂ W₁] [VectorBundle ℝ W₁ F₁]
  [ContMDiffVectorBundle ∞ W₁ F₁ 𝓘(ℝ, CoordinateSpace n)] [FiniteDimensional ℂ W₂]
  [VectorBundle ℝ W₂ F₂] [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n)]
  {hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ}
  -- chart and frame data of `F₁ ⊕ F₂`
  {ι' κ' : Type*} [Fintype ι'] [Fintype κ'] {e' : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)}
  {t' : ι' → Trivialization (W₁ × W₂) (π (W₁ × W₂) (HermitianSum ℂ F₁ F₂))}
  [∀ i, MemTrivializationAtlas (t' i)] {χ : ι' → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ : ∀ i, tsupport (χ i) ⊆ (t' i).baseSet} {b' : Module.Basis κ' ℂ (W₁ × W₂)}
  {hφ : ∀ x, ∑ i, (e' i).cutoffPullback (he' i) (φ i) 1 x = 1}
  {hχφ : ∀ i, ∀ y ∈ tsupport (φ i), χ i ((e' i).symm y) = 1}
  -- chart and frame data of `F₁`
  {ι'₁ κ'₁ : Type*} [Fintype ι'₁] [Fintype κ'₁]
  {e'₁ : ι'₁ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he'₁ : ∀ i, e'₁ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₁ : ∀ i, 𝓓(⟨(e'₁ i).target, (e'₁ i).open_target⟩, ℝ)} {t'₁ : ι'₁ → Trivialization W₁ (π W₁ F₁)}
  [∀ i, MemTrivializationAtlas (t'₁ i)] {χ₁ : ι'₁ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ₁ : ∀ i, tsupport (χ₁ i) ⊆ (t'₁ i).baseSet} {b'₁ : Module.Basis κ'₁ ℂ W₁}
  {hφ₁ : ∀ x, ∑ i, (e'₁ i).cutoffPullback (he'₁ i) (φ₁ i) 1 x = 1}
  {hχφ₁ : ∀ i, ∀ y ∈ tsupport (φ₁ i), χ₁ i ((e'₁ i).symm y) = 1}
  -- chart and frame data of `F₂`
  {ι'₂ κ'₂ : Type*} [Fintype ι'₂] [Fintype κ'₂]
  {e'₂ : ι'₂ → OpenPartialHomeomorph M (CoordinateSpace n)}
  {he'₂ : ∀ i, e'₂ i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M}
  {φ₂ : ∀ i, 𝓓(⟨(e'₂ i).target, (e'₂ i).open_target⟩, ℝ)} {t'₂ : ι'₂ → Trivialization W₂ (π W₂ F₂)}
  [∀ i, MemTrivializationAtlas (t'₂ i)] {χ₂ : ι'₂ → C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯}
  {hχ₂ : ∀ i, tsupport (χ₂ i) ⊆ (t'₂ i).baseSet} {b'₂ : Module.Basis κ'₂ ℂ W₂}
  {hφ₂ : ∀ x, ∑ i, (e'₂ i).cutoffPullback (he'₂ i) (φ₂ i) 1 x = 1}
  {hχφ₂ : ∀ i, ∀ y ∈ tsupport (φ₂ i), χ₂ i ((e'₂ i).symm y) = 1}
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ →ₗ[ℂ]
    Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, HermitianSum ℂ F₁ F₂⟯} {m : ℝ}

/-- The projection `Γ(F₁ ⊕ F₂) → Γ(F₁)`. -/
local notation "pr'₁" => HermitianSum.fstLinearMap F₁ F₂ W₁ W₂ 𝓘(ℝ, CoordinateSpace n) ∞

/-- The projection `Γ(F₁ ⊕ F₂) → Γ(F₂)`. -/
local notation "pr'₂" => HermitianSum.sndLinearMap F₁ F₂ W₁ W₂ 𝓘(ℝ, CoordinateSpace n) ∞

/-- **Classical operators between orthogonal sums are block operators.** Let
`P : Γ(E₁ ⊕ E₂) → Γ(F₁ ⊕ F₂)` be a classical pseudodifferential operator of order `m ≤ s`. Its
extension `H^s(M; E₁ ⊕ E₂) → H⁰(M; F₁ ⊕ F₂)`, read in `L²(F₁ ⊕ F₂, μ)`, is the block operator whose
entries are the extensions `H^s(M; Eⱼ) → H⁰(M; Fᵢ)` of the entries `prᵢ ∘ P ∘ inⱼ` of `P`, read in
`L²(Fᵢ, μ)`. -/
theorem comp_sectionChartSobolevExtension_eq_sectionChartSobolevHermitianSumBlock
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m ≤ s) :
    (sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
        sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ]
          LpSection ℂ (W₁ × W₂) (HermitianSum ℂ F₁ F₂) 2 μ) ∘L
        sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s 0 =
      sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ
        hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ hμ hφ₁ hχφ₁ :
            sectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0 →L[ℂ] LpSection ℂ W₁ F₁ 2 μ) ∘L
          sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁
            (pr'₁ ∘ₗ P ∘ₗ in₁) s 0)
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ hμ hφ₁ hχφ₁ :
            sectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0 →L[ℂ] LpSection ℂ W₁ F₁ 2 μ) ∘L
          sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁
            (pr'₁ ∘ₗ P ∘ₗ in₂) s 0)
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ hμ hφ₂ hχφ₂ :
            sectionChartSobolevSpace he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ 0 →L[ℂ] LpSection ℂ W₂ F₂ 2 μ) ∘L
          sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂
            (pr'₂ ∘ₗ P ∘ₗ in₁) s 0)
        ((sectionChartSobolevSpaceZeroEquivLpSection μ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ hμ hφ₂ hχφ₂ :
            sectionChartSobolevSpace he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ 0 →L[ℂ] LpSection ℂ W₂ F₂ 2 μ) ∘L
          sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂
            (pr'₂ ∘ₗ P ∘ₗ in₂) s 0) := by
  have hq : (0 : ℝ) ≤ s - m := sub_nonneg.2 hm
  have h₁ : pr'₁ ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators m := by
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators
      HermitianSum.fstLinearMap_mem_sectionClassicalPseudodifferentialOperators hP
  have h₂ : pr'₂ ∘ₗ P ∈ sectionClassicalPseudodifferentialOperators m := by
    simpa using comp_mem_sectionClassicalPseudodifferentialOperators
      HermitianSum.sndLinearMap_mem_sectionClassicalPseudodifferentialOperators hP
  ext1 w
  refine LpSection.hermitianSumEquiv.injective ?_
  -- Split the target into its components, then the source of each component.
  have hL := hermitianSumEquiv_sectionChartSobolevToLpSection he' φ t' χ hχ b' he'₁ φ₁ t'₁ χ₁ hχ₁
    b'₁ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ hφ hχφ hφ₁ hχφ₁ hφ₂ hχφ₂ μ hμ le_rfl
    (sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s 0 w)
  simp only [sectionChartSobolevToLpSection_zero, ContinuousLinearEquiv.coe_coe] at hL
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hL,
    sectionChartSobolevSpaceHermitianSumEquiv_sectionChartSobolevExtension he' φ t' χ hχ b' he'₁ φ₁
      t'₁ χ₁ hχ₁ b'₁ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ hφ hχφ hφ₁ hχφ₁ hφ₂ hχφ₂ hP hψ hρψ (by simpa using hq),
    sectionChartSobolevExtension_eq_add_sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁
      ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ h₁ (by simpa using hq),
    sectionChartSobolevExtension_eq_add_sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁
      ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ h₂ (by simpa using hq),
    hermitianSumEquiv_sectionChartSobolevHermitianSumBlock]
  simp only [map_add, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearMap.comp_assoc]

/-- **Distance of a classical operator between orthogonal sums to a block operator.** Let
`P : Γ(E₁ ⊕ E₂) → Γ(F₁ ⊕ F₂)` be a classical pseudodifferential operator of order `m ≤ s`, with
entries `Pᵢⱼ = prᵢ ∘ P ∘ inⱼ`, and `Tᵢⱼ : H^s(M; Eⱼ) → L²(Fᵢ, μ)` bounded operators. Then the
distance in operator norm `H^s → L²` from the extension of `P` to the block operator
`[[T₁₁, T₁₂], [T₂₁, T₂₂]]` is at most the sum of the distances from the extensions of the `Pᵢⱼ` to
the `Tᵢⱼ`, times the norm of the isomorphism `H^s(M; E₁ ⊕ E₂) ≃ H^s(M; E₁) × H^s(M; E₂)`. This
constant depends neither on `P` nor on the `Tᵢⱼ`, so classical operators whose entries approximate
the `Tᵢⱼ` approximate the block operator. -/
theorem norm_comp_sectionChartSobolevExtension_sub_sectionChartSobolevHermitianSumBlock_le
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) (hm : m ≤ s) :
    ‖(sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
          sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ]
          LpSection ℂ (W₁ × W₂) (HermitianSum ℂ F₁ F₂) 2 μ) ∘L
          sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s 0 -
        sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂
          hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁ T₁₂ T₂₁ T₂₂‖ ≤
      ‖(sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂
          hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s :
          sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
            sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s ×
              sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s)‖ *
        (‖(sectionChartSobolevSpaceZeroEquivLpSection μ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ hμ hφ₁ hχφ₁ :
              sectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0 →L[ℂ] LpSection ℂ W₁ F₁ 2 μ) ∘L
              sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁
                (pr'₁ ∘ₗ P ∘ₗ in₁) s 0 - T₁₁‖ +
          ‖(sectionChartSobolevSpaceZeroEquivLpSection μ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ hμ hφ₁ hχφ₁ :
              sectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0 →L[ℂ] LpSection ℂ W₁ F₁ 2 μ) ∘L
              sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁
                (pr'₁ ∘ₗ P ∘ₗ in₂) s 0 - T₁₂‖ +
          ‖(sectionChartSobolevSpaceZeroEquivLpSection μ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ hμ hφ₂ hχφ₂ :
              sectionChartSobolevSpace he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ 0 →L[ℂ] LpSection ℂ W₂ F₂ 2 μ) ∘L
              sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂
                (pr'₂ ∘ₗ P ∘ₗ in₁) s 0 - T₂₁‖ +
          ‖(sectionChartSobolevSpaceZeroEquivLpSection μ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ hμ hφ₂ hχφ₂ :
              sectionChartSobolevSpace he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ 0 →L[ℂ] LpSection ℂ W₂ F₂ 2 μ) ∘L
              sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂
                (pr'₂ ∘ₗ P ∘ₗ in₂) s 0 - T₂₂‖) := by
  refine le_of_eq_of_le ?_ (norm_sectionChartSobolevHermitianSumBlock_le ..)
  rw [sectionChartSobolevHermitianSumBlock_sub]
  congr 2
  exact comp_sectionChartSobolevExtension_eq_sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁
    ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ hP hm

/-- **Entrywise approximation of block operators by classical operators.** Let
`Tᵢⱼ : H^s(M; Eⱼ) → L²(Fᵢ, μ)` be bounded operators, let `m ≤ s`, and let `p` be a property of
operators `Γ(E₁ ⊕ E₂) → Γ(F₁ ⊕ F₂)`. Suppose that for every `δ' > 0` there are operators
`Xᵢⱼ : Γ(Eⱼ) → Γ(Fᵢ)` whose extensions `H^s(M; Eⱼ) → H⁰(M; Fᵢ)` are within `δ'` of the `Tᵢⱼ`, read
in `H⁰(M; Fᵢ)`, and such that `[[X₁₁, X₁₂], [X₂₁, X₂₂]]` is a classical pseudodifferential operator
of order `m` with the property `p`. Then for every `δ > 0` there is a classical operator `X` of
order `m` with the property `p` whose extension is within `δ` of the block operator
`[[T₁₁, T₁₂], [T₂₁, T₂₂]]`. -/
theorem exists_norm_comp_sectionChartSobolevExtension_sub_sectionChartSobolevHermitianSumBlock_lt
    {m : ℝ} (hm : m ≤ s)
    (T₁₁ : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s →L[ℂ] LpSection ℂ W₁ F₁ 2 μ)
    (T₁₂ : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s →L[ℂ] LpSection ℂ W₁ F₁ 2 μ)
    (T₂₁ : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s →L[ℂ] LpSection ℂ W₂ F₂ 2 μ)
    (T₂₂ : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s →L[ℂ] LpSection ℂ W₂ F₂ 2 μ)
    {p : (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, HermitianSum ℂ F₁ F₂⟯) → Prop}
    (h : ∀ {δ' : ℝ}, 0 < δ' → ∃
      (X₁₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯)
      (X₁₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁, F₁⟯)
      (X₂₁ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯)
      (X₂₂ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₂, F₂⟯),
      ‖((sectionChartSobolevSpaceZeroEquivLpSection μ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ hμ hφ₁ hχφ₁).symm :
            LpSection ℂ W₁ F₁ 2 μ →L[ℂ] _) ∘L T₁₁ -
          sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ X₁₁ s 0‖ < δ' ∧
      ‖((sectionChartSobolevSpaceZeroEquivLpSection μ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ hμ hφ₁ hχφ₁).symm :
            LpSection ℂ W₁ F₁ 2 μ →L[ℂ] _) ∘L T₁₂ -
          sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ X₁₂ s 0‖ < δ' ∧
      ‖((sectionChartSobolevSpaceZeroEquivLpSection μ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ hμ hφ₂ hχφ₂).symm :
            LpSection ℂ W₂ F₂ 2 μ →L[ℂ] _) ∘L T₂₁ -
          sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ X₂₁ s 0‖ < δ' ∧
      ‖((sectionChartSobolevSpaceZeroEquivLpSection μ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ hμ hφ₂ hχφ₂).symm :
            LpSection ℂ W₂ F₂ 2 μ →L[ℂ] _) ∘L T₂₂ -
          sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ X₂₂ s 0‖ < δ' ∧
      ContMDiffSection.blockLinearMap X₁₁ X₁₂ X₂₁ X₂₂ ∈
        sectionClassicalPseudodifferentialOperators m ∧
      p (ContMDiffSection.blockLinearMap X₁₁ X₁₂ X₂₁ X₂₂)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ X ∈ sectionClassicalPseudodifferentialOperators m,
      ‖(sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
            sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ]
            LpSection ℂ (W₁ × W₂) (HermitianSum ℂ F₁ F₂) 2 μ) ∘L
            sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' X s 0 -
          sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂
            b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁ T₁₂ T₂₁ T₂₂‖ < δ ∧ p X := by
  set V := (sectionChartSobolevSpaceHermitianSumEquiv he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂
    ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ s).toContinuousLinearMap
  set J₁ := sectionChartSobolevSpaceZeroEquivLpSection μ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ hμ hφ₁ hχφ₁
  set J₂ := sectionChartSobolevSpaceZeroEquivLpSection μ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ hμ hφ₂ hχφ₂
  set C := ‖V‖ * (2 * ‖J₁.toContinuousLinearMap‖ + 2 * ‖J₂.toContinuousLinearMap‖)
  obtain ⟨X₁₁, X₁₂, X₂₁, X₂₂, h₁₁, h₁₂, h₂₁, h₂₂, hX, hp⟩ :=
    h (δ' := δ / (C + 1)) (by positivity)
  -- Name the block of the `Xᵢⱼ`, in the smooth structure of the orthogonal sums.
  obtain ⟨X, hXb⟩ : ∃ X : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, HermitianSum ℂ F₁ F₂⟯,
      X = ContMDiffSection.blockLinearMap X₁₁ X₁₂ X₂₁ X₂₂ := ⟨_, rfl⟩
  rw [← hXb] at hX hp
  refine ⟨X, hX, ?_, hp⟩
  refine (norm_comp_sectionChartSobolevExtension_sub_sectionChartSobolevHermitianSumBlock_le he ψ t
    ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ (hμ := hμ)
    (he'₁ := he'₁) (hχ₁ := hχ₁) (b'₁ := b'₁) (hφ₁ := hφ₁) (hχφ₁ := hχφ₁) (he'₂ := he'₂)
    (hχ₂ := hχ₂) (b'₂ := b'₂) (hφ₂ := hφ₂) (hχφ₂ := hχφ₂) hX hm).trans_lt ?_
  -- The entries of `X` are the `Xᵢⱼ`.
  have e₁₁ : pr'₁ ∘ₗ X ∘ₗ in₁ = X₁₁ := hXb ▸
    ContMDiffSection.fstLinearMap_comp_blockLinearMap_comp_inlLinearMap X₁₁ X₁₂ X₂₁ X₂₂
  have e₁₂ : pr'₁ ∘ₗ X ∘ₗ in₂ = X₁₂ := hXb ▸
    ContMDiffSection.fstLinearMap_comp_blockLinearMap_comp_inrLinearMap X₁₁ X₁₂ X₂₁ X₂₂
  have e₂₁ : pr'₂ ∘ₗ X ∘ₗ in₁ = X₂₁ := hXb ▸
    ContMDiffSection.sndLinearMap_comp_blockLinearMap_comp_inlLinearMap X₁₁ X₁₂ X₂₁ X₂₂
  have e₂₂ : pr'₂ ∘ₗ X ∘ₗ in₂ = X₂₂ := hXb ▸
    ContMDiffSection.sndLinearMap_comp_blockLinearMap_comp_inrLinearMap X₁₁ X₁₂ X₂₁ X₂₂
  rw [e₁₁, e₁₂, e₂₁, e₂₂]
  calc _ ≤ ‖V‖ * (‖J₁.toContinuousLinearMap‖ * (δ / (C + 1)) +
        ‖J₁.toContinuousLinearMap‖ * (δ / (C + 1)) + ‖J₂.toContinuousLinearMap‖ * (δ / (C + 1)) +
        ‖J₂.toContinuousLinearMap‖ * (δ / (C + 1))) := by
        gcongr
        exacts [(J₁.norm_comp_sub_le _ _).trans (by gcongr),
          (J₁.norm_comp_sub_le _ _).trans (by gcongr),
          (J₂.norm_comp_sub_le _ _).trans (by gcongr),
          (J₂.norm_comp_sub_le _ _).trans (by gcongr)]
    _ = C / (C + 1) * δ := by simp only [C]; ring
    _ < δ := mul_lt_of_lt_one_left hδ ((div_lt_one (by positivity)).2 (lt_add_one C))

include hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ hφ₁ hχφ₁ hφ₂ hχφ₂ in
/-- **Approximating an operator between orthogonal sums through its entries.** Every bounded
operator `T : H^s(M; E₁ ⊕ E₂) → L²(F₁ ⊕ F₂, μ)` has entries `Aᵢⱼ : H^s(M; Eⱼ) → H⁰(M; Fᵢ)`: if
the `i`-th component of `T` on the class of `inⱼ u`, for a smooth section `u` of `Eⱼ`, is the class
of a smooth section `v` of `Fᵢ`, then `Aᵢⱼ` sends the class of `u` to that of `v`. Moreover, for
every `δ > 0` there is a `δ' > 0` such that every classical pseudodifferential operator
`P : Γ(E₁ ⊕ E₂) → Γ(F₁ ⊕ F₂)` of order `m ≤ s` whose entries `prᵢ ∘ P ∘ inⱼ` have extensions
`H^s(M; Eⱼ) → H⁰(M; Fᵢ)` within `δ'` of the `Aᵢⱼ` has extension `H^s → L²` within `δ` of `T`. -/
theorem exists_entries_forall_norm_comp_sectionChartSobolevExtension_sub_lt (hm : m ≤ s)
    (T : sectionChartSobolevSpace he ψ t ρ hρ b s →L[ℂ]
      LpSection ℂ (W₁ × W₂) (HermitianSum ℂ F₁ F₂) 2 μ) :
    ∃ (A₁₁ : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s →L[ℂ]
        sectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0)
      (A₁₂ : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s →L[ℂ]
        sectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0)
      (A₂₁ : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s →L[ℂ]
        sectionChartSobolevSpace he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ 0)
      (A₂₂ : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s →L[ℂ]
        sectionChartSobolevSpace he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ 0),
      (∀ u v, (LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace he ψ t ρ hρ b s
          (in₁ u)))).fst = ContMDiffSection.toLp 2 μ v →
        A₁₁ (toSectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s u) =
          toSectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0 v) ∧
      (∀ u v, (LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace he ψ t ρ hρ b s
          (in₂ u)))).fst = ContMDiffSection.toLp 2 μ v →
        A₁₂ (toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s u) =
          toSectionChartSobolevSpace he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ 0 v) ∧
      (∀ u v, (LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace he ψ t ρ hρ b s
          (in₁ u)))).snd = ContMDiffSection.toLp 2 μ v →
        A₂₁ (toSectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s u) =
          toSectionChartSobolevSpace he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ 0 v) ∧
      (∀ u v, (LpSection.hermitianSumEquiv (T (toSectionChartSobolevSpace he ψ t ρ hρ b s
          (in₂ u)))).snd = ContMDiffSection.toLp 2 μ v →
        A₂₂ (toSectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s u) =
          toSectionChartSobolevSpace he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ 0 v) ∧
      ∀ δ > 0, ∃ δ' > 0, ∀ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁ × V₂, HermitianSum ℂ E₁ E₂⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W₁ × W₂, HermitianSum ℂ F₁ F₂⟯,
        P ∈ sectionClassicalPseudodifferentialOperators m →
        ‖A₁₁ - sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁
          (pr'₁ ∘ₗ P ∘ₗ in₁) s 0‖ < δ' →
        ‖A₁₂ - sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁
          (pr'₁ ∘ₗ P ∘ₗ in₂) s 0‖ < δ' →
        ‖A₂₁ - sectionChartSobolevExtension he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂
          (pr'₂ ∘ₗ P ∘ₗ in₁) s 0‖ < δ' →
        ‖A₂₂ - sectionChartSobolevExtension he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂
          (pr'₂ ∘ₗ P ∘ₗ in₂) s 0‖ < δ' →
        ‖(sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
              sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ]
                LpSection ℂ (W₁ × W₂) (HermitianSum ℂ F₁ F₂) 2 μ) ∘L
            sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' P s 0 - T‖ < δ := by
  obtain ⟨T₁₁, T₁₂, T₂₁, T₂₂, rfl⟩ :
      ∃ (T₁₁ : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s →L[ℂ] LpSection ℂ W₁ F₁ 2 μ)
        (T₁₂ : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s →L[ℂ] LpSection ℂ W₁ F₁ 2 μ)
        (T₂₁ : sectionChartSobolevSpace he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ s →L[ℂ] LpSection ℂ W₂ F₂ 2 μ)
        (T₂₂ : sectionChartSobolevSpace he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ s →L[ℂ] LpSection ℂ W₂ F₂ 2 μ),
        T = sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂
          b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁ T₁₂ T₂₁ T₂₂ :=
    ⟨_, _, _, _, (sectionChartSobolevHermitianSumBlock_entries he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂
      ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T).symm⟩
  -- The entries are those of the block operator, read in `H⁰(M; Fᵢ) ≃ L²(Fᵢ, μ)`.
  set J₁ := sectionChartSobolevSpaceZeroEquivLpSection μ he'₁ φ₁ t'₁ χ₁ hχ₁ b'₁ hμ hφ₁ hχφ₁ with hJ₁
  set J₂ := sectionChartSobolevSpaceZeroEquivLpSection μ he'₂ φ₂ t'₂ χ₂ hχ₂ b'₂ hμ hφ₂ hχφ₂ with hJ₂
  refine ⟨J₁.symm.toContinuousLinearMap ∘L T₁₁, J₁.symm.toContinuousLinearMap ∘L T₁₂,
    J₂.symm.toContinuousLinearMap ∘L T₂₁, J₂.symm.toContinuousLinearMap ∘L T₂₂,
    fun u v h ↦ ?_, fun u v h ↦ ?_, fun u v h ↦ ?_, fun u v h ↦ ?_, fun δ hδ ↦ ?_⟩
  · simp only [hermitianSumEquiv_sectionChartSobolevHermitianSumBlock_inlLinearMap,
      WithLp.toLp_fst] at h
    rw [ContinuousLinearMap.comp_apply, h, ContinuousLinearEquiv.coe_coe, hJ₁,
      sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp]
  · simp only [hermitianSumEquiv_sectionChartSobolevHermitianSumBlock_inrLinearMap,
      WithLp.toLp_fst] at h
    rw [ContinuousLinearMap.comp_apply, h, ContinuousLinearEquiv.coe_coe, hJ₁,
      sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp]
  · simp only [hermitianSumEquiv_sectionChartSobolevHermitianSumBlock_inlLinearMap,
      WithLp.toLp_snd] at h
    rw [ContinuousLinearMap.comp_apply, h, ContinuousLinearEquiv.coe_coe, hJ₂,
      sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp]
  · simp only [hermitianSumEquiv_sectionChartSobolevHermitianSumBlock_inrLinearMap,
      WithLp.toLp_snd] at h
    rw [ContinuousLinearMap.comp_apply, h, ContinuousLinearEquiv.coe_coe, hJ₂,
      sectionChartSobolevSpaceZeroEquivLpSection_symm_toLp]
  · -- Otherwise there are operators with entries arbitrarily close to those of `T` which stay at
    -- distance at least `δ` from `T`, contrary to the approximation of block operators.
    by_contra! H
    obtain ⟨X, -, hlt, hge⟩ :=
      exists_norm_comp_sectionChartSobolevExtension_sub_sectionChartSobolevHermitianSumBlock_lt
        he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂ b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ
        (hμ := hμ) (he' := he') (hχ := hχ) (b' := b') (hφ := hφ) (hχφ := hχφ)
        (he'₁ := he'₁) (hχ₁ := hχ₁) (b'₁ := b'₁) (hφ₁ := hφ₁) (hχφ₁ := hχφ₁)
        (he'₂ := he'₂) (hχ₂ := hχ₂) (b'₂ := b'₂) (hφ₂ := hφ₂) (hχφ₂ := hχφ₂) hm T₁₁ T₁₂ T₂₁ T₂₂
        (p := fun X ↦ δ ≤
          ‖(sectionChartSobolevSpaceZeroEquivLpSection μ he' φ t' χ hχ b' hμ hφ hχφ :
              sectionChartSobolevSpace he' φ t' χ hχ b' 0 →L[ℂ]
                LpSection ℂ (W₁ × W₂) (HermitianSum ℂ F₁ F₂) 2 μ) ∘L
              sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' X s 0 -
            sectionChartSobolevHermitianSumBlock he ψ t ρ hρ b he₁ ψ₁ t₁ ρ₁ hρ₁ b₁ he₂ ψ₂ t₂ ρ₂ hρ₂
              b₂ hψ hρψ hψ₁ hρψ₁ hψ₂ hρψ₂ μ T₁₁ T₁₂ T₂₁ T₂₂‖)
        (fun {δ'} hδ' ↦ by
          obtain ⟨P, hP, h₁₁, h₁₂, h₂₁, h₂₂, hge⟩ := H δ' hδ'
          -- `P` is the block operator of its entries.
          have hPb : ContMDiffSection.blockLinearMap (pr'₁ ∘ₗ P ∘ₗ in₁) (pr'₁ ∘ₗ P ∘ₗ in₂)
              (pr'₂ ∘ₗ P ∘ₗ in₁) (pr'₂ ∘ₗ P ∘ₗ in₂) = P :=
            ContMDiffSection.blockLinearMap_entries P
          exact ⟨_, _, _, _, h₁₁, h₁₂, h₂₁, h₂₂, hPb.symm ▸ hP, hPb.symm ▸ hge⟩) hδ
    exact hge.not_gt hlt

end Block

end TauCeti
