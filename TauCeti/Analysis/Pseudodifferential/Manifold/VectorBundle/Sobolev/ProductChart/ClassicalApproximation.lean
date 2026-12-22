/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart.SmoothingApproximation

/-!
# Classical approximations of `P ⊗ 1` and `1 ⊗ Q` from `H^r(M × N)`, residual included

Let `M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ'`, charted together on `ℝⁿ⁺ⁿ'` by
the product charts (`TauCeti.prodEuclideanChartedSpace`), with Hermitian bundles over each. A
classical pseudodifferential operator `P : Γ(E₀) → Γ(E₁)` of order `m` on `M` is a finite sum of
chart terms `∑ᵢ Op_{eᵢ}(aᵢ)` up to an operator of order `-∞`
(`TauCeti.exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`).
Its amplification

`P ⊗ 1 : H^r(M × N; E₀ ⊠ F) → H^{r - m}(M × N; E₁ ⊠ F)`, `s ⊠ u ↦ P s ⊠ u`,

is not a pseudodifferential operator on `M × N`, but it is approximated by them in two parts:

* the chart terms `(∑ᵢ Op_{eᵢ}(aᵢ)) ⊗ 1` lie within `C ε ^ m` of the classical operator `Q_ε` of
  order `m` on `M × N`, the sum over the product charts of the lifts of `aᵢ ⊗ 1` cut off in a cone
  of aperture `ε` around the axis of the first factor
  (`TauCeti.exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le`);
* for `r > 0 ≥ r - m`, the residual `(P - ∑ᵢ Op_{eᵢ}(aᵢ)) ⊗ 1` lies within any `δ > 0` of an
  operator of order `-∞` on `M × N`
  (`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul`).

This file adds the two. For `0 < r ≤ m` and every `δ > 0` there is an operator `S` of order `-∞`
on `M × N` such that, for all sufficiently small `ε > 0`, every conic cutoff, every frequency
cutoff and every `R ≥ max 1 ε⁻¹`,

`‖P ⊗ 1 - (Q_ε + S)‖ < δ` from `H^r(M × N; E₀ ⊠ F)` to `H^{r - m}(M × N; E₁ ⊠ F)`

(`TauCeti.exists_eventually_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_add_lt`),
and likewise for `1 ⊗ Q` with the lifts of `1 ⊗ bⱼ` cut off around the axis of the second factor
(`TauCeti.exists_eventually_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_add_lt`).
The operator `S` does not depend on `ε`, and `Q_ε + S` differs from the sum `Q_ε` of product-chart
quantizations by an operator of order `-∞`, which leaves its principal symbol unchanged.

For `r = m` the target is `H⁰(M × N) = L²(M × N)`
(`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`). The four entries `P ⊗ 1`, `-(1 ⊗ Q†)`,
`1 ⊗ Q` and `P† ⊗ 1` of the even-to-odd block of the operator `D_P ⊗ 1 + Γ ⊗ D_Q` of Atiyah and
Singer are of this form up to sign, so these theorems supply the entries of its classical
approximations `D_ε⁺`, read from `H^m(M × N)` into `L²(M × N)`. Their principal symbols are those
of the product-chart sums, which is the form taken by the positivity of the assembled block
relative to the uncut block
(`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_sub_sum_sum_mem`). In the
second factor the sum runs over the charts of `N` first, as in
`TauCeti.exists_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_le`.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968), §9,
  pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
-/

public section

noncomputable section

open Bundle Set Function Filter Topology WithLp
open scoped ContDiff Manifold TensorProduct Distributions

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace

/-- The closing step of both approximations: if `S` is within `δ / 2` of `T - TQ`, then for all
sufficiently small `ε > 0`, every `X` within `C ε ^ m` of `TQ`, with `m > 0`, has `X + S` within
`δ` of `T`. -/
private theorem eventually_norm_sub_add_lt_of_norm_sub_sub_lt {A : Type*}
    [SeminormedAddCommGroup A] {m : ℝ} (hm : 0 < m) (C : ℝ) (T : A) ⦃TQ S : A⦄ ⦃δ : ℝ⦄
    (hTS : ‖S - (T - TQ)‖ < δ / 2) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ X : A, ‖TQ - X‖ ≤ C * ε ^ m → ‖T - (X + S)‖ < δ := by
  -- `C ε ^ m → 0` as `ε → 0⁺`, since `m > 0`.
  have hlim : Tendsto (fun ε : ℝ ↦ C * ε ^ m) (𝓝[>] 0) (𝓝 0) := by
    have h := ((Real.continuousAt_rpow_const 0 m (Or.inr hm.le)).tendsto.const_mul C).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [Real.zero_rpow hm.ne', mul_zero] at h
  have hδ : 0 < δ / 2 := (norm_nonneg _).trans_lt hTS
  filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with ε hCε X hX
  -- `‖T - (X + S)‖ ≤ ‖S - (T - TQ)‖ + ‖TQ - X‖`.
  refine (norm_sub_le_norm_sub_add_norm_sub T (TQ + S) _).trans_lt ?_
  rw [add_sub_add_right_eq_sub, sub_add_eq_sub_sub, norm_sub_rev (T - TQ)]
  calc _ < δ / 2 + δ / 2 := add_lt_add_of_lt_of_le hTS (hX.trans hCε.le)
    _ = δ := add_halves δ

/-! ### The operator `P ⊗ 1` -/

section Fst

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [SecondCountableTopology M]
  [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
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
  [ContMDiffVectorBundle ∞ V₁ E₁ 𝓘(ℝ, CoordinateSpace n)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  {F : N → Type*} [TopologicalSpace (TotalSpace G F)] [∀ y, NormedAddCommGroup (F y)]
  [∀ y, InnerProductSpace ℂ (F y)] [∀ y, FiniteDimensional ℂ (F y)] [FiberBundle G F]
  [VectorBundle ℝ G F] [VectorBundle ℂ G F]
  [ContMDiffVectorBundle ∞ G F 𝓘(ℝ, CoordinateSpace n')] [ContinuousFiberNorm G F]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V₀ G) (π _ (ExternalTensor ℂ E₀ F))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V₀ G)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₁ G) (π _ (ExternalTensor ℂ E₁ F))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₁ G)}
  {m : ℝ}

omit [SecondCountableTopology M] [SecondCountableTopology N] [ContinuousFiberNorm V₀ E₀]
  [ContinuousFiberNorm G F] in
/-- The chart terms `(∑ᵢ Op_{eᵢ}(aᵢ)) ⊗ 1` of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_sum_sectionChartQuantization_tmul`
read with the real structure `NormedSpace.toModule` of the fibres of the external tensor products,
for `q = r - m`. -/
private theorem exists_continuousLinearMap_eq_sum_sectionChartQuantization_tmul_of_normedSpace
    (hm : 0 ≤ m) {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ TQ : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G,
          ExternalTensor ℂ E₀ F⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = ((∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) s p.1 ⊗ₜ[ℂ] u p.2 :
          ExternalTensor ℂ E₁ F p)) →
        TQ (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') := by
  obtain ⟨TQ, hTQ⟩ :=
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    exists_continuousLinearMap_toSectionChartSobolevSpace_eq_sum_sectionChartQuantization_tmul
      (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
    (hρ₁ := hρ₁) (b₁ := b₁) (F := F) hm he hE₀ hE₁ φ ψ a hψ₀ hρψ₀ (r := r) le_rfl
  -- `TQ` was built under `Module.complexToReal`, and the goal is stated under
  -- `NormedSpace.toModule`. The real structure of the fibres is `NormedSpace.complexToReal`,
  -- whose `NormedSpace.toModule` unfolds to `Module.complexToReal`; the two agree at
  -- reducible-and-instances transparency, so unification accepts `hTQ` here.
  exact ⟨TQ, hTQ⟩

omit [SecondCountableTopology M] [SecondCountableTopology N] [ContinuousFiberNorm V₀ E₀]
  [ContinuousFiberNorm G F] in
/-- The operator-norm estimate
`TauCeti.exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le` of the chart terms,
read with the real structure `NormedSpace.toModule` of the fibres of the external tensor
products. -/
private theorem exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le_of_normedSpace
    (hm : 0 ≤ m) {ι : Type*} [Fintype ι] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    {ι' : Type*} [Fintype ι'] {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ : ι' → Trivialization G (π G F)} [∀ j, MemTrivializationAtlas (τ j)]
    (hτ : ∀ j, (e' j).source ⊆ (τ j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ TQ : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G,
          ExternalTensor ℂ E₀ F⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = ((∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)) s p.1 ⊗ₜ[ℂ] u p.2 :
          ExternalTensor ℂ E₁ F p)) →
        TQ (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∃ C, ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
        (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
        ‖TQ - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁
          (∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
            ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
            ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
            ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
            ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i) (hτ j)))
            ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i) (hτ j)))
            (((a i).rTensor G).conicLift ((fstL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) r (r - m)‖ ≤
          C * ε ^ m := by
  intro TQ hTQ
  obtain ⟨C, -, hC⟩ :=
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le
      (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
    (hρ₁ := hρ₁) (b₁ := b₁) hm he hE₀ hE₁ φ ψ a he' hτ hθ hθθ' hψ₀ hρψ₀ r
  -- `hC` expects its hypothesis under `Module.complexToReal`, and `hTQ` is stated under
  -- `NormedSpace.toModule`. The real structure of the fibres is `NormedSpace.complexToReal`,
  -- whose `NormedSpace.toModule` unfolds to `Module.complexToReal`; the two agree at
  -- reducible-and-instances transparency, so unification accepts `hTQ` here.
  exact ⟨C, fun χ f ε R hε hR₁ hR ↦ hC χ f hε hR₁ hR TQ fun s u σ σ' hσ hσ' ↦ hTQ σ σ' s u hσ hσ'⟩

/-- The residual of `P ⊗ 1`: if `T` and `T'` amplify operators `P` and `Q` whose difference has
order `-∞`, then `T - T'` is within any `δ > 0` of an operator of order `-∞` on `M × N`, by
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul`. -/
private theorem exists_mem_sectionSmoothing_norm_sub_sub_lt_rTensor
    (hgE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hgF : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G F)
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    (hPQ : P - Q ∈ sectionSmoothingPseudodifferentialOperators)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r : ℝ} (hr : 0 < r)
    (hrm : r ≤ m) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ T T' : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G,
          ExternalTensor ℂ E₀ F⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G,
          ExternalTensor ℂ E₀ F⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = (Q s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F p)) →
        T' (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G,
            ExternalTensor ℂ E₀ F⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G, ExternalTensor ℂ E₁ F⟯,
          S ∈ sectionSmoothingPseudodifferentialOperators ∧
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ S r (r - m) -
              (T - T')‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T T' hT hT' δ hδ
  refine exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul
    (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁)
    (b₁ := b₁) hgE₀ hgF (A₂ := LinearMap.id)
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hPQ) id_mem_sectionClassicalPseudodifferentialOperators hψ₀ hρψ₀ hr (q := r - m)
    (by linarith) (T - T') (fun σ σ' s u hσ hσ' ↦ ?_) hδ
  rw [sub_apply, hT σ ((P s).externalTensorComplex u).prodEuclideanChartedSpace s u hσ
      fun p ↦ by simp,
    hT' σ ((Q s).externalTensorComplex u).prodEuclideanChartedSpace s u hσ fun p ↦ by simp,
    ← map_sub]
  congr 1
  ext p
  simp [hσ', ← ExternalTensor.sub_tmul]

/-- The two parts of the approximation of `P ⊗ 1`: the chart terms `TQ`, within `C ε ^ m` of the
product-chart sums `Q_ε`, and the residual `T - TQ`, within `δ` of an operator `S` of order
`-∞`. -/
private theorem exists_norm_sub_conicLift_rTensor_le_and_norm_sub_sub_lt
    (hgE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hgF : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G F)
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    (hP : P - ∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
      (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ : ι' → Trivialization G (π G F)} [∀ j, MemTrivializationAtlas (τ j)]
    (hτ : ∀ j, (e' j).source ⊆ (τ j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r : ℝ} (hr : 0 < r)
    (hrm : r ≤ m) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m)),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G,
          ExternalTensor ℂ E₀ F⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ C, ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G,
            ExternalTensor ℂ E₀ F⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G, ExternalTensor ℂ E₁ F⟯,
          S ∈ sectionSmoothingPseudodifferentialOperators ∧
          ∃ TQ : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
              sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ S r (r - m) -
              (T - TQ)‖ < δ ∧
            ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
              (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
              ‖TQ - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁
                (∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
                  (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
                  ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
                  ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
                  ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
                  ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
                    (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i)
                      (hτ j)))
                  ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
                    (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i)
                      (hτ j)))
                  (((a i).rTensor G).conicLift ((fstL 2 ℝ _ _).comp
                    (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                      ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) r (r - m)‖ ≤
                C * ε ^ m := by
  intro T hT δ hδ
  have hm : 0 ≤ m := (hr.trans_le hrm).le
  obtain ⟨TQ, hTQ⟩ := exists_continuousLinearMap_eq_sum_sectionChartQuantization_tmul_of_normedSpace
    (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁)
    (b₁ := b₁) (F := F) hm he hE₀ hE₁ φ ψ a hψ₀ hρψ₀ r
  obtain ⟨C, hC⟩ := exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le_of_normedSpace
    (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁)
    (b₁ := b₁) hm he hE₀ hE₁ φ ψ a he' hτ hθ hθθ' hψ₀ hρψ₀ r TQ hTQ
  obtain ⟨S, hS, hTS⟩ := exists_mem_sectionSmoothing_norm_sub_sub_lt_rTensor
    (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁)
    (b₁ := b₁) hgE₀ hgF hP hψ₀ hρψ₀ hr hrm T TQ hT hTQ hδ
  exact ⟨C, S, hS, TQ, hTS, hC⟩

/-- **Classical approximations of `P ⊗ 1`, residual included.** On compact `M` and `N`, let
`P : Γ(E₀) → Γ(E₁)` differ by an operator of order `-∞` from a finite sum `∑ᵢ Op_{eᵢ}(aᵢ)` of chart
quantizations of classical symbols of order `m`, in charts `eᵢ` whose sources lie in the base
sets of the frames `t₀ i`, `t₁ i`, between Hermitian bundles, the metric of `E₀` smooth. Let `θⱼ`
be cutoffs in charts `e'ⱼ` of `N` whose pullbacks add up to `1`, with `θ'ⱼ = 1` on the support of
`θⱼ`, and let the Hermitian bundle `F` over `N` have a smooth metric. Read the sections of
`E₀ ⊠ F` and of `E₁ ⊠ F` with chart and frame data of `M × N`, those of `E₀ ⊠ F` with cutoffs
adding up to `1` and frame cutoffs equal to `1` over them. Let `0 < r ≤ m` and let
`T : H^r(M × N; E₀ ⊠ F) → H^{r - m}(M × N; E₁ ⊠ F)` be a continuous linear map sending every
pure tensor `s ⊠ u` to `P s ⊠ u`, such as the map of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_apply_tmul`.

Then for every `δ > 0` there is an operator `S` of order `-∞` on `M × N` such that for all
sufficiently small `ε > 0`, every conic cutoff `χ`, every frequency cutoff `f` and every
`R ≥ max 1 ε⁻¹`, the classical operator `Q_ε + S` is within `δ` of `T` in operator norm, where
`Q_ε` is the sum over the pairs `(eᵢ, e'ⱼ)` of the chart quantizations in the product charts of
the lifts of `aᵢ ⊗ 1` cut off near the axis of the first factor. -/
theorem exists_eventually_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_add_lt
    (hgE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hgF : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G F)
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    (hP : P - ∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
      (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ : ι' → Trivialization G (π G F)} [∀ j, MemTrivializationAtlas (τ j)]
    (hτ : ∀ j, (e' j).source ⊆ (τ j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r : ℝ} (hr : 0 < r)
    (hrm : r ≤ m) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m)),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G,
          ExternalTensor ℂ E₀ F⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G,
          ExternalTensor ℂ E₁ F⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G, F⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G,
            ExternalTensor ℂ E₀ F⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G, ExternalTensor ℂ E₁ F⟯,
          S ∈ sectionSmoothingPseudodifferentialOperators ∧
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) (χ : ConicCutoff)
            (f : FrequencyCutoff (CoordinateSpace (n + n'))) {R : ℝ} (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
            ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁
              ((∑ i, ∑ j, ((e i).prodEuclidean (e' j)).sectionChartQuantization
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
                ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
                ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
                ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
                ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₁ i)
                    (hτ j)))
                ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE₀ i)
                    (hτ j)))
                (((a i).rTensor G).conicLift ((fstL 2 ℝ _ _).comp
                  (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                    ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) + S)
              r (r - m)‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G) (ExternalTensor ℂ E₀ F)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G) (ExternalTensor ℂ E₁ F)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  intro T hT δ hδ
  have hm : 0 < m := hr.trans_le hrm
  -- The chart terms `TQ`, within `C ε ^ m` of `Q_ε`, and the residual `T - TQ`, within `δ / 2` of
  -- `S` of order `-∞`.
  obtain ⟨C, S, hS, TQ, hTS, hC⟩ := exists_norm_sub_conicLift_rTensor_le_and_norm_sub_sub_lt
    hgE₀ hgF he hE₀ hE₁ φ ψ a hP he' hτ hθ hθθ' hψ₀ hρψ₀ hr hrm T hT (half_pos hδ)
  -- Applied to `T` first, so that the normed group of the operators is synthesized before `hTS`
  -- is matched against the hypothesis of the closing step; the other order is much slower.
  have hclose := eventually_norm_sub_add_lt_of_norm_sub_sub_lt hm C T
  refine ⟨S, hS, (hclose hTS).mono fun ε hTSε hε χ f R hR₁ hR ↦ ?_⟩
  rw [sectionChartSobolevExtension_add_of_mem (m' := 0)
    (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        ..)
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hS) hψ₀ hρψ₀ le_rfl (by linarith)]
  exact hTSε _ (hC χ f hε hR₁ hR)

end Fst

/-! ### The operator `1 ⊗ Q` -/

section Snd

variable {n n' : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (CoordinateSpace n) M] [ChartedSpace (CoordinateSpace n') N]
  [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  [SecondCountableTopology M]
  [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N]
  [SecondCountableTopology N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {G₀ : Type*} [NormedAddCommGroup G₀] [NormedSpace ℂ G₀] [FiniteDimensional ℂ G₀]
  {F₀ : N → Type*} [TopologicalSpace (TotalSpace G₀ F₀)] [∀ y, NormedAddCommGroup (F₀ y)]
  [∀ y, InnerProductSpace ℂ (F₀ y)] [∀ y, FiniteDimensional ℂ (F₀ y)] [FiberBundle G₀ F₀]
  [VectorBundle ℝ G₀ F₀] [VectorBundle ℂ G₀ F₀]
  [ContMDiffVectorBundle ∞ G₀ F₀ 𝓘(ℝ, CoordinateSpace n')] [ContinuousFiberNorm G₀ F₀]
  {G₁ : Type*} [NormedAddCommGroup G₁] [NormedSpace ℂ G₁] [FiniteDimensional ℂ G₁]
  {F₁ : N → Type*} [TopologicalSpace (TotalSpace G₁ F₁)] [∀ y, NormedAddCommGroup (F₁ y)]
  [∀ y, InnerProductSpace ℂ (F₁ y)] [∀ y, FiniteDimensional ℂ (F₁ y)] [FiberBundle G₁ F₁]
  [VectorBundle ℝ G₁ F₁] [VectorBundle ℂ G₁ F₁]
  [ContMDiffVectorBundle ∞ G₁ F₁ 𝓘(ℝ, CoordinateSpace n')]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V G₀) (π _ (ExternalTensor ℂ E F₀))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V G₀)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V G₁) (π _ (ExternalTensor ℂ E F₁))}
  [∀ k, MemTrivializationAtlas (T₁ k)]
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet} {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V G₁)}
  {m : ℝ}

omit [SecondCountableTopology M] [SecondCountableTopology N] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm G₀ F₀] in
/-- The chart terms `1 ⊗ ∑ᵢ Op_{e'ᵢ}(bᵢ)` of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_sum_sectionChartQuantization`
read with the real structure `NormedSpace.toModule` of the fibres of the external tensor products,
for `q = r - m`. -/
private theorem exists_continuousLinearMap_eq_tmul_sum_sectionChartQuantization_of_normedSpace
    (hm : 0 ≤ m)
    {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∃ TQ : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀,
          ExternalTensor ℂ E F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] (∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i)
          (φ i) (ψ i) (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
          (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i)) u p.2 :
          ExternalTensor ℂ E F₁ p)) →
        TQ (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') := by
  obtain ⟨TQ, hTQ⟩ :=
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₀ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₁ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_sum_sectionChartQuantization
      (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
    (hρ₁ := hρ₁) (b₁ := b₁) (E := E) hm he' hτ₀ hτ₁ φ ψ b hψ₀ hρψ₀ (r := r) le_rfl
  -- `TQ` was built under `Module.complexToReal`, and the goal is stated under
  -- `NormedSpace.toModule`. The real structure of the fibres is `NormedSpace.complexToReal`,
  -- whose `NormedSpace.toModule` unfolds to `Module.complexToReal`; the two agree at
  -- reducible-and-instances transparency, so unification accepts `hTQ` here.
  exact ⟨TQ, hTQ⟩

omit [SecondCountableTopology M] [SecondCountableTopology N] [ContinuousFiberNorm V E]
  [ContinuousFiberNorm G₀ F₀] in
/-- The operator-norm estimate
`TauCeti.exists_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_le` of the chart terms,
read with the real structure `NormedSpace.toModule` of the fibres of the external tensor
products. -/
private theorem exists_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_le_of_normedSpace
    (hm : 0 ≤ m)
    {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    {ι' : Type*} [Fintype ι'] {e : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι' → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (t j)]
    (hE : ∀ j, (e j).source ⊆ (t j).baseSet) {θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) (r : ℝ) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ TQ : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀,
          ExternalTensor ℂ E F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] (∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i)
          (φ i) (ψ i) (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
          (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i)) u p.2 :
          ExternalTensor ℂ E F₁ p)) →
        TQ (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∃ C, ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
        (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
        ‖TQ - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁
          (∑ i, ∑ j, ((e j).prodEuclidean (e' i)).sectionChartQuantization
            (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
            ((t j).externalTensor ℂ (τ₀ i)) ((t j).externalTensor ℂ (τ₁ i))
            ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i))
            ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
            ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₁ i)))
            ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
              (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j) (hτ₀ i)))
            (((b i).lTensor V).conicLift ((sndL 2 ℝ _ _).comp
              (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) r (r - m)‖ ≤
          C * ε ^ m := by
  intro TQ hTQ
  obtain ⟨C, -, hC⟩ :=
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₀ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₁ p) := fun _ ↦ Module.complexToReal _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    exists_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_le
      (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
    (hρ₁ := hρ₁) (b₁ := b₁) hm he' hτ₀ hτ₁ φ ψ b he hE hθ hθθ' hψ₀ hρψ₀ r
  -- `hC` expects its hypothesis under `Module.complexToReal`, and `hTQ` is stated under
  -- `NormedSpace.toModule`. The real structure of the fibres is `NormedSpace.complexToReal`,
  -- whose `NormedSpace.toModule` unfolds to `Module.complexToReal`; the two agree at
  -- reducible-and-instances transparency, so unification accepts `hTQ` here.
  exact ⟨C, fun χ f ε R hε hR₁ hR ↦ hC χ f hε hR₁ hR TQ fun s u σ σ' hσ hσ' ↦ hTQ σ σ' s u hσ hσ'⟩

/-- The residual of `1 ⊗ Q`: if `T` and `T'` amplify operators `Q` and `Q'` whose difference has
order `-∞`, then `T - T'` is within any `δ > 0` of an operator of order `-∞` on `M × N`, by
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul`. -/
private theorem exists_mem_sectionSmoothing_norm_sub_sub_lt_lTensor
    (hgE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hgF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G₀ F₀)
    {Q Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯}
    (hQQ' : Q - Q' ∈ sectionSmoothingPseudodifferentialOperators)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r : ℝ} (hr : 0 < r)
    (hrm : r ≤ m) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ T T' : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀,
          ExternalTensor ℂ E F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] Q u p.2 : ExternalTensor ℂ E F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀,
          ExternalTensor ℂ E F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] Q' u p.2 : ExternalTensor ℂ E F₁ p)) →
        T' (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀,
            ExternalTensor ℂ E F₀⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁, ExternalTensor ℂ E F₁⟯,
          S ∈ sectionSmoothingPseudodifferentialOperators ∧
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ S r (r - m) -
              (T - T')‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₁ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T T' hT hT' δ hδ
  refine exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul
    (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
    (hρ₁ := hρ₁) (b₁ := b₁) hgE hgF₀ (A := LinearMap.id)
    id_mem_sectionClassicalPseudodifferentialOperators
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hQQ') hψ₀ hρψ₀ hr (q := r - m) (by linarith) (T - T') (fun σ σ' s u hσ hσ' ↦ ?_) hδ
  rw [sub_apply, hT σ (s.externalTensorComplex (Q u)).prodEuclideanChartedSpace s u hσ
      fun p ↦ by simp,
    hT' σ (s.externalTensorComplex (Q' u)).prodEuclideanChartedSpace s u hσ fun p ↦ by simp,
    ← map_sub]
  congr 1
  ext p
  simp [hσ', ← ExternalTensor.tmul_sub]

/-- The two parts of the approximation of `1 ⊗ Q`: the chart terms `TQ`, within `C ε ^ m` of the
product-chart sums `Q_ε`, and the residual `T - TQ`, within `δ` of an operator `S` of order
`-∞`. -/
private theorem exists_norm_sub_conicLift_lTensor_le_and_norm_sub_sub_lt
    (hgE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hgF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G₀ F₀)
    {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯}
    (hQ : Q - ∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i) (φ i) (ψ i)
      (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
      (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {ι' : Type*} [Fintype ι'] {e : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι' → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (t j)]
    (hE : ∀ j, (e j).source ⊆ (t j).baseSet) {θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r : ℝ} (hr : 0 < r)
    (hrm : r ≤ m) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀,
          ExternalTensor ℂ E F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] Q u p.2 : ExternalTensor ℂ E F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ C, ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀,
            ExternalTensor ℂ E F₀⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁, ExternalTensor ℂ E F₁⟯,
          S ∈ sectionSmoothingPseudodifferentialOperators ∧
          ∃ TQ : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
              sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ S r (r - m) -
              (T - TQ)‖ < δ ∧
            ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
              (hε : 0 < ε) (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
              ‖TQ - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁
                (∑ i, ∑ j, ((e j).prodEuclidean (e' i)).sectionChartQuantization
                  (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
                  ((t j).externalTensor ℂ (τ₀ i)) ((t j).externalTensor ℂ (τ₁ i))
                  ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i))
                  ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
                  ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                    (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j)
                      (hτ₁ i)))
                  ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                    (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j)
                      (hτ₀ i)))
                  (((b i).lTensor V).conicLift ((sndL 2 ℝ _ _).comp
                    (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                      ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) r (r - m)‖ ≤
                C * ε ^ m := by
  intro T hT δ hδ
  have hm : 0 ≤ m := (hr.trans_le hrm).le
  obtain ⟨TQ, hTQ⟩ := exists_continuousLinearMap_eq_tmul_sum_sectionChartQuantization_of_normedSpace
    (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
    (hρ₁ := hρ₁) (b₁ := b₁) (E := E) hm he' hτ₀ hτ₁ φ ψ b hψ₀ hρψ₀ r
  obtain ⟨C, hC⟩ := exists_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_le_of_normedSpace
    (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
    (hρ₁ := hρ₁) (b₁ := b₁) hm he' hτ₀ hτ₁ φ ψ b he hE hθ hθθ' hψ₀ hρψ₀ r TQ hTQ
  obtain ⟨S, hS, hTS⟩ := exists_mem_sectionSmoothing_norm_sub_sub_lt_lTensor
    (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
    (hρ₁ := hρ₁) (b₁ := b₁) hgE hgF₀ hQ hψ₀ hρψ₀ hr hrm T TQ hT hTQ hδ
  exact ⟨C, S, hS, TQ, hTS, hC⟩

/-- **Classical approximations of `1 ⊗ Q`, residual included.** On compact `M` and `N`, let
`Q : Γ(F₀) → Γ(F₁)` differ by an operator of order `-∞` from a finite sum `∑ᵢ Op_{e'ᵢ}(bᵢ)` of
chart quantizations of classical symbols of order `m`, in charts `e'ᵢ` whose sources lie in the
base sets of the frames `τ₀ i`, `τ₁ i`, between Hermitian bundles, the metric of `F₀` smooth. Let
`θⱼ` be cutoffs in charts `eⱼ` of `M` whose pullbacks add up to `1`, with `θ'ⱼ = 1` on the support
of `θⱼ`, and let the Hermitian bundle `E` over `M` have a smooth metric. Read the sections of
`E ⊠ F₀` and of `E ⊠ F₁` with chart and frame data of `M × N`, those of `E ⊠ F₀` with cutoffs
adding up to `1` and frame cutoffs equal to `1` over them. Let `0 < r ≤ m` and let
`T : H^r(M × N; E ⊠ F₀) → H^{r - m}(M × N; E ⊠ F₁)` be a continuous linear map sending every
pure tensor `s ⊠ u` to `s ⊠ Q u`, such as the map of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_apply`.

Then for every `δ > 0` there is an operator `S` of order `-∞` on `M × N` such that for all
sufficiently small `ε > 0`, every conic cutoff `χ`, every frequency cutoff `f` and every
`R ≥ max 1 ε⁻¹`, the classical operator `Q_ε + S` is within `δ` of `T` in operator norm, where
`Q_ε` is the sum over the pairs `(e'ᵢ, eⱼ)` of the chart quantizations in the product charts of
the lifts of `1 ⊗ bᵢ` cut off near the axis of the second factor. -/
theorem exists_eventually_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_add_lt
    (hgE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hgF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G₀ F₀)
    {ι : Type*} [Fintype ι] {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯}
    (hQ : Q - ∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i) (φ i) (ψ i)
      (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
      (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {ι' : Type*} [Fintype ι'] {e : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι' → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (t j)]
    (hE : ∀ j, (e j).source ⊆ (t j).baseSet) {θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r : ℝ} (hr : 0 < r)
    (hrm : r ≤ m) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀,
          ExternalTensor ℂ E F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁,
          ExternalTensor ℂ E F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] Q u p.2 : ExternalTensor ℂ E F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₀,
            ExternalTensor ℂ E F₀⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V G₁, ExternalTensor ℂ E F₁⟯,
          S ∈ sectionSmoothingPseudodifferentialOperators ∧
          ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (hε : 0 < ε) (χ : ConicCutoff)
            (f : FrequencyCutoff (CoordinateSpace (n + n'))) {R : ℝ} (hR₁ : 1 ≤ R), ε⁻¹ ≤ R →
            ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁
              ((∑ i, ∑ j, ((e j).prodEuclidean (e' i)).sectionChartQuantization
                  (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
                  ((t j).externalTensor ℂ (τ₀ i)) ((t j).externalTensor ℂ (τ₁ i))
                  ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i))
                  ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
                  ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                    (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j)
                      (hτ₁ i)))
                  ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                    (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hE j)
                      (hτ₀ i)))
                  (((b i).lTensor V).conicLift ((sndL 2 ℝ _ _).comp
                    (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                      ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) + S)
              r (r - m)‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₁ p) := fun _ ↦ NormedSpace.toModule
  have : VectorBundle ℝ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : VectorBundle ℝ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₀) (ExternalTensor ℂ E F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V G₁) (ExternalTensor ℂ E F₁)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  intro T hT δ hδ
  have hm : 0 < m := hr.trans_le hrm
  -- The chart terms `TQ`, within `C ε ^ m` of `Q_ε`, and the residual `T - TQ`, within `δ / 2` of
  -- `S` of order `-∞`.
  obtain ⟨C, S, hS, TQ, hTS, hC⟩ := exists_norm_sub_conicLift_lTensor_le_and_norm_sub_sub_lt
    hgE hgF₀ he' hτ₀ hτ₁ φ ψ b hQ he hE hθ hθθ' hψ₀ hρψ₀ hr hrm T hT (half_pos hδ)
  -- Applied to `T` first, so that the normed group of the operators is synthesized before `hTS`
  -- is matched against the hypothesis of the closing step; the other order is much slower.
  have hclose := eventually_norm_sub_add_lt_of_norm_sub_sub_lt hm C T
  refine ⟨S, hS, (hclose hTS).mono fun ε hTSε hε χ f R hR₁ hR ↦ ?_⟩
  rw [sectionChartSobolevExtension_add_of_mem (m' := 0)
    (Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
        ..)
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hS) hψ₀ hρψ₀ le_rfl (by linarith)]
  exact hTSε _ (hC χ f hε hR₁ hR)

end Snd

end TauCeti
