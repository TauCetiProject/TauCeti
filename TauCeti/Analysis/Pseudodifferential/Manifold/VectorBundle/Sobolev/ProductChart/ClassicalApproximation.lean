/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Sobolev.ProductChart.SmoothingApproximation
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Classical approximations of `P ⊗ 1` and `1 ⊗ Q` in operator norm

Let `M` and `N` be compact manifolds modelled on `ℝⁿ` and `ℝⁿ²`, charted together on `ℝⁿ⁺ⁿ²` by
the product charts (`TauCeti.prodEuclideanChartedSpace`), and let `E`, `F` be Hermitian bundles over
`M` and `E₂`, `F₂` Hermitian bundles over `N`, the metrics of `E` and `E₂` smooth. The entries of
the even-to-odd block of the external product `D_P ⊗ 1 + Γ ⊗ D_Q` are amplifications `P ⊗ 1` of
operators `P : Γ(E) → Γ(F)` on `M` and `1 ⊗ Q` of operators `Q : Γ(E₂) → Γ(F₂)` on `N`. They are
not pseudodifferential operators on `M × N`. This file shows that, from `H^r` to `H^{r - m}` for
`0 < r ≤ m`, they are limits in operator norm of classical operators of order `m` on `M × N` of an
explicit form.

Let `P = ∑ᵢ Op_{eᵢ}(aᵢ) + S₀` be split into chart quantizations of classical symbols `aᵢ` of order
`m` and an operator `S₀` of order `-∞`, as every classical operator on a compact manifold is
(`TauCeti.exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators`),
and let `θⱼ` be cutoffs in charts `e'ⱼ` of `N` whose pullbacks add up to `1`. For a conic cutoff
`χ`, a frequency cutoff `f`, `ε > 0` and `R ≥ max 1 ε⁻¹`, let `Q_ε` be the classical operator of
order `m` on `M × N` given by the sum over the pairs `(eᵢ, e'ⱼ)` of the product-chart quantizations
of the lifts of `aᵢ ⊗ 1`, cut off in a cone of angular size `ε` around the axis where the first
factor has no frequency (`TauCeti.ClassicalSymbol.conicLift`). If
`T : H^r(M × N; E ⊠ E₂) → H^{r - m}(M × N; F ⊠ E₂)` sends every pure tensor `s ⊠ u` to `P s ⊠ u`,
then for every `δ > 0` there are an operator `S` of order `-∞` on `M × N` and `ε₀ > 0` such that
for all such `χ`, `f`, `ε ≤ ε₀` and `R`

`‖T - (Q_ε + S)‖ < δ`

for the extension of `Q_ε + S` to these Sobolev spaces; this is
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_conicLift_rTensor_add_lt`.
The same holds for `1 ⊗ Q`, with the lifts of `1 ⊗ bᵢ` cut off around the axis of the second
factor; this is
`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_conicLift_lTensor_add_lt`.
The case `m = r = 1` gives approximations from `H¹(M × N)` to `H⁰(M × N)`, which is `L²(M × N)`
up to an equivalence (`TauCeti.sectionChartSobolevSpaceZeroEquivLpSection`).

More generally, for `m > 0`, `0 < r`, `q ≤ 0` and `q ≤ r - m`, the same approximations hold from
`H^r` to `H^q`, with the bundles `E ⊠ E₂` read with the real structure `NormedSpace.toModule`
(`TauCeti.exists_norm_sectionChartSobolevExtension_conicLift_rTensor_add_sub_lt` and
`TauCeti.exists_norm_sectionChartSobolevExtension_conicLift_lTensor_add_sub_lt`). There the chart
terms are estimated from `H^r` to `H^{r - m}` and then included into `H^q`, which does not increase
norms (`TauCeti.norm_sectionChartSobolevInclusion_le`), and `ε₀` comes from
`Real.exists_pos_forall_mul_rpow_le`.

The approximants have the form used for the classical approximations `D_ε⁺` of the even-to-odd
block: an approximant differs from the sum of the product-chart quantizations by an operator of
order `-∞`, so blocks assembled from them meet the hypothesis on their entries of
`TauCeti.re_inner_sectionClassicalPrincipalSymbol_blockLinearMap_pos_of_sub_sum_sum_mem`, which
makes their principal symbols positive relative to the uncut block. Classical operators within a
small `δ` of the block with that property are the input of the comparison of its equivariant index
with that of a quantization of the cut-off external product,
`TauCeti.exists_pos_equivariantIndex_eq_sectionChartSobolevEquivariantIndex_of_re_inner_uncut_pos`.

## The argument

Write `P = P₀ + (P - P₀)` with `P₀ = ∑ᵢ Op_{eᵢ}(aᵢ)`. The amplification `(P - P₀) ⊗ 1` of the
operator `P - P₀` of order `-∞` acts from `H^r` to `H^{r - m}`, since `r - m ≤ 0 ≤ r`
(`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero`), and the
difference `T - (P - P₀) ⊗ 1` sends `s ⊠ u` to `P₀ s ⊠ u`. The chart estimate
`‖T - (P - P₀) ⊗ 1 - Q_ε‖ ≤ C ε ^ m`
(`TauCeti.exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le`) holds uniformly in
`χ`, `f`, `ε` and `R`, and `m > 0`, so `C ε ^ m < δ / 2` once `ε` is small. Independently, since
`r > 0`, the amplification `(P - P₀) ⊗ 1` is within `δ / 2` of an operator `S` of order `-∞`
(`TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul`).
The extension of `Q_ε + S` is the sum of the extensions
(`TauCeti.sectionChartSobolevExtension_add_of_mem`).

The fibres of the external tensor products carry the real structure `Module.complexToReal`, as in
`TauCeti.exists_norm_sub_projection_externalTensor_apply_le`.

## Main results

* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_conicLift_rTensor_add_lt`
  states that `P ⊗ 1` is within any `δ > 0` of `Q_ε + S` for all small `ε`, with `S` of order
  `-∞`.
* `TauCeti.exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_conicLift_lTensor_add_lt`
  states the same for `1 ⊗ Q`.
* `TauCeti.exists_norm_sectionChartSobolevExtension_conicLift_rTensor_add_sub_lt` and
  `TauCeti.exists_norm_sectionChartSobolevExtension_conicLift_lTensor_add_sub_lt`: the same
  approximations from `H^r` to `H^q` for `0 < r`, `q ≤ 0` and `q ≤ r - m`.

## References

* M. F. Atiyah and I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §9, pp. 526–530 (the operators `P ⊗ 1` and `1 ⊗ Q` on a product).
-/

public section

noncomputable section

open Bundle Set Function
open scoped ContDiff Manifold TensorProduct Distributions

namespace TauCeti

attribute [local instance] prodEuclideanChartedSpace isManifold_prodEuclideanChartedSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [∀ x, FiniteDimensional ℂ (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)] [ContinuousFiberNorm V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [∀ x, FiniteDimensional ℂ (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {n₂ : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n₂) N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n₂) ∞ N] [CompactSpace N]
  [SecondCountableTopology N]
  {V₂ : Type*} [NormedAddCommGroup V₂] [NormedSpace ℂ V₂] [FiniteDimensional ℂ V₂]
  {E₂ : N → Type*} [TopologicalSpace (TotalSpace V₂ E₂)] [∀ y, NormedAddCommGroup (E₂ y)]
  [∀ y, InnerProductSpace ℂ (E₂ y)] [∀ y, FiniteDimensional ℂ (E₂ y)] [FiberBundle V₂ E₂]
  [VectorBundle ℝ V₂ E₂] [VectorBundle ℂ V₂ E₂]
  [ContMDiffVectorBundle ∞ V₂ E₂ 𝓘(ℝ, CoordinateSpace n₂)] [ContinuousFiberNorm V₂ E₂]
  {W₂ : Type*} [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
  {F₂ : N → Type*} [TopologicalSpace (TotalSpace W₂ F₂)] [∀ y, NormedAddCommGroup (F₂ y)]
  [∀ y, InnerProductSpace ℂ (F₂ y)] [∀ y, FiniteDimensional ℂ (F₂ y)] [FiberBundle W₂ F₂]
  [VectorBundle ℝ W₂ F₂] [VectorBundle ℂ W₂ F₂]
  [ContMDiffVectorBundle ∞ W₂ F₂ 𝓘(ℝ, CoordinateSpace n₂)]
  {κ₀ ι₀ : Type*} [Fintype κ₀] [Fintype ι₀]
  {c₀ : κ₀ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₀ : ∀ k, c₀ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₀ : ∀ k, 𝓓(⟨(c₀ k).target, (c₀ k).open_target⟩, ℝ)}
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V V₂) (π _ (ExternalTensor ℂ E E₂))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet} {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V V₂)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n₂))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n₂)) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)), M × N; ℝ⟯}

/-! ### Adding the approximations of the two parts -/

section Sum

variable {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ W W₂) (π _ (ExternalTensor ℂ F F₂))}
  [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
  {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ W W₂)}

omit [CompactSpace M] [SecondCountableTopology M] [∀ x, FiniteDimensional ℂ (E x)]
  [ContinuousFiberNorm V E] [∀ x, FiniteDimensional ℂ (F x)] [CompactSpace N]
  [SecondCountableTopology N] [∀ y, FiniteDimensional ℂ (E₂ y)] [ContinuousFiberNorm V₂ E₂]
  [∀ y, FiniteDimensional ℂ (F₂ y)] in
/-- Let `m > 0`, `C ≥ 0`, `δ > 0` and `0 < ε ≤ (δ / (2 (C + 1))) ^ m⁻¹`. If a classical operator
`A` of order `m` is within `C ε ^ m` of `T - T_S` and an operator `S` of order `-∞` within `δ / 2`
of `T_S`, as maps `H^r → H^{r - m}`, then `A + S` is within `δ` of `T`: the choice of `ε` makes
`C ε ^ m < δ / 2`. -/
private theorem norm_sub_sectionChartSobolevExtension_add_lt {m : ℝ} (hm : 0 < m)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r : ℝ} :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
    letI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ {A S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
        ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W W₂, ExternalTensor ℂ F F₂⟯},
      A ∈ sectionClassicalPseudodifferentialOperators m →
      S ∈ sectionSmoothingPseudodifferentialOperators →
    ∀ {T TS : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m)} {C ε δ : ℝ},
      0 ≤ C → 0 < δ → 0 < ε → ε ≤ (δ / (2 * (C + 1))) ^ m⁻¹ →
      ‖T - TS - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ A r (r - m)‖ ≤
        C * ε ^ m →
      ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ S r (r - m) - TS‖ <
        δ / 2 →
      ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (A + S) r (r - m)‖ <
        δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  let : ∀ p, Module ℝ (ExternalTensor ℂ F F₂ p) := fun _ ↦ Module.complexToReal _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W W₂) (ExternalTensor ℂ F F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro A S hA hS T TS C ε δ hC hδ hε hεε₀ hTA hTS
  -- `C ε ^ m ≤ C δ / (2 (C + 1)) < δ / 2`.
  have hε₀ : ε ^ m ≤ δ / (2 * (C + 1)) :=
    calc ε ^ m ≤ ((δ / (2 * (C + 1))) ^ m⁻¹) ^ m := by gcongr
      _ = δ / (2 * (C + 1)) := Real.rpow_inv_rpow (by positivity) hm.ne'
  have hCε : C * ε ^ m < δ / 2 :=
    calc C * ε ^ m ≤ C * (δ / (2 * (C + 1))) := by gcongr
      _ < δ / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith
  rw [sectionChartSobolevExtension_add_of_mem hA
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m
      hS) hψ₀ hρψ₀ le_rfl le_rfl]
  set A' := sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ A r (r - m)
  set S' := sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ S r (r - m)
  have h : T - (A' + S') = (T - TS - A') - (S' - TS) := by abel
  rw [h]
  linarith [norm_sub_le (T - TS - A') (S' - TS)]

end Sum

/-! ### The operator `P ⊗ 1` -/

section Fst

variable {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ W V₂) (π _ (ExternalTensor ℂ F E₂))}
  [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
  {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ W V₂)}

omit [SecondCountableTopology M] [∀ x, FiniteDimensional ℂ (E x)] [ContinuousFiberNorm V E]
  [∀ x, FiniteDimensional ℂ (F x)] [SecondCountableTopology N] [∀ y, FiniteDimensional ℂ (E₂ y)]
  [ContinuousFiberNorm V₂ E₂] in
/-- Splitting `P ⊗ 1` along `P = Q + (P - Q)`: for `Q` with `P - Q` classical of order `0`, a
map `T` sending every pure tensor `s ⊠ u` to `P s ⊠ u` is `T' + T_S`, where `T_S` is the map of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero` sending `s ⊠ u`
to `(P - Q) s ⊠ u`, so that `T' = T - T_S` sends `s ⊠ u` to `Q s ⊠ u`. -/
private theorem exists_sub_apply_eq_apply_tmul
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hPQ : P - Q ∈ sectionClassicalPseudodifferentialOperators 0)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hr : 0 ≤ r)
    (hq : q ≤ 0) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ Module.complexToReal _
    letI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂,
          ExternalTensor ℂ F E₂⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ F E₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∃ TS : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
          sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
        (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
            ExternalTensor ℂ E E₂⟯)
          (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂,
            ExternalTensor ℂ F E₂⟯)
          (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
          (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E E₂ p)) →
          (∀ p, σ' p = ((P - Q) s p.1 ⊗ₜ[ℂ] LinearMap.id (R := ℂ) u p.2 :
            ExternalTensor ℂ F E₂ p)) →
          TS (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
            toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') ∧
        ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
          (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
            ExternalTensor ℂ E E₂⟯)
          (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂,
            ExternalTensor ℂ F E₂⟯),
          (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E E₂ p)) →
          (∀ p, σ' p = (Q s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ F E₂ p)) →
          (T - TS) (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
            toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ' := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  let : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ Module.complexToReal _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T hT
  obtain ⟨TS, hTS⟩ :=
    exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero
      (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
      (hρ₁ := hρ₁) (b₁ := b₁) (P - Q) LinearMap.id hPQ
      id_mem_sectionClassicalPseudodifferentialOperators hψ₀ hρψ₀ hr hq
  refine ⟨TS, hTS, fun s u σ σ' hσ hσ' ↦ ?_⟩
  rw [sub_apply, hT σ ((P s).externalTensorComplex u).prodEuclideanChartedSpace s u hσ fun p ↦
      (ContMDiffSection.prodEuclideanChartedSpace_apply _ p).trans
        (ContMDiffSection.externalTensorComplex_apply _ _ p),
    hTS σ (((P - Q) s).externalTensorComplex u).prodEuclideanChartedSpace s u hσ fun p ↦
      (ContMDiffSection.prodEuclideanChartedSpace_apply _ p).trans
        (ContMDiffSection.externalTensorComplex_apply _ _ p), ← map_sub]
  refine congrArg _ (ContMDiffSection.ext fun p ↦ ?_)
  simp only [hσ', ContMDiffSection.coe_sub, Pi.sub_apply, LinearMap.sub_apply,
    ContMDiffSection.prodEuclideanChartedSpace_apply, ContMDiffSection.externalTensorComplex_apply]
  rw [← ExternalTensor.sub_tmul, sub_sub_cancel]

/-- **`P ⊗ 1` is a norm limit of classical operators on `M × N`.** On compact `M` and `N`, let
`E`, `F` be Hermitian bundles over `M` and `E₂` one over `N`, the metrics of `E` and `E₂` smooth,
and let `P : Γ(E) → Γ(F)` differ by an operator of order `-∞` from a finite sum
`∑ᵢ Op_{eᵢ}(aᵢ)` of chart quantizations of classical symbols of order `m`, in charts `eᵢ` of `M`
whose sources lie in the base sets of the frames. Let `θⱼ`, `θ'ⱼ` be cutoffs in charts `e'ⱼ` of
`N`, the pullbacks of the `θⱼ` adding up to `1` and `θ'ⱼ = 1` on the support of `θⱼ`. Read the
sections of `E ⊠ E₂` and `F ⊠ E₂` with chart and frame data of `M × N`, those of `E ⊠ E₂` with
cutoffs adding up to `1` and frame cutoffs equal to `1` over them, and let `0 < r ≤ m`. Let
`T : H^r(M × N; E ⊠ E₂) → H^{r - m}(M × N; F ⊠ E₂)` send every pure tensor `s ⊠ u` to `P s ⊠ u`.

Then for every `δ > 0` there are an operator `S` of order `-∞` on `M × N` and `ε₀ > 0` such
that for every conic cutoff `χ`, frequency cutoff `f`, `0 < ε ≤ ε₀` and `R ≥ max 1 ε⁻¹`,
`‖T - (Q_ε + S)‖ < δ`, for the extension to these Sobolev spaces of the sum of `S` and the
classical operator `Q_ε` of order `m`, the sum over the pairs `(eᵢ, e'ⱼ)` of the product-chart
quantizations of the lifts of `aᵢ ⊗ 1` cut off near the axis of the first factor. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_conicLift_rTensor_add_lt
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {m : ℝ} {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V (π V E)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization W (π W F)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (hE₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (hE₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V W m)
    (hP : P - ∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
      (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n₂)}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N)
    {τ : ι' → Trivialization V₂ (π V₂ E₂)} [∀ j, MemTrivializationAtlas (τ j)]
    (hτ : ∀ j, (e' j).source ⊆ (τ j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r : ℝ} (hr : 0 < r)
    (hrm : r ≤ m) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ Module.complexToReal _
    letI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m)),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂,
          ExternalTensor ℂ F E₂⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ F E₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
            ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ W V₂,
            ExternalTensor ℂ F E₂⟯,
          S ∈ sectionSmoothingPseudodifferentialOperators ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n₂))) {ε R : ℝ}
          (hε : 0 < ε) (hR₁ : 1 ≤ R), ε ≤ ε₀ → ε⁻¹ ≤ R →
            ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ ((∑ i, ∑ j,
              ((e i).prodEuclidean (e' j)).sectionChartQuantization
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
                (((a i).rTensor V₂).conicLift ((WithLp.fstL 2 ℝ _ _).comp
                  (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                    ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) + S)
              r (r - m)‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  let : ∀ p, Module ℝ (ExternalTensor ℂ F E₂ p) := fun _ ↦ Module.complexToReal _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ W V₂) (ExternalTensor ℂ F E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T hT δ hδ
  have hm : 0 < m := hr.trans_le hrm
  set Q := ∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
    (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE₁ i))
    (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE₀ i)) (a i)
  -- `T - T_S` is the amplification `Q ⊗ 1`, and `T_S` that of `(P - Q) ⊗ 1`. The witnesses below
  -- are taken with `Exists.choose`: case analysis on these hypotheses would re-check the large
  -- goal, whose instances unfold slowly.
  have hdec := exists_sub_apply_eq_apply_tmul
    (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
    (hρ₁ := hρ₁) (b₁ := b₁) (Q := Q)
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hP) hψ₀ hρψ₀ hr.le (q := r - m) (by linarith) T hT
  -- `Q ⊗ 1` is within `C ε ^ m` of the classical approximations, and `(P - Q) ⊗ 1` within `δ / 2`
  -- of an operator of order `-∞`.
  have hchart :=
    exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm.le he hE₀ hE₁ φ ψ a he' hτ hθ
      hθθ' hψ₀ hρψ₀ r
  have hsm :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul
      (T₁ := T₁) (hρ₁ := hρ₁) (b₁ := b₁) hE hE₂
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
        hP) id_mem_sectionClassicalPseudodifferentialOperators hψ₀ hρψ₀ hr
      (q := r - m) (by linarith) hdec.choose hdec.choose_spec.1 (half_pos hδ)
  refine ⟨hsm.choose, hsm.choose_spec.1, (δ / (2 * (hchart.choose + 1))) ^ m⁻¹,
    Real.rpow_pos_of_pos (div_pos hδ (by linarith [hchart.choose_spec.1])) _,
    fun χ f ε R hε hR₁ hεε₀ hR ↦ ?_⟩
  refine norm_sub_sectionChartSobolevExtension_add_lt hm hψ₀ hρψ₀ ?_
    hsm.choose_spec.1 hchart.choose_spec.1 hδ hε hεε₀
    (hchart.choose_spec.2 χ f hε hR₁ hR _ hdec.choose_spec.2) hsm.choose_spec.2
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _

end Fst

/-! ### The operator `1 ⊗ P` for an operator `P` on `N` -/

section Snd

variable {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V W₂) (π _ (ExternalTensor ℂ E F₂))}
  [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
  {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V W₂)}

omit [SecondCountableTopology M] [∀ x, FiniteDimensional ℂ (E x)] [ContinuousFiberNorm V E]
  [SecondCountableTopology N] [∀ y, FiniteDimensional ℂ (E₂ y)] [ContinuousFiberNorm V₂ E₂]
  [∀ y, FiniteDimensional ℂ (F₂ y)] in
/-- Splitting `1 ⊗ P` along `P = Q + (P - Q)`: for `Q` with `P - Q` classical of order `0`, a
map `T` sending every pure tensor `s ⊠ u` to `s ⊠ P u` is `T' + T_S`, where `T_S` is the map of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero` sending `s ⊠ u`
to `s ⊠ (P - Q) u`, so that `T' = T - T_S` sends `s ⊠ u` to `s ⊠ Q u`. -/
private theorem exists_sub_apply_eq_tmul_apply
    {P Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    (hPQ : P - Q ∈ sectionClassicalPseudodifferentialOperators 0)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r q : ℝ} (hr : 0 ≤ r)
    (hq : q ≤ 0) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ Module.complexToReal _
    letI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂,
          ExternalTensor ℂ E F₂⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] P u p.2 : ExternalTensor ℂ E F₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∃ TS : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
          sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
        (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
            ExternalTensor ℂ E E₂⟯)
          (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂,
            ExternalTensor ℂ E F₂⟯)
          (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
          (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E E₂ p)) →
          (∀ p, σ' p = (LinearMap.id (R := ℂ) s p.1 ⊗ₜ[ℂ] (P - Q) u p.2 :
            ExternalTensor ℂ E F₂ p)) →
          TS (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
            toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') ∧
        ∀ (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯)
          (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
            ExternalTensor ℂ E E₂⟯)
          (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂,
            ExternalTensor ℂ E F₂⟯),
          (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E E₂ p)) →
          (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] Q u p.2 : ExternalTensor ℂ E F₂ p)) →
          (T - TS) (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
            toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ' := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ Module.complexToReal _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T hT
  obtain ⟨TS, hTS⟩ :=
    exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_of_mem_zero
      (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
      (hρ₁ := hρ₁) (b₁ := b₁) LinearMap.id (P - Q)
      id_mem_sectionClassicalPseudodifferentialOperators hPQ hψ₀ hρψ₀ hr hq
  refine ⟨TS, hTS, fun s u σ σ' hσ hσ' ↦ ?_⟩
  rw [sub_apply, hT σ (s.externalTensorComplex (P u)).prodEuclideanChartedSpace s u hσ fun p ↦
      (ContMDiffSection.prodEuclideanChartedSpace_apply _ p).trans
        (ContMDiffSection.externalTensorComplex_apply _ _ p),
    hTS σ (s.externalTensorComplex ((P - Q) u)).prodEuclideanChartedSpace s u hσ fun p ↦
      (ContMDiffSection.prodEuclideanChartedSpace_apply _ p).trans
        (ContMDiffSection.externalTensorComplex_apply _ _ p), ← map_sub]
  refine congrArg _ (ContMDiffSection.ext fun p ↦ ?_)
  simp only [hσ', ContMDiffSection.coe_sub, Pi.sub_apply, LinearMap.sub_apply,
    ContMDiffSection.prodEuclideanChartedSpace_apply, ContMDiffSection.externalTensorComplex_apply]
  rw [← ExternalTensor.tmul_sub, sub_sub_cancel]

/-- **`1 ⊗ P` is a norm limit of classical operators on `M × N`.** On compact `M` and `N`, let
`E` be a Hermitian bundle over `M` and `E₂`, `F₂` Hermitian bundles over `N`, the metrics of `E`
and `E₂` smooth, and let `P : Γ(E₂) → Γ(F₂)` differ by an operator of order `-∞` from a finite sum
`∑ᵢ Op_{e'ᵢ}(bᵢ)` of chart quantizations of classical symbols of order `m`, in charts `e'ᵢ` of `N`
whose sources lie in the base sets of the frames. Let `θⱼ`, `θ'ⱼ` be cutoffs in charts `eⱼ` of
`M`, the pullbacks of the `θⱼ` adding up to `1` and `θ'ⱼ = 1` on the support of `θⱼ`. Read the
sections of `E ⊠ E₂` and `E ⊠ F₂` with chart and frame data of `M × N`, those of `E ⊠ E₂` with
cutoffs adding up to `1` and frame cutoffs equal to `1` over them, and let `0 < r ≤ m`. Let
`T : H^r(M × N; E ⊠ E₂) → H^{r - m}(M × N; E ⊠ F₂)` send every pure tensor `s ⊠ u` to `s ⊠ P u`.

Then for every `δ > 0` there are an operator `S` of order `-∞` on `M × N` and `ε₀ > 0` such
that for every conic cutoff `χ`, frequency cutoff `f`, `0 < ε ≤ ε₀` and `R ≥ max 1 ε⁻¹`,
`‖T - (Q_ε + S)‖ < δ`, for the extension to these Sobolev spaces of the sum of `S` and the
classical operator `Q_ε` of order `m`, the sum over the pairs `(eⱼ, e'ᵢ)` of the product-chart
quantizations of the lifts of `1 ⊗ bᵢ` cut off near the axis of the second factor. -/
theorem exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_conicLift_lTensor_add_lt
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hE₂ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (E₂ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n₂) ∞ V₂ E₂)
    {m : ℝ}
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); W₂, F₂⟯}
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n₂)}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n₂) ∞ N)
    {τ₀ : ι → Trivialization V₂ (π V₂ E₂)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization W₂ (π W₂ F₂)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n₂ V₂ W₂ m)
    (hP : P - ∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i) (φ i) (ψ i)
      (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
      (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {e : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι' → Trivialization V (π V E)} [∀ j, MemTrivializationAtlas (t j)]
    (hEt : ∀ j, (e j).source ⊆ (t j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) {r : ℝ} (hr : 0 < r)
    (hrm : r ≤ m) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ Module.complexToReal _
    letI : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    letI : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
        𝓘(ℝ, CoordinateSpace (n + n₂)) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m)),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
          ExternalTensor ℂ E E₂⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂,
          ExternalTensor ℂ E F₂⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n₂); V₂, E₂⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E E₂ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] P u p.2 : ExternalTensor ℂ E F₂ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V V₂,
            ExternalTensor ℂ E E₂⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n₂)); ProjectiveTensor ℂ V W₂,
            ExternalTensor ℂ E F₂⟯,
          S ∈ sectionSmoothingPseudodifferentialOperators ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n₂))) {ε R : ℝ}
          (hε : 0 < ε) (hR₁ : 1 ≤ R), ε ≤ ε₀ → ε⁻¹ ≤ R →
            ‖T - sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ ((∑ i, ∑ j,
              ((e j).prodEuclidean (e' i)).sectionChartQuantization
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
                ((t j).externalTensor ℂ (τ₀ i)) ((t j).externalTensor ℂ (τ₁ i))
                ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i))
                ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
                ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hEt j)
                    (hτ₁ i)))
                ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (hEt j)
                    (hτ₀ i)))
                (((b i).lTensor V).conicLift ((WithLp.sndL 2 ℝ _ _).comp
                  (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                    ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁)) + S)
              r (r - m)‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E E₂ p) := fun _ ↦ Module.complexToReal _
  let : ∀ p, Module ℝ (ExternalTensor ℂ E F₂ p) := fun _ ↦ Module.complexToReal _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V V₂) (ExternalTensor ℂ E E₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V W₂) (ExternalTensor ℂ E F₂)
      𝓘(ℝ, CoordinateSpace (n + n₂)) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T hT δ hδ
  have hm : 0 < m := hr.trans_le hrm
  set Q := ∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i) (φ i) (ψ i)
    (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
    (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i)
  -- `T - T_S` is the amplification `1 ⊗ Q`, and `T_S` that of `1 ⊗ (P - Q)`. As for `P ⊗ 1`, the
  -- witnesses are taken with `Exists.choose`.
  have hdec := exists_sub_apply_eq_tmul_apply
    (T₀ := T₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁)
    (hρ₁ := hρ₁) (b₁ := b₁) (Q := Q)
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hP) hψ₀ hρψ₀ hr.le (q := r - m) (by linarith) T hT
  -- `1 ⊗ Q` is within `C ε ^ m` of the classical approximations, and `1 ⊗ (P - Q)` within `δ / 2`
  -- of an operator of order `-∞`.
  have hchart :=
    exists_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_le
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm.le he' hτ₀ hτ₁ φ ψ b he hEt hθ
      hθθ' hψ₀ hρψ₀ r
  have hsm :=
    exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul
      (T₁ := T₁) (hρ₁ := hρ₁) (b₁ := b₁) hE hE₂ id_mem_sectionClassicalPseudodifferentialOperators
      (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
        hP) hψ₀ hρψ₀ hr (q := r - m) (by linarith) hdec.choose hdec.choose_spec.1 (half_pos hδ)
  refine ⟨hsm.choose, hsm.choose_spec.1, (δ / (2 * (hchart.choose + 1))) ^ m⁻¹,
    Real.rpow_pos_of_pos (div_pos hδ (by linarith [hchart.choose_spec.1])) _,
    fun χ f ε R hε hR₁ hεε₀ hR ↦ ?_⟩
  refine norm_sub_sectionChartSobolevExtension_add_lt hm hψ₀ hρψ₀ ?_
    hsm.choose_spec.1 hchart.choose_spec.1 hδ hε hεε₀
    (hchart.choose_spec.2 χ f hε hR₁ hR _ hdec.choose_spec.2) hsm.choose_spec.2
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      _ _ _ _ _ _ _ _

end Snd

end TauCeti

/-! ### Approximations into `H^q` for `q ≤ 0`, `q ≤ r - m` -/

namespace TauCeti

open ContinuousLinearMap WithLp
open scoped InnerProductSpace

/-! ### The Sobolev estimate -/

section Estimates

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (CoordinateSpace n) X]
  [T2Space X] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ X]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : X → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : X → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {ν μ ν' μ' : Type*} [Fintype ν] [Fintype μ] [Fintype ν'] [Fintype μ']
  {e : ν → OpenPartialHomeomorph X (CoordinateSpace n)}
  {he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ X}
  {ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)} {t : ν → Trivialization V (π V E)}
  [∀ i, MemTrivializationAtlas (t i)] {ρ : ν → C^∞⟮𝓘(ℝ, CoordinateSpace n), X; ℝ⟯}
  {hρ : ∀ i, tsupport (ρ i) ⊆ (t i).baseSet} {b : Module.Basis μ ℂ V}
  {e' : ν' → OpenPartialHomeomorph X (CoordinateSpace n)}
  {he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ X}
  {φ : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)} {t' : ν' → Trivialization W (π W F)}
  [∀ j, MemTrivializationAtlas (t' j)] {χ : ν' → C^∞⟮𝓘(ℝ, CoordinateSpace n), X; ℝ⟯}
  {hχ : ∀ j, tsupport (χ j) ⊆ (t' j).baseSet} {b' : Module.Basis μ' ℂ W}

/-- Let `T : H^r(E) → H^q(F)` be `ι Tc + (T - ι Tc)` for the inclusion `ι : H^{r - m} ⊆ H^q`. If
`Tc` is within `a` of the extension of a classical operator `Q` of order `m` to
`H^r → H^{r - m}`, and `T - ι Tc` within less than `c` of that of an operator `K` of order `-∞` to
`H^r → H^q`, then `T` is within less than `a + c` of the extension of `Q + K`. -/
private theorem norm_sectionChartSobolevExtension_add_sub_lt {m r q a c : ℝ}
    {Q K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    (hQ : Q ∈ sectionClassicalPseudodifferentialOperators m)
    (hK : K ∈ sectionSmoothingPseudodifferentialOperators)
    (hψ : ∀ x, ∑ i, (e i).cutoffPullback (he i) (ψ i) 1 x = 1)
    (hρψ : ∀ i, ∀ y ∈ tsupport (ψ i), ρ i ((e i).symm y) = 1) (hqr : q ≤ r - m)
    {T : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ] sectionChartSobolevSpace he' φ t' χ hχ b' q}
    {Tc : sectionChartSobolevSpace he ψ t ρ hρ b r →L[ℂ]
      sectionChartSobolevSpace he' φ t' χ hχ b' (r - m)}
    (hTc : ‖Tc - sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' Q r (r - m)‖ ≤ a)
    (hTK : ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' K r q -
      (T - sectionChartSobolevInclusion he' φ t' χ hχ b' hqr ∘L Tc)‖ < c) :
    ‖sectionChartSobolevExtension he ψ t ρ hρ b he' φ t' χ hχ b' (Q + K) r q - T‖ < a + c := by
  -- The extension of `Q` to `H^r → H^q` is that to `H^r → H^{r - m}` followed by the inclusion.
  have hinc := sectionChartSobolevExtension_comp_sectionChartSobolevInclusion_of_mem
    (he' := he') (φ := φ) (t' := t') (hχ := hχ) (b' := b') (t := t) (hρ := hρ) (b := b) hQ hψ hρψ
    le_rfl hqr hqr le_rfl
  rw [sectionChartSobolevInclusion_self, ContinuousLinearMap.one_def,
    ContinuousLinearMap.comp_id] at hinc
  have hT : T = sectionChartSobolevInclusion he' φ t' χ hχ b' hqr ∘L Tc +
      (T - sectionChartSobolevInclusion he' φ t' χ hχ b' hqr ∘L Tc) := (add_sub_cancel _ _).symm
  rw [sectionChartSobolevExtension_add_of_mem hQ
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators m
      hK) hψ hρψ hqr hqr, hinc, hT, add_sub_add_comm, ← comp_sub, ← neg_sub Tc, comp_neg]
  refine (opNorm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt ?_ hTK)
  rw [opNorm_neg]
  exact (opNorm_comp_le _ _).trans (mul_le_of_le_one_left (opNorm_nonneg _)
    (norm_sectionChartSobolevInclusion_le he' φ t' χ hχ b' hqr) |>.trans hTc)

end Estimates

attribute [local instance] prodEuclideanChartedSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [SecondCountableTopology M]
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
  {n' : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (CoordinateSpace n') N]
  [T2Space N] [IsManifold 𝓘(ℝ, CoordinateSpace n') ∞ N] [CompactSpace N]
  [SecondCountableTopology N]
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
  {T₀ : κ₀ → Trivialization (ProjectiveTensor ℂ V₀ G₀) (π _ (ExternalTensor ℂ E₀ F₀))}
  [∀ k, MemTrivializationAtlas (T₀ k)]
  {ρ₀ : κ₀ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}
  {hρ₀ : ∀ k, tsupport (ρ₀ k) ⊆ (T₀ k).baseSet}
  {b₀ : Module.Basis ι₀ ℂ (ProjectiveTensor ℂ V₀ G₀)}
  {κ₁ ι₁ : Type*} [Fintype κ₁] [Fintype ι₁]
  {c₁ : κ₁ → OpenPartialHomeomorph (M × N) (CoordinateSpace (n + n'))}
  {hc₁ : ∀ k, c₁ k ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace (n + n')) ∞ (M × N)}
  {ψ₁ : ∀ k, 𝓓(⟨(c₁ k).target, (c₁ k).open_target⟩, ℝ)}
  {ρ₁ : κ₁ → C^∞⟮𝓘(ℝ, CoordinateSpace (n + n')), M × N; ℝ⟯}

/-- The rest `T - (P - S) ⊗ 1 = S ⊗ 1` of the amplification `T = P ⊗ 1`, for an operator `S` of
order `-∞` on `M`, is a norm limit of operators of order `-∞` on `M × N` from `H^r` to `H^q`. -/
private theorem
    exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_sub_comp_lt_of_apply_tmul
    {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₁ G₀) (π _ (ExternalTensor ℂ E₁ F₀))}
    [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
    {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₁ G₀)}
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G₀ F₀)
    {m r q : ℝ} (hr : 0 < r) (hq : q ≤ 0) (hqr : q ≤ r - m)
    {P S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    (hS : S ∈ sectionSmoothingPseudodifferentialOperators)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q)
      (Tc : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m)),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = ((P - S) s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        Tc (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
            ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀, ExternalTensor ℂ E₁ F₀⟯,
          K ∈ sectionSmoothingPseudodifferentialOperators ∧
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ K r q -
              (T - sectionChartSobolevInclusion hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ hqr ∘L Tc)‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T Tc hT hTc δ hδ
  -- `T - (P - S) ⊗ 1` sends `s ⊠ u` to `S s ⊠ u`, so it is approximated as an amplification of
  -- an operator of order `0`.
  refine exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) (A := S) (A₂ := LinearMap.id) hE₀ hF₀
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hS) id_mem_sectionClassicalPseudodifferentialOperators hψ₀ hρψ₀ hr hq _
    (fun σ σ' s u hσ hσ' ↦ ?_) hδ
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    hT σ ((P s).externalTensorComplex u).prodEuclideanChartedSpace s u hσ fun _ ↦ by simp,
    hTc σ (((P - S) s).externalTensorComplex u).prodEuclideanChartedSpace s u hσ fun _ ↦ by simp,
    LinearMap.rangeClosureMap_toRangeClosure, ← map_sub]
  congr 1
  ext p
  simp only [hσ', LinearMap.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.prodEuclideanChartedSpace_apply, ContMDiffSection.externalTensorComplex_apply,
    LinearMap.id_coe, id_eq]
  -- The sides differ only in whether the fibres are written `ExternalTensor ℂ E₁ F₀ p` or
  -- `E₁ p.1 ⊗[ℂ] F₀ p.2`, which `rfl` unfolds.
  exact (by rw [← TensorProduct.sub_tmul, sub_sub_cancel] :
    ((P s) p.1 ⊗ₜ[ℂ] u p.2 - ((P s) p.1 - (S s) p.1) ⊗ₜ[ℂ] u p.2 : E₁ p.1 ⊗[ℂ] F₀ p.2) =
      (S s) p.1 ⊗ₜ[ℂ] u p.2)

/-- **`P ⊗ 1` is a norm limit of classical operators on `M × N`.** Let `M` and `N` be compact, with
Hermitian bundles `E₀`, `E₁` over `M` and `F₀` over `N`, the metrics of `E₀` and `F₀` smooth. Let
`P : Γ(E₀) → Γ(E₁)` differ by an operator of order `-∞` from the finite sum `∑ᵢ Op_{eᵢ}(aᵢ)` of
chart quantizations of classical symbols `aᵢ` of order `m > 0`, in charts `eᵢ` of `M` whose sources
lie in the base sets of the frames `t₀ᵢ`, `t₁ᵢ`, and let `θⱼ` be cutoffs in charts `e'ⱼ` of `N`
whose pullbacks add up to `1`, with `θ'ⱼ = 1` on the support of `θⱼ`. Read the sections of
`E₀ ⊠ F₀` and of `E₁ ⊠ F₀` with chart and frame data of `M × N`, those of `E₀ ⊠ F₀` with cutoffs
adding up to `1` and frame cutoffs equal to `1` over them, and let `0 < r`, `q ≤ 0` and
`q ≤ r - m`.

Let `T : H^r(M × N; E₀ ⊠ F₀) → H^q(M × N; E₁ ⊠ F₀)` be a continuous linear map sending every pure
tensor `s ⊠ u` to `P s ⊠ u`, such as the map of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_apply_tmul`. Then for every
`δ > 0` there are an operator `K` of order `-∞` on `M × N` and `ε₀ > 0` such that for every conic
cutoff `χ`, frequency cutoff `f`, `0 < ε ≤ ε₀` and `R ≥ max 1 ε⁻¹`, the extension `H^r → H^q` of
the classical operator

`∑ᵢ ∑ⱼ Op_{eᵢ × e'ⱼ}(c_ε (aᵢ ⊗ 1)) + K`,

with the product cutoffs `φᵢ ⊠ θⱼ`, `ψᵢ ⊠ θ'ⱼ` and the lifts of `aᵢ ⊗ 1` cut off near the axis of
the first factor, lies within `δ` of `T` in operator norm. -/
theorem exists_norm_sectionChartSobolevExtension_conicLift_rTensor_add_sub_lt
    {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₁ G₀) (π _ (ExternalTensor ℂ E₁ F₀))}
    [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
    {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₁ G₀)}
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G₀ F₀)
    {m r q : ℝ} (hm : 0 < m) (hr : 0 < r) (hq : q ≤ 0) (hqr : q ≤ r - m)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₁, E₁⟯}
    {ι ι' : Type*} [Fintype ι] [Fintype ι'] {e : ι → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t₀ : ι → Trivialization V₀ (π V₀ E₀)} [∀ i, MemTrivializationAtlas (t₀ i)]
    {t₁ : ι → Trivialization V₁ (π V₁ E₁)} [∀ i, MemTrivializationAtlas (t₁ i)]
    (ht₀ : ∀ i, (e i).source ⊆ (t₀ i).baseSet) (ht₁ : ∀ i, (e i).source ⊆ (t₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ)) (a : ι → ClassicalSymbol n V₀ V₁ m)
    (hPa : P - ∑ i, (e i).sectionChartQuantization (he i) (t₀ i) (t₁ i) (φ i) (ψ i)
      (((e i).symm_image_tsupport_subset_source (φ i)).trans (ht₁ i))
      (((e i).symm_image_tsupport_subset_source (ψ i)).trans (ht₀ i)) (a i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {e' : ι' → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ j, e' j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ : ι' → Trivialization G₀ (π G₀ F₀)} [∀ j, MemTrivializationAtlas (τ j)]
    (hτ : ∀ j, (e' j).source ⊆ (τ j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e' j).target, (e' j).open_target⟩, ℝ)}
    (hθ : ∀ y, ∑ j, (e' j).cutoffPullback (he' j) (θ j) 1 y = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀,
          ExternalTensor ℂ E₁ F₀⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (P s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₁ F₀ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
            ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₁ G₀, ExternalTensor ℂ E₁ F₀⟯,
          K ∈ sectionSmoothingPseudodifferentialOperators ∧ ∃ ε₀ > 0,
          ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
            (hε : 0 < ε) (hR₁ : 1 ≤ R), ε ≤ ε₀ → ε⁻¹ ≤ R →
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (∑ i, ∑ j,
              ((e i).prodEuclidean (e' j)).sectionChartQuantization
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he i) (he' j))
                ((t₀ i).externalTensor ℂ (τ j)) ((t₁ i).externalTensor ℂ (τ j))
                ((e i).prodEuclideanCutoff (e' j) (φ i) (θ j))
                ((e i).prodEuclideanCutoff (e' j) (ψ i) (θ' j))
                ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (ht₁ i)
                    (hτ j)))
                ((((e i).prodEuclidean (e' j)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (ht₀ i)
                    (hτ j)))
                (((a i).rTensor G₀).conicLift ((fstL 2 ℝ _ _).comp
                  (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                    ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) + K) r q -
              T‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₁ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₁ G₀) (ExternalTensor ℂ E₁ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  intro T hT δ hδ
  -- The chart terms `(P - S) ⊗ 1`, from `H^r` to `H^{r - m}`, and their distance `C ε ^ m` to the
  -- classical operators `Q_ε`.
  refine (exists_continuousLinearMap_toSectionChartSobolevSpace_eq_sum_sectionChartQuantization_tmul
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) (F := F₀) hm.le he ht₀ ht₁ φ ψ a
      hψ₀ hρψ₀ (r := r) (q := r - m) le_rfl).elim fun Tc hTc ↦ ?_
  refine (exists_norm_sub_sectionChartSobolevExtension_conicLift_rTensor_le
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm.le he ht₀ ht₁ φ ψ a he' hτ hθ hθθ' hψ₀ hρψ₀
    r).elim fun C hC ↦ ?_
  -- The rest `T - (P - S) ⊗ 1 = S ⊗ 1` is within `δ / 2` of an operator `K` of order `-∞`.
  refine (exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_sub_comp_lt_of_apply_tmul
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hE₀ hF₀ hr hq hqr hPa hψ₀ hρψ₀ T Tc
    (fun σ σ' s u hσ hσ' ↦ hT σ σ' s u hσ hσ') (fun σ σ' s u hσ hσ' ↦ hTc σ σ' s u hσ
      fun p ↦ by rw [hσ', sub_sub_cancel]) (half_pos hδ)).elim fun K hK ↦ ?_
  refine (Real.exists_pos_forall_mul_rpow_le C hm (half_pos hδ)).elim fun ε₀ hε₀ ↦ ?_
  refine ⟨K, hK.1, ε₀, hε₀.1, fun χ f ε R hε hR₁ hεε₀ hR ↦ ?_⟩
  refine (norm_sectionChartSobolevExtension_add_sub_lt ?_ hK.1 hψ₀ hρψ₀ hqr
    ((hC.2 χ f hε hR₁ hR Tc fun s u σ σ' hσ hσ' ↦ hTc σ σ' s u hσ hσ').trans
      (hε₀.2 ε hε hεε₀)) hK.2).trans_eq (add_halves δ)
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      ..

/-- The rest `T - 1 ⊗ (P - S) = 1 ⊗ S` of the amplification `T = 1 ⊗ P`, for an operator `S` of
order `-∞` on `N`, is a norm limit of operators of order `-∞` on `M × N` from `H^r` to `H^q`. -/
private theorem
    exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_sub_comp_lt_of_tmul_apply
    {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₀ G₁) (π _ (ExternalTensor ℂ E₀ F₁))}
    [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
    {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₀ G₁)}
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G₀ F₀)
    {m r q : ℝ} (hr : 0 < r) (hq : q ≤ 0) (hqr : q ≤ r - m)
    {P S : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯}
    (hS : S ∈ sectionSmoothingPseudodifferentialOperators)
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ (T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q)
      (Tc : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m)),
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] P u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] (P - S) u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        Tc (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (r - m) σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
            ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁, ExternalTensor ℂ E₀ F₁⟯,
          K ∈ sectionSmoothingPseudodifferentialOperators ∧
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ K r q -
              (T - sectionChartSobolevInclusion hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ hqr ∘L Tc)‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  intro T Tc hT hTc δ hδ
  -- `T - 1 ⊗ (P - S)` sends `s ⊠ u` to `s ⊠ S u`, so it is approximated as an amplification of
  -- an operator of order `0`.
  refine exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_lt_of_forall_eq_tmul
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) (A := LinearMap.id) (A₂ := S) hE₀ hF₀
    id_mem_sectionClassicalPseudodifferentialOperators
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators 0
      hS) hψ₀ hρψ₀ hr hq _
    (fun σ σ' s u hσ hσ' ↦ ?_) hδ
  rw [sub_apply, ContinuousLinearMap.comp_apply,
    hT σ (s.externalTensorComplex (P u)).prodEuclideanChartedSpace s u hσ fun _ ↦ by simp,
    hTc σ (s.externalTensorComplex ((P - S) u)).prodEuclideanChartedSpace s u hσ fun _ ↦ by simp,
    LinearMap.rangeClosureMap_toRangeClosure, ← map_sub]
  congr 1
  ext p
  simp only [hσ', LinearMap.sub_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.prodEuclideanChartedSpace_apply, ContMDiffSection.externalTensorComplex_apply,
    LinearMap.id_coe, id_eq]
  -- The sides differ only in whether the fibres are written `ExternalTensor ℂ E₀ F₁ p` or
  -- `E₀ p.1 ⊗[ℂ] F₁ p.2`, which `rfl` unfolds.
  exact (by rw [← TensorProduct.tmul_sub, sub_sub_cancel] :
    (s p.1 ⊗ₜ[ℂ] (P u) p.2 - s p.1 ⊗ₜ[ℂ] ((P u) p.2 - (S u) p.2) : E₀ p.1 ⊗[ℂ] F₁ p.2) =
      s p.1 ⊗ₜ[ℂ] (S u) p.2)

/-- **`1 ⊗ Q` is a norm limit of classical operators on `M × N`.** Let `M` and `N` be compact, with
a Hermitian bundle `E₀` over `M` and Hermitian bundles `F₀`, `F₁` over `N`, the metrics of `E₀` and
`F₀` smooth. Let `Q : Γ(F₀) → Γ(F₁)` differ by an operator of order `-∞` from the finite sum
`∑ᵢ Op_{e'ᵢ}(bᵢ)` of chart quantizations of classical symbols `bᵢ` of order `m > 0`, in charts
`e'ᵢ` of `N` whose sources lie in the base sets of the frames `τ₀ᵢ`, `τ₁ᵢ`, and let `θⱼ` be cutoffs
in charts `eⱼ` of `M` whose pullbacks add up to `1`, with `θ'ⱼ = 1` on the support of `θⱼ`. Read
the sections of `E₀ ⊠ F₀` and of `E₀ ⊠ F₁` with chart and frame data of `M × N`, those of
`E₀ ⊠ F₀` with cutoffs adding up to `1` and frame cutoffs equal to `1` over them, and let `0 < r`,
`q ≤ 0` and `q ≤ r - m`.

Let `T : H^r(M × N; E₀ ⊠ F₀) → H^q(M × N; E₀ ⊠ F₁)` be a continuous linear map sending every pure
tensor `s ⊠ u` to `s ⊠ Q u`, such as the map of
`TauCeti.exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_apply`. Then for every
`δ > 0` there are an operator `K` of order `-∞` on `M × N` and `ε₀ > 0` such that for every conic
cutoff `χ`, frequency cutoff `f`, `0 < ε ≤ ε₀` and `R ≥ max 1 ε⁻¹`, the extension `H^r → H^q` of
the classical operator

`∑ᵢ ∑ⱼ Op_{eⱼ × e'ᵢ}(c_ε (1 ⊗ bᵢ)) + K`,

with the product cutoffs `θⱼ ⊠ φᵢ`, `θ'ⱼ ⊠ ψᵢ` and the lifts of `1 ⊗ bᵢ` cut off near the axis of
the second factor, lies within `δ` of `T` in operator norm. -/
theorem exists_norm_sectionChartSobolevExtension_conicLift_lTensor_add_sub_lt
    {T₁ : κ₁ → Trivialization (ProjectiveTensor ℂ V₀ G₁) (π _ (ExternalTensor ℂ E₀ F₁))}
    [∀ k, MemTrivializationAtlas (T₁ k)] {hρ₁ : ∀ k, tsupport (ρ₁ k) ⊆ (T₁ k).baseSet}
    {b₁ : Module.Basis ι₁ ℂ (ProjectiveTensor ℂ V₀ G₁)}
    (hE₀ : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E₀ x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V₀ E₀)
    (hF₀ : letI := fun y ↦ InnerProductSpace.rclikeToReal ℂ (F₀ y)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n') ∞ G₀ F₀)
    {m r q : ℝ} (hm : 0 < m) (hr : 0 < r) (hq : q ≤ 0) (hqr : q ≤ r - m)
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₁, F₁⟯}
    {ι ι' : Type*} [Fintype ι] [Fintype ι']
    {e' : ι → OpenPartialHomeomorph N (CoordinateSpace n')}
    (he' : ∀ i, e' i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n') ∞ N)
    {τ₀ : ι → Trivialization G₀ (π G₀ F₀)} [∀ i, MemTrivializationAtlas (τ₀ i)]
    {τ₁ : ι → Trivialization G₁ (π G₁ F₁)} [∀ i, MemTrivializationAtlas (τ₁ i)]
    (hτ₀ : ∀ i, (e' i).source ⊆ (τ₀ i).baseSet) (hτ₁ : ∀ i, (e' i).source ⊆ (τ₁ i).baseSet)
    (φ ψ : ∀ i, 𝓓(⟨(e' i).target, (e' i).open_target⟩, ℝ)) (b : ι → ClassicalSymbol n' G₀ G₁ m)
    (hQb : Q - ∑ i, (e' i).sectionChartQuantization (he' i) (τ₀ i) (τ₁ i) (φ i) (ψ i)
      (((e' i).symm_image_tsupport_subset_source (φ i)).trans (hτ₁ i))
      (((e' i).symm_image_tsupport_subset_source (ψ i)).trans (hτ₀ i)) (b i) ∈
        sectionSmoothingPseudodifferentialOperators)
    {e : ι' → OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : ∀ j, e j ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    {t : ι' → Trivialization V₀ (π V₀ E₀)} [∀ j, MemTrivializationAtlas (t j)]
    (ht : ∀ j, (e j).source ⊆ (t j).baseSet)
    {θ θ' : ∀ j, 𝓓(⟨(e j).target, (e j).open_target⟩, ℝ)}
    (hθ : ∀ x, ∑ j, (e j).cutoffPullback (he j) (θ j) 1 x = 1)
    (hθθ' : ∀ j, EqOn (θ' j) 1 (support (θ j)))
    (hψ₀ : ∀ p, ∑ k, (c₀ k).cutoffPullback (hc₀ k) (ψ₀ k) 1 p = 1)
    (hρψ₀ : ∀ k, ∀ z ∈ tsupport (ψ₀ k), ρ₀ k ((c₀ k).symm z) = 1) :
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
    letI : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
      VectorBundle.restrictScalars ℝ ℂ _ _
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    haveI : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
        𝓘(ℝ, CoordinateSpace (n + n')) :=
      ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
    ∀ T : sectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r →L[ℂ]
        sectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q,
      (∀ (σ : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
          ExternalTensor ℂ E₀ F₀⟯)
        (σ' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁,
          ExternalTensor ℂ E₀ F₁⟯)
        (s : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V₀, E₀⟯) (u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n'); G₀, F₀⟯),
        (∀ p, σ p = (s p.1 ⊗ₜ[ℂ] u p.2 : ExternalTensor ℂ E₀ F₀ p)) →
        (∀ p, σ' p = (s p.1 ⊗ₜ[ℂ] Q u p.2 : ExternalTensor ℂ E₀ F₁ p)) →
        T (toSectionChartSobolevSpace hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ r σ) =
          toSectionChartSobolevSpace hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ q σ') →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ K : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₀,
            ExternalTensor ℂ E₀ F₀⟯ →ₗ[ℂ]
          Cₛ^∞⟮𝓘(ℝ, CoordinateSpace (n + n')); ProjectiveTensor ℂ V₀ G₁, ExternalTensor ℂ E₀ F₁⟯,
          K ∈ sectionSmoothingPseudodifferentialOperators ∧ ∃ ε₀ > 0,
          ∀ (χ : ConicCutoff) (f : FrequencyCutoff (CoordinateSpace (n + n'))) {ε R : ℝ}
            (hε : 0 < ε) (hR₁ : 1 ≤ R), ε ≤ ε₀ → ε⁻¹ ≤ R →
            ‖sectionChartSobolevExtension hc₀ ψ₀ T₀ ρ₀ hρ₀ b₀ hc₁ ψ₁ T₁ ρ₁ hρ₁ b₁ (∑ i, ∑ j,
              ((e j).prodEuclidean (e' i)).sectionChartQuantization
                (OpenPartialHomeomorph.prodEuclidean_mem_maximalAtlas (he j) (he' i))
                ((t j).externalTensor ℂ (τ₀ i)) ((t j).externalTensor ℂ (τ₁ i))
                ((e j).prodEuclideanCutoff (e' i) (θ j) (φ i))
                ((e j).prodEuclideanCutoff (e' i) (θ' j) (ψ i))
                ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (ht j)
                    (hτ₁ i)))
                ((((e j).prodEuclidean (e' i)).symm_image_tsupport_subset_source _).trans
                  (Trivialization.prodEuclidean_source_subset_baseSet_externalTensor (ht j)
                    (hτ₀ i)))
                (((b i).lTensor V₀).conicLift ((sndL 2 ℝ _ _).comp
                  (EuclideanSpace.finAddLinearIsometryEquivProd (𝕜 := ℝ)
                    ).toContinuousLinearEquiv.toContinuousLinearMap) χ f hε.ne' hR₁) + K) r q -
              T‖ < δ := by
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₀ p) := fun _ ↦ NormedSpace.toModule
  let : ∀ p, Module ℝ (ExternalTensor ℂ E₀ F₁ p) := fun _ ↦ NormedSpace.toModule
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  let : VectorBundle ℝ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁) :=
    VectorBundle.restrictScalars ℝ ℂ _ _
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₀) (ExternalTensor ℂ E₀ F₀)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have : ContMDiffVectorBundle ∞ (ProjectiveTensor ℂ V₀ G₁) (ExternalTensor ℂ E₀ F₁)
      𝓘(ℝ, CoordinateSpace (n + n')) :=
    ContMDiffVectorBundle.externalTensor_restrictScalars_prodEuclideanChartedSpace
  have := isManifold_prodEuclideanChartedSpace (𝕜 := ℝ) (n := n) (m := n') (M := M) (N := N) ∞
  intro T hT δ hδ
  -- The chart terms `1 ⊗ (Q - S)`, from `H^r` to `H^{r - m}`, and their distance `C ε ^ m` to the
  -- classical operators `Q_ε`.
  refine (exists_continuousLinearMap_toSectionChartSobolevSpace_eq_tmul_sum_sectionChartQuantization
      (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁)
      (ψ₁ := ψ₁) (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) (E := E₀) hm.le he' hτ₀ hτ₁ φ ψ b
      hψ₀ hρψ₀ (r := r) (q := r - m) le_rfl).elim fun Tc hTc ↦ ?_
  refine (exists_norm_sub_sectionChartSobolevExtension_conicLift_lTensor_le
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hm.le he' hτ₀ hτ₁ φ ψ b he ht hθ hθθ' hψ₀ hρψ₀
    r).elim fun C hC ↦ ?_
  -- The rest `T - 1 ⊗ (Q - S) = 1 ⊗ S` is within `δ / 2` of an operator `K` of order `-∞`.
  refine (exists_mem_sectionSmoothingPseudodifferentialOperators_norm_sub_sub_comp_lt_of_tmul_apply
    (hc₀ := hc₀) (ψ₀ := ψ₀) (T₀ := T₀) (ρ₀ := ρ₀) (hρ₀ := hρ₀) (b₀ := b₀) (hc₁ := hc₁) (ψ₁ := ψ₁)
    (T₁ := T₁) (ρ₁ := ρ₁) (hρ₁ := hρ₁) (b₁ := b₁) hE₀ hF₀ hr hq hqr hQb hψ₀ hρψ₀ T Tc
    (fun σ σ' s u hσ hσ' ↦ hT σ σ' s u hσ hσ') (fun σ σ' s u hσ hσ' ↦ hTc σ σ' s u hσ
      fun p ↦ by rw [hσ', sub_sub_cancel]) (half_pos hδ)).elim fun K hK ↦ ?_
  refine (Real.exists_pos_forall_mul_rpow_le C hm (half_pos hδ)).elim fun ε₀ hε₀ ↦ ?_
  refine ⟨K, hK.1, ε₀, hε₀.1, fun χ f ε R hε hR₁ hεε₀ hR ↦ ?_⟩
  refine (norm_sectionChartSobolevExtension_add_sub_lt ?_ hK.1 hψ₀ hρψ₀ hqr
    ((hC.2 χ f hε hR₁ hR Tc fun s u σ σ' hσ hσ' ↦ hTc σ σ' s u hσ hσ').trans
      (hε₀.2 ε hε hεε₀)) hK.2).trans_eq (add_halves δ)
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    OpenPartialHomeomorph.sectionChartQuantization_mem_sectionClassicalPseudodifferentialOperators
      ..

end TauCeti
