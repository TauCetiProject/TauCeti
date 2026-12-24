/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Symbol.Adjoint

/-!
# The principal symbol of a formal adjoint

Let `M` be a compact manifold modelled on `ℝⁿ`, let `E` and `F` be smooth complex vector bundles
over `M` with smooth Hermitian metrics, and let `μ` be a measure on `M` with a smooth positive
density. If `P : Γ(E) → Γ(F)` is a classical pseudodifferential operator of order `m` and
`Q : Γ(F) → Γ(E)` is a formal adjoint of `P` for the Hermitian metrics, then the principal symbol
of `Q` is the fibrewise adjoint `σ_m(P)†` of that of `P`
(`TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolAdjoint_of_forall_integral_inner_eq`).

This restates the pointwise identity
`TauCeti.inner_sectionClassicalPrincipalSymbol_eq_of_forall_integral_inner_eq` as an equality of
symbols, using the fibrewise adjoint `TauCeti.sectionSymbolAdjoint` of a symbol between Hermitian
bundles. The real-linear statement for fibres with real inner products is
`TauCeti.restrictScalars_sectionClassicalPrincipalSymbol_eq_adjoint_of_isFormalAdjoint`.

Consequently `P` and its formal adjoint `Q` are patched, modulo order `-∞`, from chart
quantizations over the same charts and cutoffs, whose principal symbols are `θᵢ σ_m(P)` and
`θᵢ σ_m(P)†` for the same partition of unity `θᵢ`; see
`exists_sub_sum_mem_sectionSmoothingPseudodifferentialOperators_of_forall_integral_inner_eq`.

## Main results

* `TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolAdjoint_of_forall_integral_inner_eq`:
  the principal symbol of a formal adjoint is the fibrewise adjoint.
* `exists_sub_sum_mem_sectionSmoothingPseudodifferentialOperators_of_forall_integral_inner_eq`:
  an operator and its formal adjoint as sums of chart quantizations over common charts.
-/

public section

noncomputable section

open Bundle MeasureTheory Set Function
open scoped ContDiff Distributions InnerProductSpace Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] {m : ℝ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℂ V E]
  [VectorBundle ℝ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℂ W F]
  [VectorBundle ℝ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-- **The principal symbol of a formal adjoint is the fibrewise adjoint.** On a compact manifold,
let the Hermitian metrics of `E` and `F` be smooth and `μ` a measure, finite on compact sets, with
a smooth positive density. If `P : Γ(E) → Γ(F)` is a classical pseudodifferential operator of order
`m` and `∫ ⟪P u, v⟫_ℂ dμ = ∫ ⟪u, Q v⟫_ℂ dμ` for all smooth sections `u` and `v`, then
`σ_m(Q) = σ_m(P)†`. -/
theorem sectionClassicalPrincipalSymbol_eq_sectionSymbolAdjoint_of_forall_integral_inner_eq
    [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    sectionClassicalPrincipalSymbol m Q =
      sectionSymbolAdjoint V W (sectionClassicalPrincipalSymbol m P) :=
  funext₂ fun x ξ ↦ LinearMap.ext fun w ↦ ext_inner_left ℂ fun u ↦ by
    rw [sectionSymbolAdjoint_inner_right,
      inner_sectionClassicalPrincipalSymbol_eq_of_forall_integral_inner_eq hμ hE hF hP hPQ]

/-- **An operator and its formal adjoint over common charts.** On a compact manifold, let the
Hermitian metrics of `E` and `F` be smooth and `μ` a measure, finite on compact sets, with a smooth
positive density. If `P : Γ(E) → Γ(F)` is a classical pseudodifferential operator of order `m` and
`Q : Γ(F) → Γ(E)` is a formal adjoint of `P`, then `P` and `Q` are sums of chart quantizations
modulo order `-∞`, over the same charts, trivializations and cutoffs, whose terms have principal
symbols `θᵢ σ_m(P)` and `θᵢ σ_m(P)†` for the same weights `θᵢ ≥ 0` adding up to `1`. -/
theorem exists_sub_sum_mem_sectionSmoothingPseudodifferentialOperators_of_forall_integral_inner_eq
    [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasureOnCompacts μ] (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hgE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hgF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {Q : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPQ : ∀ u v, ∫ x, ⟪P u x, v x⟫_ℂ ∂μ = ∫ x, ⟪u x, Q v x⟫_ℂ ∂μ) :
    ∃ (S : Finset M) (e : S → OpenPartialHomeomorph M (CoordinateSpace n))
      (he : ∀ i, e i ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
      (hE : ∀ i, (e i).source ⊆ (trivializationAt V E (i : M)).baseSet)
      (hF : ∀ i, (e i).source ⊆ (trivializationAt W F (i : M)).baseSet)
      (φ ψ θ : ∀ i, 𝓓(⟨(e i).target, (e i).open_target⟩, ℝ))
      (a : S → ClassicalSymbol n V W m) (a' : S → ClassicalSymbol n W V m),
      (∀ i x, 0 ≤ (e i).cutoffPullback (he i) (θ i) 1 x) ∧
      (∀ x, ∑ i, (e i).cutoffPullback (he i) (θ i) 1 x = 1) ∧
      (∀ i, EqOn (φ i) 1 (support (θ i))) ∧
      P - ∑ i, (e i).sectionChartQuantization (he i) (trivializationAt V E (i : M))
          (trivializationAt W F (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i) ∈
        sectionSmoothingPseudodifferentialOperators ∧
      Q - ∑ i, (e i).sectionChartQuantization (he i) (trivializationAt W F (i : M))
          (trivializationAt V E (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hF i)) (a' i) ∈
        sectionSmoothingPseudodifferentialOperators ∧
      (∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i)
          (trivializationAt V E (i : M)) (trivializationAt W F (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hF i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hE i)) (a i)) x ξ =
        ((e i).cutoffPullback (he i) (θ i) 1 x : ℂ) • sectionClassicalPrincipalSymbol m P x ξ) ∧
      ∀ i x ξ, sectionClassicalPrincipalSymbol m ((e i).sectionChartQuantization (he i)
          (trivializationAt W F (i : M)) (trivializationAt V E (i : M)) (φ i) (ψ i)
          (((e i).symm_image_tsupport_subset_source (φ i)).trans (hE i))
          (((e i).symm_image_tsupport_subset_source (ψ i)).trans (hF i)) (a' i)) x ξ =
        ((e i).cutoffPullback (he i) (θ i) 1 x : ℂ) •
          sectionSymbolAdjoint V W (sectionClassicalPrincipalSymbol m P) x ξ := by
  have hQ := mem_sectionClassicalPseudodifferentialOperators_of_forall_integral_inner_eq hμ hgE
    hgF hP hPQ
  rw [← sectionClassicalPrincipalSymbol_eq_sectionSymbolAdjoint_of_forall_integral_inner_eq
    hμ hgE hgF hP hPQ]
  obtain ⟨S, e, he, hE, hF, φ, ψ, θ, hθ₀, hθ, hφθ, hM, hM'⟩ :=
    exists_sub_sum_sectionChartQuantization_mem_sectionSmoothingPseudodifferentialOperators
      (n := n) (M := M) (V := V) (E := E) (W := W) (F := F)
  obtain ⟨a, haP, ha⟩ := hM m P hP
  obtain ⟨a', haQ, ha'⟩ := hM' m Q hQ
  rw [← Finset.sum_coe_sort] at haP haQ
  exact ⟨S, fun i ↦ e i, fun i ↦ he i, fun i ↦ hE i, fun i ↦ hF i, fun i ↦ φ i, fun i ↦ ψ i,
    fun i ↦ θ i, fun i ↦ a i, fun i ↦ a' i, fun i ↦ hθ₀ i,
    fun x ↦ (Finset.sum_coe_sort S _).trans (hθ x),
    fun i z hz ↦ hφθ i z (subset_tsupport _ hz), haP, haQ, fun i ↦ ha i, fun i ↦ ha' i⟩

end TauCeti
