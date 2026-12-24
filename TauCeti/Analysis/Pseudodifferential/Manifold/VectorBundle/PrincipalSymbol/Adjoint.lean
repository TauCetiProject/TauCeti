/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Adjoint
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

## Main results

* `TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolAdjoint_of_forall_integral_inner_eq`:
  the principal symbol of a formal adjoint is the fibrewise adjoint.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped ContDiff InnerProductSpace Manifold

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

end TauCeti
