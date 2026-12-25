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

Let `M` be a compact manifold modelled on `ℝⁿ` with a measure `μ` of smooth positive density, and
let `E`, `F` be smooth complex vector bundles over `M` with smooth Hermitian metrics. If
`P : Γ(E) → Γ(F)` is a classical pseudodifferential operator of order `m` and `P' : Γ(F) → Γ(E)` is
a formal adjoint of `P`, then the principal symbol of `P'` is the fibrewise adjoint
`TauCeti.sectionSymbolAdjoint` of that of `P`: `σ_m(P')(x, ξ) = σ_m(P)(x, ξ)†`.

## Main results

* `TauCeti.sectionClassicalPrincipalSymbol_eq_sectionSymbolAdjoint_of_forall_integral_inner_eq`:
  the principal symbol of a formal adjoint is the fibrewise adjoint of the principal symbol.
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [CompactSpace M]
  [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasureOnCompacts μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℂ (E x)] [FiberBundle V E] [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, NormedAddCommGroup (F x)]
  [∀ x, InnerProductSpace ℂ (F x)] [FiberBundle W F] [VectorBundle ℝ W F] [VectorBundle ℂ W F]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)] {m : ℝ}

/-- **The principal symbol of a formal adjoint is the fibrewise adjoint of the principal symbol.**
Let `E` and `F` be bundles with smooth Hermitian metrics over a compact manifold `M`, and `μ` a
measure on `M` with a smooth positive density. If `P : Γ(E) → Γ(F)` is a classical
pseudodifferential operator of order `m` and `∫ ⟪P u, v⟫ dμ = ∫ ⟪u, P' v⟫ dμ` for all smooth
sections `u` and `v`, then `σ_m(P')(x, ξ) = σ_m(P)(x, ξ)†` at every covector `ξ ∈ T*ₓM`. -/
theorem sectionClassicalPrincipalSymbol_eq_sectionSymbolAdjoint_of_forall_integral_inner_eq
    (hμ : HasSmoothPositiveDensity (CoordinateSpace n) μ)
    (hE : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (E x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ V E)
    (hF : letI := fun x ↦ InnerProductSpace.rclikeToReal ℂ (F x)
      IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ W F)
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
    {P' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m)
    (hPP' : ∀ u v, ∫ x, inner ℂ (P u x) (v x) ∂μ = ∫ x, inner ℂ (u x) (P' v x) ∂μ) (x : M)
    (ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ) :
    sectionClassicalPrincipalSymbol m P' x ξ =
      sectionSymbolAdjoint V W (sectionClassicalPrincipalSymbol m P) x ξ := by
  refine LinearMap.ext fun w ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [sectionSymbolAdjoint_inner_right,
    inner_sectionClassicalPrincipalSymbol_eq_of_forall_integral_inner_eq hμ hE hF hP hPP']

end TauCeti
