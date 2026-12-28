/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialOperator.Elliptic
public import TauCeti.Geometry.Manifold.DifferentialOperator.Transpose.Density.PrincipalSymbol

/-!
# The density transpose of an elliptic operator is elliptic

Let `V` and `W` be smooth real vector bundles of finite rank over a manifold `M` without boundary.
The density transpose `Pᵗ : Γ(Hom(W, |Λ|)) → Γ(Hom(V, |Λ|))` of a differential operator
`P : Γ(V) → Γ(W)` of order at most `m` (`LinearMap.densityTranspose`) has principal symbol
`σ(Pᵗ)(ξ) τ = (-1) ^ m • (τ ∘ σ(P)(ξ))`, so it is bijective wherever `σ(P)(ξ)` is. Hence `Pᵗ` is
elliptic at every point where `P` is.

This is what makes elliptic regularity available for `P` acting on distributional sections, since
`P` acts there through the transpose of `Pᵗ`.

## Main results

* `TauCeti.IsSectionEllipticAt.densityTranspose`, `TauCeti.IsSectionElliptic.densityTranspose`:
  the density transpose of an elliptic operator is elliptic.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W I]
  {P : Cₛ^∞⟮I; F, V⟯ →ₗ[ℝ] Cₛ^∞⟮I; G, W⟯} {m : ℕ}

/-- The density transpose of a differential operator elliptic at `x` is elliptic at `x`. -/
theorem IsSectionEllipticAt.densityTranspose {x : M}
    {hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m}
    (h : IsSectionEllipticAt ⟨P, hP⟩ x) :
    IsSectionEllipticAt
      ⟨P.densityTranspose, LinearMap.densityTranspose_mem_differentialOperators hP⟩ x := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact isSectionEllipticAt_of_subsingleton
  refine isSectionEllipticAt_iff.2 fun hx ξ hξ ↦ ?_
  -- The dual bundles have equal ranks, so it is enough that the symbol is injective.
  refine sectionPrincipalSymbol_bijective_of_injective ?_ hx
    ((injective_iff_map_eq_zero _).2 fun τ hτ ↦ ?_)
  · rw [LinearMap.toContinuousLinearMap.symm.finrank_eq,
      LinearMap.toContinuousLinearMap.symm.finrank_eq, Module.finrank_linearMap_self,
      Module.finrank_linearMap_self, h.finrank_eq hx]
  · refine ContinuousLinearMap.ext fun w ↦ ?_
    obtain ⟨v, rfl⟩ := (h.sectionPrincipalSymbol_bijective hx hξ).2 w
    have := LinearMap.sectionPrincipalSymbol_densityTranspose_apply_apply hP hx ξ τ v
    rw [hτ, zero_apply, eq_comm, smul_eq_zero_iff_right (by simp)] at this
    simpa using this

/-- The density transpose of an elliptic differential operator is elliptic. -/
theorem IsSectionElliptic.densityTranspose
    {hP : P ∈ differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; G, W⟯ m}
    (h : IsSectionElliptic ⟨P, hP⟩) :
    IsSectionElliptic
      ⟨P.densityTranspose, LinearMap.densityTranspose_mem_differentialOperators hP⟩ :=
  isSectionElliptic_iff.2 fun x ↦ (isSectionElliptic_iff.1 h x).densityTranspose

end TauCeti
