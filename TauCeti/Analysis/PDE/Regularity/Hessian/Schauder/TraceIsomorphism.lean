/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.OpenSet.Frontier
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.QuotientRange
public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Solvability
public import TauCeti.Analysis.Sobolev.LipschitzDomain.GraphPatch
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# The Dirichlet problem in `C^{2,α}(Ω)` as an isomorphism onto the data

Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary. Write `X₀`
for the closed subspace of the elements of `C^{2,α}(Ω)` vanishing on `∂Ω`
(`TauCeti.CkHolderSpaceOn.vanishingOnFrontierSubmodule`). Two elements of `C^{2,α}(Ω)` have the
same boundary values exactly when their difference lies in `X₀`, so the quotient
`C^{2,α}(Ω) ⧸ X₀` is the space of the boundary values of the elements of `C^{2,α}(Ω)`, and the
quotient map is the trace.

For an operator `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u` with coefficients in `C^{0,α}(Ω)`, `a`
uniformly elliptic and `c ≤ 0`, the Dirichlet problem `L u = f` in `Ω`, `u = φ` on `∂Ω` is uniquely
solvable in `C^{2,α}(Ω)`, with the solution depending continuously on the data. In other words

`u ↦ (L u, [u])`, `C^{2,α}(Ω) → C^{0,α}(Ω) × C^{2,α}(Ω) ⧸ X₀`

is an isomorphism of Banach spaces. For the Laplacian this is the linearized problem of the
implicit-function argument for quasilinear equations with small data.

## Main declarations

* `TauCeti.CkHolderSpaceOn.nonDivergenceDirichletEquiv`: the isomorphism for `L`.
* `TauCeti.CkHolderSpaceOn.laplacianDirichletEquiv`: the isomorphism for the Laplacian.
* `TauCeti.CkHolderSpaceOn.laplacianDirichletEquiv_symm_const`: the harmonic function with
  constant boundary values `c` is the constant `c`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Theorems 6.6 and 6.14.
-/

public section

noncomputable section

namespace TauCeti.CkHolderSpaceOn

open Set TopologicalSpace
open scoped NNReal

variable {n : ℕ} {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- **The Dirichlet problem as an isomorphism.** Let `0 < α < 1`, let `Ω ⊆ ℝ^{n+1}` be a bounded
open set with `C^{2,α}` boundary, and let `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u` have coefficients
in `C^{0,α}(Ω)` with `a` uniformly elliptic and `c ≤ 0`. Then `u ↦ (L u, [u])` is an isomorphism of
Banach spaces from `C^{2,α}(Ω)` onto the product of `C^{0,α}(Ω)` with the space of boundary values,
the quotient of `C^{2,α}(Ω)` by the elements vanishing on `∂Ω`. -/
def nonDivergenceDirichletEquiv
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : EuclideanSpace ℝ (Fin (n + 1))),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ)
    (hc : ∀ x, c x ≤ 0) :
    CkHolderSpaceOn 2 α Ω ℝ ≃L[ℝ]
      HolderSpace α Ω ℝ × (CkHolderSpaceOn 2 α Ω ℝ ⧸ vanishingOnFrontierSubmodule 2 α Ω ℝ) :=
  let hΩ := hbdry.hasLipschitzGraphBoundary.isLipschitzDomain
    (finrank_euclideanSpace_fin (𝕜 := ℝ))
  let h := isInvertible_nonDivergenceOperatorL_comp_subtypeL hΩ hb hα₁ hα₀ hbdry (b := b) hlam ha hc
  (ContinuousLinearMap.isInvertible_prod_mkQL h).toContinuousLinearEquiv

/-- The two coordinates of the Dirichlet isomorphism are the operator value and the trace. -/
@[simp]
theorem nonDivergenceDirichletEquiv_apply
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hα₀ : 0 < α)
    (hα₁ : α < 1) (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : EuclideanSpace ℝ (Fin (n + 1))),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ)
    (hc : ∀ x, c x ≤ 0) (u : CkHolderSpaceOn 2 α Ω ℝ) :
    let hΩ := hbdry.hasLipschitzGraphBoundary.isLipschitzDomain
      (finrank_euclideanSpace_fin (𝕜 := ℝ))
    nonDivergenceDirichletEquiv hb hα₀ hα₁ hbdry (b := b) hlam ha hc u =
      (nonDivergenceOperatorL hΩ hb hα₁.le a b c u,
        (vanishingOnFrontierSubmodule 2 α Ω ℝ).mkQL u) := by
  simp only [nonDivergenceDirichletEquiv,
    ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv_apply,
    ContinuousLinearMap.prod_apply]

/-- **The Dirichlet problem for the Laplacian as an isomorphism.** Let `0 < α < 1` and let
`Ω ⊆ ℝ^{n+1}` be a bounded open set with `C^{2,α}` boundary. Then `u ↦ (Δu, [u])` is an isomorphism
of Banach spaces from `C^{2,α}(Ω)` onto the product of `C^{0,α}(Ω)` with the space of boundary
values, the quotient of `C^{2,α}(Ω)` by the elements vanishing on `∂Ω`. -/
def laplacianDirichletEquiv (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    CkHolderSpaceOn 2 α Ω ℝ ≃L[ℝ]
      HolderSpace α Ω ℝ × (CkHolderSpaceOn 2 α Ω ℝ ⧸ vanishingOnFrontierSubmodule 2 α Ω ℝ) :=
  (ContinuousLinearMap.isInvertible_prod_mkQL
    (isInvertible_laplacianL_comp_subtypeL hα₀ hα₁ hbdry hb)).toContinuousLinearEquiv

/-- The Laplacian Dirichlet isomorphism gives the Laplacian and the trace of the function. -/
@[simp]
theorem laplacianDirichletEquiv_apply (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (u : CkHolderSpaceOn 2 α Ω ℝ) :
    laplacianDirichletEquiv hα₀ hα₁ hbdry hb u =
      (laplacianL α Ω ℝ u, (vanishingOnFrontierSubmodule 2 α Ω ℝ).mkQL u) := by
  simp only [laplacianDirichletEquiv,
    ContinuousLinearMap.IsInvertible.toContinuousLinearEquiv_apply,
    ContinuousLinearMap.prod_apply]

/-- The solution of `Δu = 0` in `Ω` with the constant boundary values `c` is the constant `c`. -/
theorem laplacianDirichletEquiv_symm_const (hα₀ : 0 < α) (hα₁ : α < 1)
    (hbdry : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).HasC2HolderBoundary α)
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (c : ℝ) :
    (laplacianDirichletEquiv hα₀ hα₁ hbdry hb).symm
      (0, (vanishingOnFrontierSubmodule 2 α Ω ℝ).mkQL (const 2 α Ω c)) = const 2 α Ω c := by
  apply (laplacianDirichletEquiv hα₀ hα₁ hbdry hb).injective
  simp

end TauCeti.CkHolderSpaceOn
