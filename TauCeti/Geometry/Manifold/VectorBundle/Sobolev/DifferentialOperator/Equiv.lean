/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic

/-!
# Bundle isomorphisms acting on Sobolev spaces

Let `V` and `W` be smooth real vector bundles of finite rank over a compact manifold `M`. A
bijection `e : Γ(V) ≃ Γ(W)` of smooth sections which is linear over the smooth functions on `M` is
the action of a smooth isomorphism of bundles. Both `e` and its inverse are differential operators
of order zero, so `e` extends to an isomorphism

`H^s(V) ≃L[ℝ] H^s(W)`

for every real order `s` (`TauCeti.SquareChartPartition.sobolevSpaceMapEquiv`).

These isomorphisms transport identities between operators. If `e` and `e'` intertwine two
differential operators `D : Γ(V) → Γ(V')` and `D' : Γ(W) → Γ(W')` on smooth sections, then their
extensions intertwine the extensions of `D` and `D'` to Sobolev spaces
(`TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_sobolevSpaceMapEquiv`). Kernels,
ranges and Fredholm indices of `D` and `D'` on Sobolev spaces correspond in this way.

## Main definitions

* `TauCeti.SquareChartPartition.sobolevSpaceMapEquiv`: the isomorphism of Sobolev spaces extending
  an isomorphism of modules of smooth sections.

## Main results

* `TauCeti.SquareChartPartition.sobolevSpaceMapEquiv_ofContMDiffSection`,
  `TauCeti.SquareChartPartition.sobolevSpaceMapEquiv_symm`,
  `TauCeti.SquareChartPartition.sobolevSpaceMapEquiv_refl`,
  `TauCeti.SquareChartPartition.sobolevSpaceMapEquiv_neg` and
  `TauCeti.SquareChartPartition.sobolevSpaceMapEquiv_trans`: the values on smooth sections, the
  inverse, the identity, negation, and compositions.
* `TauCeti.SquareChartPartition.inclusion_sobolevSpaceMapEquiv`: compatibility with the inclusions
  `H^s ⊆ H^r`.
* `TauCeti.SquareChartPartition.sobolevDifferentialOperatorCLM_sobolevSpaceMapEquiv`: intertwining
  relations extend from smooth sections to Sobolev spaces.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §2 (Sobolev spaces of sections and the action of differential operators).
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SquareChartPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [FiberBundle G W] [VectorBundle ℝ G W] [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, E)]
  (A : SquareChartPartition ι 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    (fun x ↦ V x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B : SquareChartPartition κ 𝓘(ℝ, E) (G →L[ℝ] ℝ)
    (fun x ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (e : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ ≃ₗ[C^∞⟮𝓘(ℝ, E), M; ℝ⟯] Cₛ^∞⟮𝓘(ℝ, E); G, W⟯) {r s t : ℝ}

variable (s) in
/-- **Bundle isomorphisms on Sobolev spaces.** An equivalence `e : Γ(V) ≃ Γ(W)` of smooth sections,
linear over the smooth functions on `M`, as an isomorphism `H^s(V) ≃ H^s(W)` for every real order
`s`. It agrees with `e` on smooth sections
(`TauCeti.SquareChartPartition.sobolevSpaceMapEquiv_ofContMDiffSection`). -/
def sobolevSpaceMapEquiv : A.sobolevSpace s ≃L[ℝ] B.sobolevSpace s :=
  .ofContinuousLinearMap
    (A.sobolevDifferentialOperatorCLM B
      e.toLinearMap.restrictScalars_mem_differentialOperators_zero (by simp))
    (B.sobolevDifferentialOperatorCLM A
      e.symm.toLinearMap.restrictScalars_mem_differentialOperators_zero (by simp))
    (DFunLike.coe_injective <| (B.denseRange_ofContMDiffSection s).equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) <|
        funext fun v ↦ by simp)
    (DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) <|
        funext fun u ↦ by simp)

/-- The isomorphism of Sobolev spaces is the action of `e` as a differential operator of order
zero, for any proof `h` of the inequality of orders. -/
theorem sobolevSpaceMapEquiv_apply (h : s + ((0 : ℕ) : ℝ) ≤ s) (u : A.sobolevSpace s) :
    A.sobolevSpaceMapEquiv B e s u = A.sobolevDifferentialOperatorCLM B
      e.toLinearMap.restrictScalars_mem_differentialOperators_zero h u :=
  (rfl)

/-- The inverse of the isomorphism of Sobolev spaces is the isomorphism of the inverse of `e`. -/
@[simp]
theorem sobolevSpaceMapEquiv_symm :
    (A.sobolevSpaceMapEquiv B e s).symm = B.sobolevSpaceMapEquiv A e.symm s :=
  (rfl)

/-- On smooth sections, the isomorphism of Sobolev spaces is `e`. -/
@[simp]
theorem sobolevSpaceMapEquiv_ofContMDiffSection (u : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) :
    A.sobolevSpaceMapEquiv B e s (A.ofContMDiffSection s u) = B.ofContMDiffSection s (e u) :=
  A.sobolevDifferentialOperatorCLM_ofContMDiffSection B _ _ u

/-- The identity of smooth sections induces the identity of Sobolev spaces. -/
@[simp]
theorem sobolevSpaceMapEquiv_refl :
    A.sobolevSpaceMapEquiv A (.refl C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) s =
      .refl ℝ (A.sobolevSpace s) :=
  DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer
    (ContinuousLinearEquiv.continuous _) (ContinuousLinearEquiv.continuous _) <|
      funext fun u ↦ by simp

/-- Negation of smooth sections induces negation on Sobolev spaces. -/
@[simp]
theorem sobolevSpaceMapEquiv_neg :
    A.sobolevSpaceMapEquiv A (.neg C^∞⟮𝓘(ℝ, E), M; ℝ⟯ : _ ≃ₗ[_] Cₛ^∞⟮𝓘(ℝ, E); F, V⟯) s =
      .neg ℝ (M := A.sobolevSpace s) :=
  DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer
    (ContinuousLinearEquiv.continuous _) (ContinuousLinearEquiv.continuous _) <|
      funext fun u ↦ by simp

/-- The isomorphism of Sobolev spaces induced by a composition is the composition of the induced
isomorphisms. -/
@[simp]
theorem sobolevSpaceMapEquiv_trans {μ : Type*} [Fintype μ]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    {U : M → Type*} [TopologicalSpace (TotalSpace H U)]
    [∀ x, AddCommGroup (U x)] [∀ x, Module ℝ (U x)] [∀ x, TopologicalSpace (U x)]
    [FiberBundle H U] [VectorBundle ℝ H U] [ContMDiffVectorBundle ∞ H U 𝓘(ℝ, E)]
    (C : SquareChartPartition μ 𝓘(ℝ, E) (H →L[ℝ] ℝ)
      (fun x ↦ U x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
    (e₂ : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ ≃ₗ[C^∞⟮𝓘(ℝ, E), M; ℝ⟯] Cₛ^∞⟮𝓘(ℝ, E); H, U⟯) :
    (A.sobolevSpaceMapEquiv B e s).trans (B.sobolevSpaceMapEquiv C e₂ s) =
      A.sobolevSpaceMapEquiv C (e.trans e₂) s :=
  DFunLike.coe_injective <| (A.denseRange_ofContMDiffSection s).equalizer
    (ContinuousLinearEquiv.continuous _) (ContinuousLinearEquiv.continuous _) <|
      funext fun u ↦ by simp

/-- The isomorphisms of Sobolev spaces of different orders are compatible with the inclusions
`H^s ⊆ H^r`. -/
@[simp]
theorem inclusion_sobolevSpaceMapEquiv (hrs : r ≤ s) (u : A.sobolevSpace s) :
    B.inclusion hrs (A.sobolevSpaceMapEquiv B e s u) =
      A.sobolevSpaceMapEquiv B e r (A.inclusion hrs u) := by
  rw [sobolevSpaceMapEquiv_apply A B e (by simp), sobolevSpaceMapEquiv_apply A B e (by simp),
    inclusion_sobolevDifferentialOperatorCLM, sobolevDifferentialOperatorCLM_inclusion]

/-! ### Intertwining relations -/

variable {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [∀ x, TopologicalSpace (V' x)]
  [FiberBundle F' V'] [VectorBundle ℝ F' V'] [ContMDiffVectorBundle ∞ F' V' 𝓘(ℝ, E)]
  {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] [FiniteDimensional ℝ G']
  {W' : M → Type*} [TopologicalSpace (TotalSpace G' W')]
  [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)] [∀ x, TopologicalSpace (W' x)]
  [FiberBundle G' W'] [VectorBundle ℝ G' W'] [ContMDiffVectorBundle ∞ G' W' 𝓘(ℝ, E)]
  (A' : SquareChartPartition ι' 𝓘(ℝ, E) (F' →L[ℝ] ℝ)
    (fun x ↦ V' x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (B' : SquareChartPartition κ' 𝓘(ℝ, E) (G' →L[ℝ] ℝ)
    (fun x ↦ W' x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (e' : Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯ ≃ₗ[C^∞⟮𝓘(ℝ, E), M; ℝ⟯] Cₛ^∞⟮𝓘(ℝ, E); G', W'⟯) {m m' : ℕ}
  {D : Cₛ^∞⟮𝓘(ℝ, E); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯}
  {D' : Cₛ^∞⟮𝓘(ℝ, E); G, W⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, E); G', W'⟯}

/-- **Intertwining relations extend to Sobolev spaces.** Let `e : Γ(V) ≃ Γ(W)` and
`e' : Γ(V') ≃ Γ(W')` be linear over the smooth functions, and let `D : Γ(V) → Γ(V')` and
`D' : Γ(W) → Γ(W')` be differential operators with `D' ∘ e = e' ∘ D`. Then the same relation holds
between their extensions to Sobolev spaces. -/
theorem sobolevDifferentialOperatorCLM_sobolevSpaceMapEquiv
    (hD : D ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); F, V⟯
      Cₛ^∞⟮𝓘(ℝ, E); F', V'⟯ m)
    (hD' : D' ∈ differentialOperators ℝ C^∞⟮𝓘(ℝ, E), M; ℝ⟯ Cₛ^∞⟮𝓘(ℝ, E); G, W⟯
      Cₛ^∞⟮𝓘(ℝ, E); G', W'⟯ m')
    (h : t + m ≤ s) (h' : t + m' ≤ s) (hDD' : ∀ u, D' (e u) = e' (D u)) (u : A.sobolevSpace s) :
    B.sobolevDifferentialOperatorCLM B' hD' h' (A.sobolevSpaceMapEquiv B e s u) =
      A'.sobolevSpaceMapEquiv B' e' t (A.sobolevDifferentialOperatorCLM A' hD h u) :=
  congrFun ((A.denseRange_ofContMDiffSection s).equalizer
    ((B.sobolevDifferentialOperatorCLM B' hD' h').continuous.comp
      (A.sobolevSpaceMapEquiv B e s).continuous)
    ((A'.sobolevSpaceMapEquiv B' e' t).continuous.comp
      (A.sobolevDifferentialOperatorCLM A' hD h).continuous)
    (funext fun u ↦ by simp [hDD'])) u

end TauCeti.SquareChartPartition
