/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
public import TauCeti.Geometry.Diffeomorphism.PushforwardOperator
public import TauCeti.RepresentationTheory.Invariants
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Diffeomorph
import TauCeti.Geometry.Manifold.Diffeomorph.Basic

/-!
# Averaging pseudodifferential operators between bundles over a finite group

Let a finite group `G` act on a manifold `M` modelled on `ℝⁿ` by diffeomorphisms, and on the
sections of smooth complex vector bundles `E`, `F` of finite rank over `M` by representations
`σ_E`, `σ_F` covering this action, for instance through smooth bundle maps `E → E` and `F → F`
covering the action on `M`. Then `G` acts on the operators `Γ(E) → Γ(F)` by
`g • P = σ_F(g) ∘ P ∘ σ_E(g)⁻¹` (`Representation.linHom`), and Mathlib's
`Representation.averageMap` of this action is the average `|G|⁻¹ ∑_g σ_F(g) ∘ P ∘ σ_E(g)⁻¹`, an
operator commuting with the actions of `G`. This file shows that the average of a classical
pseudodifferential operator of order `m` is again one, since each `σ_F(g) ∘ P ∘ σ_E(g)⁻¹` is
(`TauCeti.comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul`). This is how an
operator between bundles is made equivariant without changing its order; the scalar form is
`TauCeti.averageMap_mem_classicalPseudodifferentialOperators`.

## Main results

* `TauCeti.averageMap_linHom_mem_sectionClassicalPseudodifferentialOperators`: averaging over a
  finite group acting on the bundles preserves the order.

## References

* M. F. Atiyah, I. M. Singer, *The index of elliptic operators: I*, Ann. of Math. 87 (1968),
  §5, (5.5)–(5.6), pp. 516–517 (averaging pseudodifferential operators over a compact group).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯} {m : ℝ}

/-- **Averaging over a finite group preserves the order.** Let a finite group `G` act on `M` by
diffeomorphisms `ρ g`, and on the sections of `E` and of `F`, with finite-dimensional fibres, by
representations `σ_E` and `σ_F` covering this action:
`σ_E(g) (f s) = (f ∘ (ρ g)⁻¹) σ_E(g) s`, and likewise for `σ_F`, for instance through smooth
bundle maps `E → E` and `F → F` covering `ρ g`. If `P : Γ(E) → Γ(F)` is a classical
pseudodifferential operator of order `m`, then so is its average
`|G|⁻¹ ∑_g σ_F(g) ∘ P ∘ σ_E(g)⁻¹`, an operator commuting with the actions of `G`
(`Representation.averageMap`, `Representation.linHom`). -/
theorem averageMap_linHom_mem_sectionClassicalPseudodifferentialOperators [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] {G : Type*} [Group G] [Fintype G]
    (ρ : G →* (M ≃ₘ^∞⟮𝓘(ℝ, CoordinateSpace n), 𝓘(ℝ, CoordinateSpace n)⟯ M))
    (σE : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯)
    (σF : Representation ℂ G Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯)
    (hσE : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) s,
      σE g (f • s) = (ρ g).symm.compRightComplexAlgEquiv f • σE g s)
    (hσF : ∀ g (f : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; 𝓘(ℝ, ℂ), ℂ⟯) h,
      σF g (f • h) = (ρ g).symm.compRightComplexAlgEquiv f • σF g h)
    (hP : P ∈ sectionClassicalPseudodifferentialOperators m) :
    Representation.averageMap (Representation.linHom σE σF) P ∈
      sectionClassicalPseudodifferentialOperators m := by
  rw [Representation.averageMap_apply]
  refine Submodule.smul_mem _ _ <| Submodule.sum_mem _ fun g _ ↦ ?_
  rw [Representation.linHom_apply]
  refine comp_comp_mem_sectionClassicalPseudodifferentialOperators_of_map_smul (ρ g) hP
    (fun f s ↦ ?_) (hσF g)
  rw [hσE, map_inv, Diffeomorph.inv_def, Diffeomorph.symm_symm]

end TauCeti
