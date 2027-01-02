/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.CharacteristicSet
public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Conjugation

/-!
# Characteristic sets of conjugate and real operators

Let `V` and `W` be smooth real vector bundles over a manifold `M` modelled on `ℝⁿ`, and let
`P : Γ(ℂ ⊗ V) → Γ(ℂ ⊗ W)` be an operator between the complexified bundles, with conjugate
`Pᶜ s = conj (P (conj s))` (`ContMDiffSection.intrinsicConj`). Conjugation reverses the phase
`exp(i x·ξ)`, so the principal symbol of `Pᶜ` at `ξ` is the conjugate of that of `P` at `-ξ`, and

`Char(Pᶜ) = -Char(P)`.

The complexification `D_ℂ` of a real operator `D : Γ(V) → Γ(W)` is its own conjugate, so its
characteristic set is symmetric under `ξ ↦ -ξ`. This matches the symmetry of the wave front sets of
distributional sections of real bundles.

## Main results

* `TauCeti.mk_mem_sectionClassicalCharacteristicSet_intrinsicConj_iff`: `ξ ∈ Char(Pᶜ)` exactly when
  `-ξ ∈ Char(P)`.
* `TauCeti.mk_neg_mem_sectionClassicalCharacteristicSet_complexifyLinearMap_iff`: for a real
  operator `D`, `-ξ ∈ Char(D_ℂ)` exactly when `ξ ∈ Char(D_ℂ)`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Springer, 1985, §18.1
  (characteristic sets of pseudodifferential operators).
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter III,
  §16 (the symbols of real operators and the involution `ξ ↦ -ξ`).
-/

public section

noncomputable section

open Bundle ContMDiffSection
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] V x)] [∀ x, IsComplexificationTopology (V x)]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {W : M → Type*} [TopologicalSpace (TotalSpace G W)] [∀ x, AddCommGroup (W x)]
  [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)] [FiberBundle G W] [VectorBundle ℝ G W]
  [ContMDiffVectorBundle ∞ G W 𝓘(ℝ, CoordinateSpace n)]
  [∀ x, TopologicalSpace (ℂ ⊗[ℝ] W x)] [∀ x, IsComplexificationTopology (W x)]
  {m : ℝ} {x : M} {ξ : TangentSpace 𝓘(ℝ, CoordinateSpace n) x →L[ℝ] ℝ}

/-- **The characteristic set of the conjugate operator** is the reflection of that of `P`:
`Char(Pᶜ) = -Char(P)`. -/
theorem mk_mem_sectionClassicalCharacteristicSet_intrinsicConj_iff
    {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification F, fun x ↦ ℂ ⊗[ℝ] V x⟯ →ₗ[ℂ]
      Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); Complexification G, fun x ↦ ℂ ⊗[ℝ] W x⟯} :
    TotalSpace.mk x ξ ∈ sectionClassicalCharacteristicSet m (ContMDiffSection.intrinsicConj P) ↔
      TotalSpace.mk x (-ξ) ∈ sectionClassicalCharacteristicSet m P := by
  simp only [mem_sectionClassicalCharacteristicSet_iff,
    bijective_sectionClassicalPrincipalSymbol_intrinsicConj_iff, ne_eq, neg_eq_zero]

/-- **The characteristic set of a real operator is symmetric**: `-ξ ∈ Char(D_ℂ)` exactly when
`ξ ∈ Char(D_ℂ)`, for the complexification `D_ℂ` of a real operator `D : Γ(V) → Γ(W)`. -/
theorem mk_neg_mem_sectionClassicalCharacteristicSet_complexifyLinearMap_iff
    {D : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); F, V⟯ →ₗ[ℝ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); G, W⟯} :
    TotalSpace.mk x (-ξ) ∈ sectionClassicalCharacteristicSet m (complexifyLinearMap D) ↔
      TotalSpace.mk x ξ ∈ sectionClassicalCharacteristicSet m (complexifyLinearMap D) := by
  rw [← mk_mem_sectionClassicalCharacteristicSet_intrinsicConj_iff,
    intrinsicConj_complexifyLinearMap]

end TauCeti
