/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Parametrix

/-!
# Finite sums of pseudodifferential operators of real orders between bundles

Let `E` and `F` be smooth complex vector bundles over a manifold `M` modelled on `ℝⁿ`, and write
`Ψ^m(E, F)` for the classical pseudodifferential operators of real order `m` from the sections of
`E` to those of `F`. Classical expansions descend in integer steps, so the sum of two operators
whose orders do not differ by an integer need not be classical of any order. This file introduces
the space `Ψ^ℝ(E, F) = ∑ₘ Ψ^m(E, F)` of finite sums of classical operators of arbitrary real orders
(`TauCeti.sectionClassicalPseudodifferentialRealOrderOperators`).

These spaces contain the identities and are closed under composition
(`TauCeti.comp_mem_sectionClassicalPseudodifferentialRealOrderOperators`), and the operators of
order `-∞` absorb composition with them on either side. So they are the morphisms of a category in
which the operators of order `-∞` form an ideal.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, §18.1
  (pseudodifferential operators between sections of vector bundles).
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [T2Space M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U]
  {G : M → Type*} [TopologicalSpace (TotalSpace U G)] [∀ x, AddCommGroup (G x)]
  [∀ x, Module ℝ (G x)] [∀ x, Module ℂ (G x)] [∀ x, TopologicalSpace (G x)] [FiberBundle U G]
  [VectorBundle ℝ U G] [VectorBundle ℂ U G] [ContMDiffVectorBundle ∞ U G 𝓘(ℝ, CoordinateSpace n)]

/-- The space **`Ψ^ℝ(E, F)` of finite sums of classical pseudodifferential operators of arbitrary
real orders** from the smooth sections of `E` to those of `F`. -/
def sectionClassicalPseudodifferentialRealOrderOperators :
    Submodule ℂ
      (Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯) :=
  ⨆ m : ℝ, sectionClassicalPseudodifferentialOperators m

variable {P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {R : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); U, G⟯}

theorem sectionClassicalPseudodifferentialRealOrderOperators_eq_iSup :
    sectionClassicalPseudodifferentialRealOrderOperators (n := n) (M := M) (V := V) (E := E)
      (W := W) (F := F) = ⨆ m : ℝ, sectionClassicalPseudodifferentialOperators m :=
  (rfl)

/-- A classical pseudodifferential operator of any real order lies in `Ψ^ℝ(E, F)`. -/
theorem sectionClassicalPseudodifferentialOperators_le_realOrderOperators (m : ℝ) :
    sectionClassicalPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) m ≤ sectionClassicalPseudodifferentialRealOrderOperators :=
  le_iSup (fun m : ℝ ↦ sectionClassicalPseudodifferentialOperators m) m

/-- An operator of order `-∞` lies in `Ψ^ℝ(E, F)`. -/
theorem sectionSmoothingPseudodifferentialOperators_le_realOrderOperators :
    sectionSmoothingPseudodifferentialOperators (n := n) (M := M) (V := V) (E := E) (W := W)
      (F := F) ≤ sectionClassicalPseudodifferentialRealOrderOperators :=
  (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
    0).trans (sectionClassicalPseudodifferentialOperators_le_realOrderOperators 0)

/-- **Induction on operators of all real orders.** A property of the operators in `Ψ^ℝ(E, F)` which
holds for the classical operators of every order and is stable under sums holds on
`Ψ^ℝ(E, F)`. -/
@[elab_as_elim]
theorem sectionClassicalPseudodifferentialRealOrderOperators_induction
    {motive : ∀ P : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯,
      P ∈ sectionClassicalPseudodifferentialRealOrderOperators → Prop}
    (mem : ∀ (m : ℝ) P (hP : P ∈ sectionClassicalPseudodifferentialOperators m), motive P
      (sectionClassicalPseudodifferentialOperators_le_realOrderOperators m hP))
    (add : ∀ P Q hP hQ, motive P hP → motive Q hQ → motive (P + Q) (add_mem hP hQ))
    (hP : P ∈ sectionClassicalPseudodifferentialRealOrderOperators) : motive P hP :=
  Submodule.iSup_induction' _ (motive := motive) mem (mem 0 0 (zero_mem _)) add hP

/-- The identity lies in `Ψ^ℝ(E, E)`. -/
theorem id_mem_sectionClassicalPseudodifferentialRealOrderOperators
    [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] :
    LinearMap.id ∈ sectionClassicalPseudodifferentialRealOrderOperators (n := n) (M := M) (V := V)
      (E := E) (W := V) (F := E) :=
  sectionClassicalPseudodifferentialOperators_le_realOrderOperators 0
    id_mem_sectionClassicalPseudodifferentialOperators

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [FiniteDimensional ℂ W]

/-- **Finite sums of operators of real orders compose**: `Ψ^ℝ(F, G) ∘ Ψ^ℝ(E, F) ⊆ Ψ^ℝ(E, G)`. -/
theorem comp_mem_sectionClassicalPseudodifferentialRealOrderOperators
    (hR : R ∈ sectionClassicalPseudodifferentialRealOrderOperators)
    (hP : P ∈ sectionClassicalPseudodifferentialRealOrderOperators) :
    R ∘ₗ P ∈ sectionClassicalPseudodifferentialRealOrderOperators := by
  induction hR using sectionClassicalPseudodifferentialRealOrderOperators_induction with
  | add R R' _ _ hR hR' => rw [LinearMap.add_comp]; exact add_mem hR hR'
  | mem m' R hR =>
    induction hP using sectionClassicalPseudodifferentialRealOrderOperators_induction with
    | add P P' _ _ hP hP' => rw [LinearMap.comp_add]; exact add_mem hP hP'
    | mem m P hP =>
      exact sectionClassicalPseudodifferentialOperators_le_realOrderOperators _
        (comp_mem_sectionClassicalPseudodifferentialOperators hR hP)

/-- If `R` has order `-∞` and `P ∈ Ψ^ℝ(E, F)`, then `R ∘ P` has order `-∞`. -/
theorem comp_mem_sectionSmoothingPseudodifferentialOperators_of_left_of_mem_realOrder
    (hR : R ∈ sectionSmoothingPseudodifferentialOperators)
    (hP : P ∈ sectionClassicalPseudodifferentialRealOrderOperators) :
    R ∘ₗ P ∈ sectionSmoothingPseudodifferentialOperators := by
  induction hP using sectionClassicalPseudodifferentialRealOrderOperators_induction with
  | mem m P hP => exact comp_mem_sectionSmoothingPseudodifferentialOperators_of_left hR hP
  | add P P' _ _ hP hP' => rw [LinearMap.comp_add]; exact add_mem hP hP'

/-- If `R ∈ Ψ^ℝ(F, G)` and `P` has order `-∞`, then `R ∘ P` has order `-∞`. -/
theorem comp_mem_sectionSmoothingPseudodifferentialOperators_of_right_of_mem_realOrder
    (hR : R ∈ sectionClassicalPseudodifferentialRealOrderOperators)
    (hP : P ∈ sectionSmoothingPseudodifferentialOperators) :
    R ∘ₗ P ∈ sectionSmoothingPseudodifferentialOperators := by
  induction hR using sectionClassicalPseudodifferentialRealOrderOperators_induction with
  | mem m R hR => exact comp_mem_sectionSmoothingPseudodifferentialOperators_of_right hR hP
  | add R R' _ _ hR hR' => rw [LinearMap.add_comp]; exact add_mem hR hR'

end TauCeti
