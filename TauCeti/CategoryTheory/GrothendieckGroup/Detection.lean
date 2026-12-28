/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Exact
public import TauCeti.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Detecting independence by additive invariants

Integer-valued additive invariants detect integral independence in exact `K₀` when
the matrix of their values is triangular with nonzero diagonal. A ranking in any
preorder specifies the allowed off-diagonal entries. A constant ranking gives the
diagonal criterion. The diagonal weights need not be units, as when a weight is
the length of the endomorphism ring of a simple module over the coefficient ring.
-/

public section

namespace TauCeti.ExactK0

open CategoryTheory CategoryTheory.Limits

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C] {E : ExactStructure C} {ι : Type*}

/-- A family of tests with nonzero diagonal detects independence if test `i` can
be nonzero away from `i` only on labels of strictly lower rank. -/
theorem linearIndependent_of_triangular {α : Type*} [Preorder α]
    (Θ : ι → C) (a : ι → AdditiveInvariant E ℤ) (κ : ι → α)
    (h₀ : ∀ i j, i ≠ j → ¬ κ j < κ i → (a i).obj (Θ j) = 0)
    (h₁ : ∀ i, (a i).obj (Θ i) ≠ 0) :
    LinearIndependent ℤ (fun i ↦ (of (Θ i) : ExactK0 E)) := by
  apply LinearIndependent.of_dual_eq_zero_of_not_lt _ (fun i ↦ (lift (a i)).toIntLinearMap) κ
  · intro i j hij hji
    simpa using h₀ i j hij hji
  · intro i
    simpa using h₁ i

/-- A diagonal family of integer-valued additive invariants with nonzero diagonal detects
linear independence of object classes in exact `K₀`, even for infinitely many labels. -/
theorem linearIndependent_of_diagonal (Θ : ι → C) (a : ι → AdditiveInvariant E ℤ)
    (h₀ : Pairwise fun i j ↦ (a i).obj (Θ j) = 0) (h₁ : ∀ i, (a i).obj (Θ i) ≠ 0) :
    LinearIndependent ℤ (fun i ↦ (of (Θ i) : ExactK0 E)) :=
  linearIndependent_of_triangular Θ a (fun _ ↦ (0 : ℕ)) (fun _ _ hij _ ↦ h₀ hij) h₁

end TauCeti.ExactK0
