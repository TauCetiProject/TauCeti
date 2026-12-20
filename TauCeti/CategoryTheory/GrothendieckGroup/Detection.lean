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

Integer-valued additive invariants with nonzero diagonal entries and zero off-diagonal
entries detect integral independence in exact `K₀`. A diagonal weight need not be a unit.
For instance, it may be the length of the endomorphism ring of a simple module over
the coefficient ring.
The proof applies `LinearIndependent.of_pairwise_dual_eq_zero_ne_zero` to the linear
forms obtained from `TauCeti.ExactK0.lift`.
-/

public section

namespace TauCeti.ExactK0

open CategoryTheory CategoryTheory.Limits

universe w

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C] {E : ExactStructure C} {ι : Type*}

/-- A diagonal family of integer-valued additive invariants with nonzero diagonal detects
linear independence of object classes in exact `K₀`, even for infinitely many labels. -/
theorem linearIndependent_of_diagonal (Θ : ι → C) (a : ι → AdditiveInvariant E ℤ)
    (h₀ : Pairwise fun i j ↦ (a i).obj (Θ j) = 0) (h₁ : ∀ i, (a i).obj (Θ i) ≠ 0) :
    LinearIndependent ℤ (fun i ↦ (of (Θ i) : ExactK0 E)) := by
  apply LinearIndependent.of_pairwise_dual_eq_zero_ne_zero _
    (fun i ↦ (lift (a i)).toIntLinearMap)
  · intro i j hij
    simpa using h₀ hij
  · intro i
    simpa using h₁ i

end TauCeti.ExactK0
