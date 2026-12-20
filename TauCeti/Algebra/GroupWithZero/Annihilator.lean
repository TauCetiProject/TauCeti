/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Order.Concept

/-!
# Left annihilators of subsets

The *left annihilator* `X.leftAnnihilator` of a subset `X` of a type `S` with a multiplication and
a zero is the set of all `a` with `a * x = 0` for every `x ∈ X`. It is the lower polar
(`lowerPolar`) of `X` along the relation `a * x = 0`, so larger sets have smaller left
annihilators (`Set.leftAnnihilator_antitone`).

The ascending chain condition on the left annihilators of `S` is the instance
`WellFoundedGT (Set.range (Set.leftAnnihilator (S := S)))`. Right annihilators are the left
annihilators of `Sᵐᵒᵖ`.
-/

public section

namespace Set

variable {S : Type*}

section Mul

variable [Mul S] [Zero S]

/-- The *left annihilator* of a subset `X`: the elements `a` with `a * x = 0` for every
`x ∈ X`. -/
def leftAnnihilator (X : Set S) : Set S :=
  lowerPolar (fun a x ↦ a * x = 0) X

@[simp]
theorem mem_leftAnnihilator {X : Set S} {a : S} : a ∈ X.leftAnnihilator ↔ ∀ x ∈ X, a * x = 0 :=
  mem_lowerPolar_iff

/-- A larger set has a smaller left annihilator. -/
theorem leftAnnihilator_antitone : Antitone (leftAnnihilator (S := S)) :=
  lowerPolar_anti _

theorem mem_leftAnnihilator_singleton {a y : S} : a ∈ leftAnnihilator {y} ↔ a * y = 0 :=
  mem_lowerPolar_singleton _

end Mul

theorem zero_mem_leftAnnihilator [MulZeroClass S] (X : Set S) : 0 ∈ X.leftAnnihilator :=
  mem_leftAnnihilator.2 fun x _ ↦ zero_mul x

end Set
