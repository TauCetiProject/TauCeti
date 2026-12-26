/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Weight

/-!
# Every character of a split torus has integral exponents

The character of the split torus of rank `σ` with exponent vector `μ : σ → ℤ` is
`TauCeti.SplitTorus.weightCharacter μ`. For finite `σ` every character has this form. If `σ` has one
element, the exponent vector is constant, so a character is given by one integer.

## Main results

* `TauCeti.SplitTorus.weightCharacter_surjective`: every character has an exponent vector.
* `TauCeti.SplitTorus.exists_weightCharacter_const_eq`: in rank one, a character is given by one
  integer.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 12.
-/

public section

namespace TauCeti.SplitTorus

variable {σ : Type*} [Fintype σ]

/-- Every character of a split torus of finite rank has an integral exponent vector. -/
theorem weightCharacter_surjective : Function.Surjective (weightCharacter (σ := σ)) := fun x ↦
  ⟨x.toAdd, weightCharacter_coe x.toAdd⟩

/-- Every character of a split torus of rank one is given by one integral exponent. -/
theorem exists_weightCharacter_const_eq [Subsingleton σ] (x : Multiplicative (σ →₀ ℤ)) :
    ∃ n : ℤ, (weightCharacter fun _ ↦ n) = x := by
  obtain ⟨μ, rfl⟩ := weightCharacter_surjective x
  cases isEmpty_or_nonempty σ with
  | inl _ => exact ⟨0, congrArg _ (Subsingleton.elim _ _)⟩
  | inr h =>
    obtain ⟨i⟩ := h
    exact ⟨μ i, congrArg _ (funext fun j ↦ congrArg μ (Subsingleton.elim i j))⟩

end TauCeti.SplitTorus
