/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Equiv.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Inversion identifies a set with its pointwise inverse

For a set `s` in a type with an involutive inversion, `x ↦ x⁻¹` is a bijection from the pointwise
inverse `s⁻¹` onto `s` (`Set.invEquiv`); its additive version is `Set.negEquiv`.

## Main definitions

* `Set.invEquiv`: the equivalence `↥(s⁻¹) ≃ s`, `x ↦ x⁻¹`, whose inverse is again `x ↦ x⁻¹`.
-/

public section

open scoped Pointwise

namespace Set

variable {α : Type*} [InvolutiveInv α]

/-- Inversion `x ↦ x⁻¹` as an equivalence between the pointwise inverse `s⁻¹` of a set and `s`. -/
@[expose, to_additive /-- Negation `x ↦ -x` as an equivalence between the pointwise negation
`-s` of a set and `s`. -/]
def invEquiv (s : Set α) : (s⁻¹ : Set α) ≃ s :=
  (Equiv.inv α).subtypeEquiv fun _ ↦ mem_inv

/-- `Set.invEquiv` sends `x ∈ s⁻¹` to `x⁻¹ ∈ s`. -/
@[to_additive (attr := simp) /-- `Set.negEquiv` sends `x ∈ -s` to `-x ∈ s`. -/]
theorem coe_invEquiv_apply (s : Set α) (x : (s⁻¹ : Set α)) : (s.invEquiv x : α) = (x : α)⁻¹ :=
  rfl

/-- The inverse of `Set.invEquiv` sends `x ∈ s` to `x⁻¹ ∈ s⁻¹`. -/
@[to_additive (attr := simp) /-- The inverse of `Set.negEquiv` sends `x ∈ s` to `-x ∈ -s`. -/]
theorem coe_invEquiv_symm_apply (s : Set α) (x : s) : (s.invEquiv.symm x : α) = (x : α)⁻¹ :=
  rfl

end Set
