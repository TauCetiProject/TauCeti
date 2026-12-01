/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.ArchimedeanDensely

/-!
# Automorphisms of an infinite cyclic group

A group isomorphic to `Multiplicative ℤ` has exactly two automorphisms: the identity and the
inversion. This transports Mathlib's classification of the automorphisms of `ℤ`
(`Int.addEquiv_eq_refl_or_neg`) along the isomorphism with `MulAut.congr`, passing between `ℤ`
and `Multiplicative ℤ` with `AddEquiv.toMultiplicative`.

## Main results

* `MulAut.eq_one_or_apply_eq_inv_of_mulEquiv_int`: every automorphism of a group isomorphic to
  `Multiplicative ℤ` is the identity or the inversion.
-/

public section

namespace MulAut

/-- **Automorphisms of an infinite cyclic group.** Every automorphism of a group isomorphic to
`Multiplicative ℤ` is the identity or the inversion. -/
theorem eq_one_or_apply_eq_inv_of_mulEquiv_int {G : Type*} [Group G]
    (e : G ≃* Multiplicative ℤ) (φ : MulAut G) : φ = 1 ∨ ∀ y, φ y = y⁻¹ := by
  let ψ := AddEquiv.toMultiplicative.symm (MulAut.congr e φ)
  have key (y : G) : e (φ y) = .ofAdd (ψ (e y).toAdd) := by simp [ψ]
  rcases Int.addEquiv_eq_refl_or_neg ψ with h | h <;> rw [h] at key
  · exact Or.inl (MulEquiv.ext fun y ↦ e.injective (by simp [key]))
  · exact Or.inr fun y ↦ e.injective (by simp [key])

end MulAut
