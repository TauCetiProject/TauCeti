/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs

/-!
# Products up to sign

Products of elements that agree up to sign also agree up to sign. Cancelling a square from a
signed square relation preserves the sign alternative.

## Main results

* `TauCeti.mul_eq_mul_or_eq_neg_mul`: the binary sign rule.
* `TauCeti.prod_eq_prod_or_eq_neg_prod`: the finite-product sign rule.
* `TauCeti.mul_inv_sq_eq_or_eq_neg`: cancelling a square in a signed square relation.
-/

public section

namespace TauCeti

/-- If two pairs of elements agree up to sign, their products agree up to sign. -/
theorem mul_eq_mul_or_eq_neg_mul {M : Type*} [Monoid M] [HasDistribNeg M]
    {a b x y : M} (ha : a = x ∨ a = -x) (hb : b = y ∨ b = -y) :
    a * b = x * y ∨ a * b = -(x * y) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (mul_neg _ _)
  · exact Or.inr (neg_mul _ _)
  · exact Or.inl (neg_mul_neg _ _)

/-- If two finite families agree termwise up to sign, their products agree up to sign. -/
theorem prod_eq_prod_or_eq_neg_prod {M : Type*} [CommMonoid M] [HasDistribNeg M]
    {α : Type*} (s : Finset α) (a b : α → M)
    (h : ∀ i ∈ s, a i = b i ∨ a i = -b i) :
    ∏ i ∈ s, a i = ∏ i ∈ s, b i ∨ ∏ i ∈ s, a i = -∏ i ∈ s, b i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact mul_eq_mul_or_eq_neg_mul (h i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- Cancelling a square from a signed equality preserves the two possible signs. -/
theorem mul_inv_sq_eq_or_eq_neg {G : Type*} [CommGroup G] [HasDistribNeg G] (u P y : G)
    (hs : u ^ 2 = P ^ 2 * y ∨ u ^ 2 = -(P ^ 2 * y)) :
    (u * P⁻¹) ^ 2 = y ∨ (u * P⁻¹) ^ 2 = -y := by
  have hcalc : P ^ 2 * y * (P ^ 2)⁻¹ = y := by
    rw [mul_right_comm, mul_inv_cancel, one_mul]
  rw [mul_pow, inv_pow]
  rcases hs with h | h
  · left; rw [h, hcalc]
  · right
    rw [h, neg_mul, hcalc]

end TauCeti
