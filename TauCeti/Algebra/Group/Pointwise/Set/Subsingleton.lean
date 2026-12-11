/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Pointwise products with at most two points

In a cancellative commutative monoid in which squaring is injective, if the pointwise product
`D * E` has at most two points `a` and `b`, then `D` or `E` has at most one point
(`Set.subsingleton_or_subsingleton_of_mul_subset_pair`). With two distinct points `d, d'` of `D`
and `e, e'` of `E`, cancellation forces `d * e = d' * e'` and `d * e' = d' * e`, so
`d ^ 2 = d' ^ 2`. The additive version
(`Set.subsingleton_or_subsingleton_of_add_subset_pair`) is about Minkowski sums.

This is the lattice step of the segment criterion for the irreducibility of a multivariate
polynomial whose Newton polytope is a segment between distinct exponent vectors whose only
lattice points are its endpoints.

## Main statements

* `Set.subsingleton_or_subsingleton_of_mul_subset_pair`: if `D * E ⊆ {a, b}`, then `D` or `E` is
  a subsingleton; its additive version `Set.subsingleton_or_subsingleton_of_add_subset_pair`.
-/

public section

open scoped Pointwise

namespace Set

/-- In a cancellative commutative monoid in which squaring is injective, if the pointwise product
`D * E` lies in `{a, b}`, then `D` or `E` has at most one point. -/
@[to_additive /-- In a cancellative commutative additive monoid in which doubling is injective, if
the Minkowski sum `D + E` lies in `{a, b}`, then `D` or `E` has at most one point. -/]
theorem subsingleton_or_subsingleton_of_mul_subset_pair {M : Type*} [CommMonoid M]
    [IsCancelMul M] (hM : Function.Injective fun x : M ↦ x ^ 2) {D E : Set M} {a b : M}
    (h : D * E ⊆ {a, b}) :
    D.Subsingleton ∨ E.Subsingleton := by
  refine or_iff_not_imp_left.2 fun hD e he e' he' ↦ by_contra fun hee ↦ ?_
  obtain ⟨d, hd, d', hd', hdd⟩ := not_subsingleton_iff.1 hD
  have hs (x y : M) (hx : x ∈ D) (hy : y ∈ E) : x * y = a ∨ x * y = b := h (mul_mem_mul hx hy)
  -- Two of the values `a`, `b` that differ from a third one are equal.
  have key {x y z : M} (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b)
      (hxz : x ≠ z) (hyz : y ≠ z) : x = y := by
    grind
  have hne {x y : M} (z : M) (hxy : x ≠ y) : z * x ≠ z * y := fun h ↦ hxy (mul_left_cancel h)
  have hne' {x y : M} (z : M) (hxy : x ≠ y) : x * z ≠ y * z := fun h ↦ hxy (mul_right_cancel h)
  have h₁ : d * e' = d' * e := key (hs _ _ hd he') (hs _ _ hd' he) (hs _ _ hd he)
    (hne d (Ne.symm hee)) (hne' e (Ne.symm hdd))
  have h₂ : d' * e' = d * e := key (hs _ _ hd' he') (hs _ _ hd he) (hs _ _ hd' he)
    (hne d' (Ne.symm hee)) (hne' e hdd)
  refine hdd (hM (mul_right_cancel (b := e * e') ?_))
  calc d ^ 2 * (e * e') = (d * e') * (d * e) := by rw [sq, mul_comm e, mul_mul_mul_comm]
    _ = (d' * e) * (d' * e') := by rw [h₁, ← h₂]
    _ = d' ^ 2 * (e * e') := by rw [sq, mul_mul_mul_comm]

end Set
