/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Hom.Defs

/-!
# Nondegenerate ordinary roots

The Calegari–Geraghty four-factor condition `IsNondegenerateOrdinaryRoots` is used for
ordinary roots in the `GSp₄` setting. We give its factorwise characterization over rings
without zero divisors, its symmetry over commutative rings, and its invariance under
injective ring homomorphisms. The `simp` rule `isNondegenerateOrdinaryRoots_iff`
exposes the four exclusions without unfolding the product in callers.

## References

* F. Calegari and D. Geraghty,
  *Minimal modularity lifting for nonregular symplectic representations* (2020),
  Theorem 1.1(2) and §4.
-/

public section

namespace TauCeti

/-- Two elements satisfy the nondegenerate ordinary-root condition when the product of
the four differences is nonzero. Neither `α` nor `β` is required to be a unit. -/
def IsNondegenerateOrdinaryRoots {R : Type*} [Ring R] (α β : R) : Prop :=
  (α ^ 2 - 1) * (β ^ 2 - 1) * (α - β) * (α ^ 2 * β ^ 2 - 1) ≠ 0

/-- The defining product computes nondegeneracy over any ring. -/
@[simp low]
theorem isNondegenerateOrdinaryRoots_def {R : Type*} [Ring R] {α β : R} :
    IsNondegenerateOrdinaryRoots α β ↔
      (α ^ 2 - 1) * (β ^ 2 - 1) * (α - β) * (α ^ 2 * β ^ 2 - 1) ≠ 0 :=
  Iff.rfl

/-- In a ring without zero divisors, nondegeneracy is equivalent to the two squares
differing from `1`, the roots being distinct, and the product of their squares differing
from `1`. -/
@[simp]
theorem isNondegenerateOrdinaryRoots_iff {R : Type*} [Ring R] [NoZeroDivisors R]
    {α β : R} :
    IsNondegenerateOrdinaryRoots α β ↔
      α ^ 2 ≠ 1 ∧ β ^ 2 ≠ 1 ∧ α ≠ β ∧ α ^ 2 * β ^ 2 ≠ 1 := by
  rw [IsNondegenerateOrdinaryRoots]
  simp only [mul_ne_zero_iff, sub_ne_zero, and_assoc]

/-- In a commutative ring, exchanging `α` and `β` preserves nondegeneracy. -/
theorem IsNondegenerateOrdinaryRoots.swap {R : Type*} [CommRing R] {α β : R}
    (h : IsNondegenerateOrdinaryRoots α β) : IsNondegenerateOrdinaryRoots β α := by
  have hswap :
      (β ^ 2 - 1) * (α ^ 2 - 1) * (β - α) * (β ^ 2 * α ^ 2 - 1) =
        -((α ^ 2 - 1) * (β ^ 2 - 1) * (α - β) * (α ^ 2 * β ^ 2 - 1)) := by
    rw [← neg_sub α β]
    simp only [mul_neg, neg_mul, mul_assoc, mul_comm]
  rw [isNondegenerateOrdinaryRoots_def] at h ⊢
  rw [hswap, neg_ne_zero]
  exact h

/-- An injective ring homomorphism `f` preserves and reflects nondegeneracy. -/
theorem RingHom.isNondegenerateOrdinaryRoots_map_iff_of_injective
    {R S : Type*} [Ring R] [Ring S]
    (f : R →+* S) (hf : Function.Injective f) {α β : R} :
    IsNondegenerateOrdinaryRoots (f α) (f β) ↔ IsNondegenerateOrdinaryRoots α β := by
  have hmap :
      f ((α ^ 2 - 1) * (β ^ 2 - 1) * (α - β) * (α ^ 2 * β ^ 2 - 1)) =
        ((f α) ^ 2 - 1) * ((f β) ^ 2 - 1) * (f α - f β) * ((f α) ^ 2 * (f β) ^ 2 - 1) := by
    simp only [map_mul, map_sub, map_pow, map_one]
  rw [IsNondegenerateOrdinaryRoots, IsNondegenerateOrdinaryRoots, ← hmap, ← map_zero f]
  exact not_congr hf.eq_iff

end TauCeti
