/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# Distinct roots after multiplying by a linear factor

Over an integral domain, multiplying a polynomial `p` by `X - C a` at a point `a` where `p` does
not vanish adds exactly one distinct root (`Polynomial.card_roots_toFinset_X_sub_C_mul`). This is
the counting step of root-interlacing arguments, which add the endpoints of an interval to the roots
produced by Rolle's theorem.
-/

public section

open Finset

namespace Polynomial

variable {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]

/-- Multiplying `p` by `X - C a` at a point `a` where `p` does not vanish adds exactly one distinct
root. -/
theorem card_roots_toFinset_X_sub_C_mul {p : R[X]} {a : R} (ha : p.eval a ≠ 0) :
    ((X - C a) * p).roots.toFinset.card = p.roots.toFinset.card + 1 := by
  have hp : p ≠ 0 := fun h => ha (by simp [h])
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero a) hp), roots_X_sub_C, Multiset.toFinset_add,
    Multiset.toFinset_singleton, ← insert_eq, card_insert_of_notMem]
  rwa [Multiset.mem_toFinset, mem_roots hp, IsRoot.def]

end Polynomial
