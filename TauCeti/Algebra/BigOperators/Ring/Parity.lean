/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Ring.Parity

/-!
# Parity of finite products

A finite product of odd elements of a commutative semiring is odd (`Finset.odd_prod`): the odd
elements contain `1` and are closed under multiplication.
-/

public section

/-- A finite product of odd elements of a commutative semiring is odd. -/
theorem Finset.odd_prod {ι R : Type*} [CommSemiring R] {s : Finset ι} {f : ι → R}
    (h : ∀ i ∈ s, Odd (f i)) : Odd (∏ i ∈ s, f i) :=
  Finset.prod_induction f Odd (fun _ _ ↦ Odd.mul) odd_one h
