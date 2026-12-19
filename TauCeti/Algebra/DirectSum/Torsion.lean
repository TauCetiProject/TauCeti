/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.GroupTheory.Torsion

/-!
# Torsion in direct sums

A direct sum of torsion additive commutative monoids is torsion: a finite sum of torsion elements
has finite order. Thus a family needs no uniform bound on the orders of its elements.

## Main results

* `IsAddTorsion.directSum`: direct sums of torsion additive commutative monoids are torsion.
-/

public section

open scoped DirectSum

namespace TauCeti

/-- A direct sum of torsion additive commutative monoids is torsion. -/
theorem _root_.IsAddTorsion.directSum {ι : Type*} {A : ι → Type*}
    [∀ i, AddCommMonoid (A i)] (hA : ∀ i, IsAddTorsion (A i)) :
    IsAddTorsion (⨁ i, A i) := by
  classical
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact IsOfFinAddOrder.zero
  | of i x => exact (DirectSum.of A i).isOfFinAddOrder (hA i x)
  | add x y hx hy => exact hx.add hy

end TauCeti
