/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
import TauCeti.GroupTheory.Coset.Fiber

/-!
# Distance to uniform measure under finite quotients

Pushing weights along a surjective homomorphism of finite groups preserves uniform measure
and contracts the sum of absolute discrepancies from uniform measure. Thus a single
equidistribution estimate on a finite group controls every quotient with the same constant.
-/

public section

open Finset

namespace AddMonoidHom

variable {G H : Type*} [AddGroup G] [AddZeroClass H] [Fintype G] [Fintype H]
  [DecidableEq H] (f : G →+ H)

/-- Summing weights over the fibres of a surjective homomorphism cannot increase their
`ℓ¹` distance from the uniform distribution. No positivity or mass hypothesis is needed. -/
theorem sum_abs_sum_fiber_sub_uniform_le {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (hf : Function.Surjective f) (p : G → K) :
    ∑ y, |(∑ x with f x = y, p x) - 1 / (Fintype.card H : K)| ≤
      ∑ x, |p x - 1 / (Fintype.card G : K)| := by
  rw [← sum_fiberwise univ f]
  refine sum_le_sum fun y _ ↦ ?_
  rw [← f.sum_fiber_one_div_card_of_surjective hf K (Nat.cast_ne_zero.mpr Nat.card_pos.ne') y,
    ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

end AddMonoidHom
