/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Algebra.Defs
import TauCeti.Algebra.Ring.Idempotent.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Tactic.Abel

/-!
# Unitary scalar action on a star projection

A unitary scalar on the image of a star projection, acting as the identity on the complement,
gives a unitary element of the ambient algebra.
-/

public section

/-- Acting by a unitary scalar on a star projection and by the identity on its complement
is unitary. -/
theorem IsStarProjection.one_add_sub_one_smul_mem_unitary {R A : Type*}
    [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [StarModule R A]
    {p : A} (hp : IsStarProjection p) (u : unitary R) :
    1 + ((u : R) - 1) • p ∈ unitary A := by
  let f (a : R) := p * algebraMap R A a + 1 - p
  have hf (a : R) : 1 + (a - 1) • p = f a := by
    rw [sub_smul, one_smul, Algebra.smul_def, Algebra.commutes]
    dsimp only [f]
    abel
  have hstar : star (f u) = f (star (u : R)) := by
    rw [← hf, ← hf, star_add, star_one, star_smul, star_sub, star_one, hp.isSelfAdjoint.star_eq]
  have hmul (a b : R) (hab : a * b = 1) : f a * f b = 1 := by
    dsimp only [f]
    rw [hp.isIdempotentElem.mul_add_one_sub_mul_mul_add_one_sub (Algebra.commutes _ _).symm,
      ← map_mul, hab, map_one, mul_one, add_sub_cancel_left]
  rw [hf, Unitary.mem_iff, hstar]
  exact ⟨hmul _ _ (Unitary.coe_star_mul_self u), hmul _ _ (Unitary.coe_mul_star_self u)⟩
