/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.GroupTheory.Subgroup.Center

/-!
# Homomorphisms with central range

A group homomorphism whose range lies in the center of its target has values that commute with
every element of the target.

## Main results

* `TauCeti.commute_of_range_le_center`: a value of a homomorphism with central range commutes with
  every element.
-/

public section

namespace TauCeti

/-- A value of a homomorphism with central range commutes with every element. -/
theorem commute_of_range_le_center {F N B : Type*} [Group N] [Group B] [FunLike F N B]
    [MonoidHomClass F N B] (f : F) (hf : (f : N →* B).range ≤ Subgroup.center B) (n : N)
    (x : B) : Commute (f n) x :=
  (hf ⟨n, rfl⟩).comm x

end TauCeti
