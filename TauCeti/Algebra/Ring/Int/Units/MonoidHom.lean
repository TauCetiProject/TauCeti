/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Data.Int.Order.Units

/-!
# Characters with values in the signs

A character `σ : G → ℤˣ = {±1}` is its own inverse.

## Main results

* `MonoidHom.intUnits_mul_self`: `σ * σ = 1`.
-/

public section

/-- A character with values in the signs `ℤˣ = {±1}` squares to the trivial character. -/
@[simp] theorem MonoidHom.intUnits_mul_self {G : Type*} [MulOneClass G] (σ : G →* ℤˣ) :
    σ * σ = 1 :=
  MonoidHom.ext fun x => Int.units_mul_self (σ x)
