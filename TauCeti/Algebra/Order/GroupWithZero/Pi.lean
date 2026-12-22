/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Fintype.Lattice

/-!
# Comparing functions by a maximal coordinate ratio

On a finite nonempty type, every function into a linearly ordered group with zero lies below a
scalar multiple of a strictly positive function, with equality at a coordinate where the ratio is
maximal. The order only has to be compatible with multiplication on the right (`MulPosReflectLT`,
which in a linear order is equivalent to `MulPosMono`), so this covers linearly ordered semifields
and division rings as well as linearly ordered commutative groups with zero.

## Main results

* `TauCeti.exists_le_smul_of_pos`: domination by a scalar multiple of a positive function,
  with a coordinate where equality holds.
-/

public section

namespace TauCeti

/-- On a finite nonempty type, a function `y` lies below `(y i / v i) • v` for a coordinate `i`
where the ratio `y i / v i` is maximal, and the two agree at `i`. -/
theorem exists_le_smul_of_pos {n K : Type*} [Finite n] [Nonempty n] [GroupWithZero K]
    [LinearOrder K] [MulPosReflectLT K] {v : n → K} (hv : ∀ i, 0 < v i) (y : n → K) :
    ∃ i, y ≤ (y i / v i) • v ∧ y i = y i / v i * v i := by
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => y i / v i
  exact ⟨i, fun k ↦ (div_le_iff₀ (hv k)).1 (hi k), (div_mul_cancel₀ _ (hv i).ne').symm⟩

end TauCeti
