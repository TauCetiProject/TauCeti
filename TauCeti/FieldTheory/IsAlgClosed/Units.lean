/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.GroupTheory.Divisible.Units

/-!
# Divisibility of the units of an algebraically closed field

Every unit of an algebraically closed field has an `n`-th root for each nonzero natural
number `n`, in every characteristic. The resulting rootability instance allows the additive
type tag of the unit group to be used as a divisible group, for example to extend characters
from subgroups by Baer's criterion. In particular every unit is the square of a unit
(`TauCeti.IsAlgClosed.exists_sq_eq_units`), which is the hypothesis under which `PSL(2, k)` and
`PGL(2, k)` have the same point stabilizers on the projective line.
-/

public section

namespace TauCeti.IsAlgClosed

variable (k : Type*) [Field k] [IsAlgClosed k]

/-- The unit group of an algebraically closed field is divisible. -/
noncomputable instance unitsRootableByNat : RootableBy kˣ ℕ :=
  unitsRootableByNatOfExistsPow fun _ hn a ↦
    IsAlgClosed.exists_pow_nat_eq (a : k) (Nat.pos_of_ne_zero hn)

variable {k} in
/-- Every unit of an algebraically closed field is the square of a unit. -/
theorem exists_sq_eq_units (r : kˣ) : ∃ s : kˣ, s ^ 2 = r :=
  RootableBy.surjective_pow kˣ ℕ two_ne_zero r

end TauCeti.IsAlgClosed
