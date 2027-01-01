/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pi.Hom
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Coordinatewise integer casts of vectors

Casting the entries of `Pi.single i n` amounts to casting its coefficient. In particular,
the standard coordinate vectors are preserved when passing from integers to rationals.
Casting the entries of a vector of natural numbers to `ℤ` and then to `R` amounts to casting them
to `R`.
-/

public section

/-- Casting the value of `Pi.single i n` at `j` gives the value of `Pi.single i (n : R)` at `j`. -/
@[simp, norm_cast]
theorem Pi.intCast_single_apply {ι R : Type*} [DecidableEq ι] [AddGroupWithOne R]
    (i : ι) (n : ℤ) (j : ι) :
    ((Pi.single i n : ι → ℤ) j : R) = (Pi.single i (n : R) : ι → R) j :=
  Pi.apply_single (fun _ ↦ Int.cast (R := R)) (fun _ ↦ Int.cast_zero) i n j

namespace TauCeti

/-- The coordinatewise casts from `ℕ` to `ℤ` and from `ℤ` to `R` compose to the cast from `ℕ` to
`R`. -/
theorem intCast_compLeft_natCast_compLeft {ι R : Type*} [AddGroupWithOne R] (α : ι → ℕ) :
    (Int.castAddHom R).compLeft ι ((Nat.castAddMonoidHom ℤ).compLeft ι α) =
      fun i => (α i : R) := by
  ext
  simp

end TauCeti
