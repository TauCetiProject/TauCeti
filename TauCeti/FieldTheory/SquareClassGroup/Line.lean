/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Order.Setoid.Basic

/-!
# Square classes of a line

For a line `L` over a field `K`, `SquareClassLine K L` identifies nonzero vectors that differ by
a square unit. It uses `MulAction.orbitRel` for the same subgroup `Subgroup.square Kˣ` that
defines the multiplicative square-class group. The class map `SquareClassLine.mk` does not choose
a basis of the line. The construction and equality criterion also work for general actions of a
commutative monoid on a type with zero.

See Abdurrahman–Venkatesh, *Symplectic L-functions and symplectic Reidemeister torsion
(mod squares)*, arXiv:2303.13436v1, Appendix B.1.1, (B.3)–(B.4).
-/

public section

namespace TauCeti

variable (K L : Type*) [CommMonoid K] [Zero L] [MulAction K L]

/-- The orbit relation of the square units of `K`, restricted to the nonzero elements of `L`. -/
def squareClassLineRel : Setoid {x : L // x ≠ 0} :=
  Setoid.comap Subtype.val (MulAction.orbitRel (Subgroup.square Kˣ) L)

variable {L} in
/-- In `squareClassLineRel`, `x` is related to `y` exactly when a square unit sends `y` to `x`. -/
@[simp]
theorem squareClassLineRel_apply (x y : {x : L // x ≠ 0}) :
    squareClassLineRel K L x y ↔ ∃ u : Kˣ, (u ^ 2) • (y : L) = (x : L) := by
  rw [squareClassLineRel, Setoid.comap_rel, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    obtain ⟨u, rfl⟩ := (Subgroup.mem_square.mp ha).exists_sq
    exact ⟨u, by rwa [Subgroup.mk_smul] at h⟩
  · rintro ⟨u, hu⟩
    have hs : u ^ 2 ∈ Subgroup.square Kˣ := Subgroup.mem_square.mpr (IsSquare.sq u)
    exact ⟨⟨u ^ 2, hs⟩, by rwa [Subgroup.mk_smul]⟩

/-- Nonzero elements of `L` modulo multiplication by square units of `K`. -/
abbrev SquareClassLine : Type _ :=
  Quotient (squareClassLineRel K L)

variable {L}

namespace SquareClassLine

/-- The square class of a nonzero element of `L`. -/
abbrev mk (x : {x : L // x ≠ 0}) : SquareClassLine K L :=
  Quotient.mk _ x

/-- Two nonzero elements have the same square class exactly when one is obtained from the other
by the action of a square unit of `K`. -/
@[simp]
theorem mk_eq_mk_iff (x y : {x : L // x ≠ 0}) :
    mk K x = mk K y ↔
      ∃ u : Kˣ, (u ^ 2) • (y : L) = (x : L) :=
  Quotient.eq.trans (squareClassLineRel_apply K x y)

end SquareClassLine

end TauCeti
