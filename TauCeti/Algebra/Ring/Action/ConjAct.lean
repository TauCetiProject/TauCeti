/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Ring.Action.Group
public import Mathlib.Algebra.Ring.Action.End

/-!
# Ring automorphisms induced by conjugation

Conjugation by a unit of a semiring is a semiring automorphism, and `Units.conjRingEquiv` is the
homomorphism from the units to the ring automorphisms. Its laws are `map_one`, `map_mul` and
`map_inv`. Its action on units
is ordinary group conjugation, and its application to any element is multiplication on both sides.
-/

public section

namespace Units

variable {A : Type*} [Semiring A]

/-- Conjugation by a unit, as a homomorphism from the units to the ring automorphisms. -/
def conjRingEquiv : Aˣ →* RingAut A :=
  (MulSemiringAction.toRingAut (ConjAct Aˣ) A).comp ConjAct.toConjAct.toMonoidHom

/-- Conjugation on an element is multiplication by the unit and its inverse. -/
@[simp]
theorem conjRingEquiv_apply (v : Aˣ) (a : A) :
    conjRingEquiv v a = v * a * (v⁻¹ : Aˣ) := by
  -- The automorphism is the action of `ConjAct.toConjAct v` (`MulSemiringAction.toRingAut`).
  change ConjAct.toConjAct v • a = _
  rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct]

/-- The induced homomorphism on units is conjugation. -/
@[simp]
theorem map_conjRingEquiv (u v : Aˣ) :
    Units.map ((conjRingEquiv v : A →+* A) : A →* A) u = v * u * v⁻¹ :=
  Units.ext (by simp)

end Units
