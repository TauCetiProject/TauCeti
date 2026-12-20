/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Ring.Action.Group

/-!
# Ring automorphisms induced by conjugation

Conjugation by a unit of a semiring is a semiring automorphism. Its action on units
is ordinary group conjugation, and its application to any element is multiplication on both sides.
-/

public section

namespace Units

variable {A : Type*} [Semiring A]

/-- Conjugation by a unit as an automorphism of the underlying semiring. -/
def conjRingEquiv (v : Aˣ) : RingEquiv A A :=
  MulSemiringAction.toRingEquiv (ConjAct Aˣ) A (ConjAct.toConjAct v)

/-- Conjugation on an element is multiplication by the unit and its inverse. -/
@[simp]
theorem conjRingEquiv_apply (v : Aˣ) (a : A) :
    conjRingEquiv v a = v * a * (v⁻¹ : Aˣ) := by
  rw [conjRingEquiv, MulSemiringAction.toRingEquiv_apply_apply, ConjAct.units_smul_def,
    ConjAct.ofConjAct_toConjAct]

/-- The inverse of conjugation by a unit is conjugation by its inverse. -/
@[simp]
theorem conjRingEquiv_symm (v : Aˣ) : (conjRingEquiv v).symm = conjRingEquiv v⁻¹ := by
  ext a
  apply (conjRingEquiv v).injective
  rw [RingEquiv.apply_symm_apply, conjRingEquiv_apply, conjRingEquiv_apply]
  simp [mul_assoc]

/-- The induced homomorphism on units is conjugation. -/
@[simp]
theorem map_conjRingEquiv (u v : Aˣ) :
    Units.map ((conjRingEquiv v : A →+* A) : A →* A) u = v * u * v⁻¹ :=
  Units.ext (by simp)

end Units
