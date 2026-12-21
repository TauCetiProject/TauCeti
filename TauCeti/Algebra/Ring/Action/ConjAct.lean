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

/-- Conjugation by the identity is the identity automorphism. -/
@[simp]
theorem conjRingEquiv_one : conjRingEquiv (1 : Aˣ) = RingEquiv.refl A := by
  ext a
  simp

/-- Conjugation by a product is the composition of the two conjugations. -/
@[simp]
theorem conjRingEquiv_mul (u v : Aˣ) :
    conjRingEquiv (u * v) = (conjRingEquiv v).trans (conjRingEquiv u) := by
  ext a
  simp [mul_assoc]

/-- The inverse of conjugation by a unit is conjugation by its inverse. -/
@[simp]
theorem conjRingEquiv_symm (v : Aˣ) : (conjRingEquiv v).symm = conjRingEquiv v⁻¹ := by
  ext a
  rw [RingEquiv.symm_apply_eq]
  simp [mul_assoc]

/-- The induced homomorphism on units is conjugation. -/
@[simp]
theorem map_conjRingEquiv (u v : Aˣ) :
    Units.map ((conjRingEquiv v : A →+* A) : A →* A) u = v * u * v⁻¹ :=
  Units.ext (by simp)

end Units
