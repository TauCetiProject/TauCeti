/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Ring homomorphisms induced by conjugation

Conjugation by a unit of a semiring is an injective semiring endomorphism. Its action on units
is ordinary group conjugation, and its application to any element is multiplication on both sides.
-/

public section

namespace Units

variable {A : Type*} [Semiring A]

/-- Conjugation by a unit as an endomorphism of the underlying semiring. -/
def conjRingHom (v : Aˣ) : A →+* A :=
  MulSemiringAction.toRingHom (ConjAct Aˣ) A (ConjAct.toConjAct v)

/-- Conjugation on an element is multiplication by the unit and its inverse. -/
@[simp]
theorem conjRingHom_apply (v : Aˣ) (a : A) :
    conjRingHom v a = v * a * (v⁻¹ : Aˣ) := by
  exact ConjAct.units_smul_def (ConjAct.toConjAct v) a

/-- Conjugation is injective since it is an action of a group. -/
theorem conjRingHom_injective (v : Aˣ) : Function.Injective (conjRingHom v) := by
  intro a b hab
  apply MulAction.injective (ConjAct.toConjAct v)
  simpa only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, conjRingHom_apply] using hab

/-- The induced homomorphism on units is conjugation. -/
@[simp]
theorem map_conjRingHom (u v : Aˣ) :
    Units.map (conjRingHom v : A →* A) u = v * u * v⁻¹ :=
  Units.ext (conjRingHom_apply v (u : A))

end Units
