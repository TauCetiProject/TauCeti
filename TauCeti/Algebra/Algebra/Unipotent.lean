/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Unipotence of conjugation

Conjugation transfers unipotence from a unit to a linear operator on the algebra.
This lets one apply results on unipotent linear operators to subspaces that move
under conjugation, such as the Lie algebras of conjugate subgroups.
-/

public section

namespace Units

variable {A : Type*} (R : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The linear action of units by conjugation on an algebra. -/
def conjLinear : Aˣ →* Module.End R A :=
  (DistribMulAction.toModuleEnd (S := ConjAct Aˣ) R A).comp ConjAct.toConjAct.toMonoidHom

@[simp] theorem conjLinear_apply (a : Aˣ) (v : A) : conjLinear R a v = a.val * v * a.inv := (rfl)

/-- Conjugation by a unipotent unit acts unipotently on the algebra. -/
theorem isNilpotent_conjLinear_sub_one {A : Type*} [Ring A] [Algebra R A] {a : Aˣ}
    (ha : IsNilpotent (a.val - 1)) :
    IsNilpotent (conjLinear R a - 1) := by
  let N := a.val - 1
  have h := LinearMap.commute_mulLeft_right (R := R) N N
  have hn := h.isNilpotent_sub ((LinearMap.isNilpotent_mulLeft_iff R N).mpr ha)
    ((LinearMap.isNilpotent_mulRight_iff R N).mpr ha)
  have he : conjLinear R a - 1 =
      LinearMap.mulRight R a.inv * (LinearMap.mulLeft R N - LinearMap.mulRight R N) := by
    ext v
    simp [N, sub_mul, mul_sub, mul_assoc]
  rw [he]
  apply Commute.isNilpotent_mul_left _ hn
  ext v
  simp [N, mul_sub, sub_mul, mul_assoc]

/-- The linear conjugation map acts by conjugation by the unit. -/
theorem coe_conjLinear_eq_smul (a : Aˣ) :
    ⇑(conjLinear R a) = fun v ↦ ConjAct.toConjAct a • v :=
  funext fun v ↦ (conjLinear_apply R a v).trans
    (ConjAct.units_smul_def (ConjAct.toConjAct a) v).symm

end Units
