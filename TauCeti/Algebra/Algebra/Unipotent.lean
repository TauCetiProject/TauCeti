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

If `a - 1` is nilpotent, conjugation by `a` is unipotent. Subtract the identity
from conjugation and factor out right multiplication by the inverse of `a`.
The remaining map is the difference of two commuting nilpotent endomorphisms.
-/

@[expose] public section

namespace Units

variable {A : Type*} (R : Type*) [CommSemiring R] [Semiring A] [Algebra R A]

/-- The linear action of units by conjugation on an algebra. -/
def conjLinear : Aˣ →* Module.End R A :=
  (DistribMulAction.toModuleEnd (S := ConjAct Aˣ) R A).comp ConjAct.toConjAct.toMonoidHom

theorem conjLinear_apply (a : Aˣ) (v : A) : conjLinear R a v = a.val * v * a.inv := rfl

/-- Conjugation by a unipotent unit acts unipotently on the algebra. -/
theorem isNilpotent_conjLinear {A : Type*} [Ring A] [Algebra R A] {a : Aˣ}
    (ha : IsNilpotent (a.val - 1)) :
    IsNilpotent (conjLinear R a - 1) := by
  let N := a.val - 1
  have h := LinearMap.commute_mulLeft_right (R := R) N N
  have hn := h.isNilpotent_sub ((LinearMap.isNilpotent_mulLeft_iff R N).mpr ha)
    ((LinearMap.isNilpotent_mulRight_iff R N).mpr ha)
  have he : conjLinear R a - 1 =
      LinearMap.mulRight R a.inv * (LinearMap.mulLeft R N - LinearMap.mulRight R N) := by
    ext v
    simp [conjLinear_apply, N, sub_mul, mul_sub, mul_assoc]
  rw [he]
  apply Commute.isNilpotent_mul_left _ hn
  ext v
  simp [N, mul_sub, sub_mul, mul_assoc]

end Units
