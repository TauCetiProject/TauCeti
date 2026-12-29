/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.RationalGroup
import TauCeti.GroupTheory.Perm.FinThree.Alternating
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
import TauCeti.RepresentationTheory.Symmetric.Four.Alternating

/-!
# Rational groups: examples

Checks for `TauCeti.IsRationalGroup`:

* the symmetric groups `S₃` and `S₄` are rational (`Equiv.Perm.isRationalGroup`), and so is the
  trivial group;
* the quaternion group `Q₈` is rational: its elements have order dividing `4`, and each is
  conjugate to its inverse;
* the cyclic group `C₃` is not rational, since `g` and `g²` are distinct and conjugacy is equality
  in a commutative group, while `C₂` is rational;
* the alternating group `A₃ ≅ C₃` is not rational although `S₃` is, so the class is not closed
  under subgroups;
* the alternating group `A₄` is not rational: the homomorphism `A₄ → C₃` with kernel the Klein
  four-group separates the three-cycle `(0 1 2)` from its inverse, which is also its square.

The cyclic groups are written multiplicatively, as `Multiplicative (ZMod n)`.
-/

public section

namespace TauCeti.RationalGroupExamples

open Equiv

/-- The trivial group is rational. -/
example : IsRationalGroup PUnit :=
  isRationalGroup_iff.mpr fun _ _ _ ↦ isConj_iff_eq.mpr (Subsingleton.elim _ _)

/-- The symmetric groups `S₃` and `S₄` are rational. -/
example : IsRationalGroup (Perm (Fin 3)) ∧ IsRationalGroup (Perm (Fin 4)) :=
  ⟨Perm.isRationalGroup, Perm.isRationalGroup⟩

/-- The quaternion group of order eight is rational. -/
example : IsRationalGroup (QuaternionGroup 2) := by
  rw [isRationalGroup_iff_forall_isConj_inv fun x ↦
    Or.inl (exponent_quaternionGroup_two ▸ Monoid.order_dvd_exponent x)]
  decide

/-- The cyclic group of order three is not rational: its generator does not square to `1`. -/
theorem not_isRationalGroup_zmod_three : ¬IsRationalGroup (Multiplicative (ZMod 3)) := by
  rw [isRationalGroup_iff_forall_isOfFinOrder_sq_eq_one]
  exact fun h ↦ absurd (h (.ofAdd 1) (isOfFinOrder_of_finite _)) (by decide)

/-- The cyclic group of order two is rational. -/
example : IsRationalGroup (Multiplicative (ZMod 2)) := by
  rw [isRationalGroup_iff_forall_isOfFinOrder_sq_eq_one]
  exact fun x _ ↦ (by decide : ∀ y : Multiplicative (ZMod 2), y ^ 2 = 1) x

/-- Rationality does not pass to subgroups: `S₃` is rational, but its subgroup `A₃ ≅ C₃` is not. -/
example : IsRationalGroup (Perm (Fin 3)) ∧ ¬IsRationalGroup (alternatingGroup (Fin 3)) :=
  ⟨Perm.isRationalGroup, fun h ↦
    not_isRationalGroup_zmod_three (alternatingGroupFinThreeZModMulEquiv.isRationalGroup_iff.mpr h)⟩

/-- The alternating group `A₄` is not rational: the three-cycle `(0 1 2)` is not conjugate in `A₄`
to its inverse `(0 2 1)`, which is also its square. -/
example : ¬IsRationalGroup (alternatingGroup (Fin 4)) := by
  intro h
  have hconj := alternatingGroupFourZModThreeHom.map_isConj
    (h.isConj_inv (isOfFinOrder_of_finite alternatingGroupFourThreeCycle))
  rw [isConj_iff_eq, map_inv, alternatingGroupFourZModThreeHom_threeCycle] at hconj
  exact absurd hconj (by decide)

end TauCeti.RationalGroupExamples
