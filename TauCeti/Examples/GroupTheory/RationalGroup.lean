/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.PUnit
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import TauCeti.GroupTheory.Perm.FinFour.Alternating
public import TauCeti.GroupTheory.RationalGroup
import TauCeti.GroupTheory.Perm.FinThree.Alternating
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic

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
  four-group separates the three-cycle `(0 1 2)` from its square.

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

/-- The cyclic group of order three is not rational, while the cyclic group of order two is. -/
example :
    ¬IsRationalGroup (Multiplicative (ZMod 3)) ∧ IsRationalGroup (Multiplicative (ZMod 2)) := by
  simp only [isRationalGroup_iff_forall_isOfFinOrder_sq_eq_one]
  refine ⟨fun h ↦ absurd (h (.ofAdd 1) (isOfFinOrder_of_finite _)) (by decide), ?_⟩
  exact fun x _ ↦ (by decide : ∀ y : Multiplicative (ZMod 2), y ^ 2 = 1) x

/-- Rationality does not pass to subgroups: `S₃` is rational, but its subgroup `A₃ ≅ C₃` is not. -/
example : IsRationalGroup (Perm (Fin 3)) ∧ ¬IsRationalGroup (alternatingGroup (Fin 3)) := by
  refine ⟨Perm.isRationalGroup, ?_⟩
  rw [← alternatingGroupFinThreeZModMulEquiv.isRationalGroup_iff,
    isRationalGroup_iff_forall_isOfFinOrder_sq_eq_one]
  exact fun h ↦ absurd (h (.ofAdd 1) (isOfFinOrder_of_finite _)) (by decide)

/-- The alternating group `A₄` is not rational: the three-cycle `(0 1 2)` is not conjugate in `A₄`
to its square `(0 2 1)`. -/
example : ¬IsRationalGroup (alternatingGroup (Fin 4)) := by
  intro h
  obtain ⟨c, hc_def⟩ : ∃ c : alternatingGroup (Fin 4), (c : Perm (Fin 4)) = [0, 1, 2].formPerm :=
    ⟨⟨[0, 1, 2].formPerm, by simp [List.formPerm_cons_cons, Perm.mem_alternatingGroup]⟩, rfl⟩
  have hc : orderOf c = 3 := by
    rw [← Subgroup.orderOf_coe, hc_def]
    exact orderOf_eq_prime (by decide) (by decide)
  have hconj := alternatingGroupFourZModThreeHom.map_isConj
    (h.isConj_pow c (n := 2) (by rw [hc]; decide))
  have hκ : alternatingGroupFourZModThreeHom c = .ofAdd 1 := by
    rw [alternatingGroupFourZModThreeHom_eq_iff, hc_def,
      symmetricGroupFourMatchingHom_formPerm_zero_one_two, toAdd_ofAdd, ZMod.val_one, pow_one]
  rw [isConj_iff_eq, map_pow, hκ] at hconj
  exact absurd hconj (by decide)

end TauCeti.RationalGroupExamples
