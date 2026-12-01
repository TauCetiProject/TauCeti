/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.RepresentationTheory.CharacterTable.Solvable
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Order and solvability checks for Burnside's theorem

The alternating group `A₄` and `DihedralGroup 6` both have order `12 = 2² * 3`, so Burnside's
theorem proves their solvability. The nonsolvable group `A₅` has order `60 = 2² * 3 * 5`, showing
that the bound of two distinct prime factors is sharp.
-/

public section

namespace TauCeti

example : Group.IsSolvable (alternatingGroup (Fin 4)) := by
  apply isSolvable_of_card_primeFactors_le_two
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  have horder : Nat.factorial 4 / 2 = 2 ^ 2 * 3 := by decide
  rw [horder, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Nat.prime_three.primeFactors]
  simp

example : Group.IsSolvable (DihedralGroup 6) := by
  exact isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two Nat.prime_three
    (a := 2) (b := 1) (DihedralGroup.nat_card.trans rfl)

example : (Nat.card (alternatingGroup (Fin 5))).primeFactors.card = 3 := by
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]
  have horder : Nat.factorial 5 / 2 = 2 ^ 2 * 3 * 5 := by decide
  rw [horder, Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_mul (by decide) (by decide),
    Nat.primeFactors_prime_pow (by decide) Nat.prime_two, Nat.prime_three.primeFactors,
    Nat.prime_five.primeFactors]
  decide

example : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  have hsimple : IsSimpleGroup (alternatingGroup (Fin 5)) :=
    alternatingGroup.isSimpleGroup (by simp)
  intro h
  have : IsMulCommutative (alternatingGroup (Fin 5)) :=
    isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
  have hprime := Group.is_simple_iff_prime_card.mp hsimple
  rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin] at hprime
  exact (by decide : ¬ Nat.Prime 60) hprime

end TauCeti
