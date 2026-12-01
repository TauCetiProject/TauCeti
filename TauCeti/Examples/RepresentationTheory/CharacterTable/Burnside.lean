/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.Simproc.Factors
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Classification
import TauCeti.GroupTheory.Perm.TransitiveGroupLabel.Solvable
import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Alternating.Four
import TauCeti.RepresentationTheory.CharacterTable.Solvable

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
  simp only [natCard_alternatingGroup_four, Nat.primeFactors, Nat.primeFactorsList_ofNat]
  decide

example : Group.IsSolvable (DihedralGroup 6) := by
  exact isSolvable_of_card_eq_prime_pow_mul_prime_pow Nat.prime_two Nat.prime_three
    (a := 2) (b := 1) (DihedralGroup.nat_card.trans rfl)

example : (Nat.card (alternatingGroup (Fin 5))).primeFactors.card = 3 := by
  have horder : Nat.card (alternatingGroup (Fin 5)) = 60 := by
    simpa only [referenceSubgroup_five_three] using natCard_referenceSubgroup_five_three
  simp only [horder, Nat.primeFactors, Nat.primeFactorsList_ofNat]
  decide

example : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  rw [← referenceSubgroup_five_three]
  exact not_isSolvable_referenceSubgroup_five_three

end TauCeti
