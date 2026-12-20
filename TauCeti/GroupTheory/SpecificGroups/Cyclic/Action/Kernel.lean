/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.Action.Character

/-!
# The kernel of an action on a cyclic group

Let a group `G` act by additive automorphisms on a cyclic group `A`. The action factors through
the automorphism group of `A`, the units of `ZMod (Nat.card A)`, by the character
`TauCeti.cyclicActionCharacter`, whose kernel is that of the action. Consequently the
kernel of the action has index dividing `φ (Nat.card A)` (`index_ker_toPermHom_dvd_totient`) and
the quotient of `G` by it is commutative (`isMulCommutative_quotient_ker_toPermHom`).

For the roots of unity `μₙ` of a field this says that adjoining `μₙ` to a field is an abelian
extension of degree dividing `φ n`, the input used to make a finite Galois layer contain `μₙ`
without changing the primes dividing its degree, beyond those dividing `φ n`.
-/

public section

namespace TauCeti

variable (G : Type*) [Group G] (A : Type*) [AddGroup A] [DistribMulAction G A] [IsAddCyclic A]

/-- **The kernel of an action on a cyclic group has index dividing `φ (Nat.card A)`**: the action
factors through the automorphism group of `A`, which has `φ (Nat.card A)` elements when `A` is
finite. For an infinite cyclic `A` the divisibility is trivial: `Nat.card A = 0` and `φ 0 = 0`. -/
theorem index_ker_toPermHom_dvd_totient :
    (MulAction.toPermHom G A).ker.index ∣ (Nat.card A).totient := by
  rcases finite_or_infinite A with hA | hA
  · have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
    rw [← ker_cyclicActionCharacter (G := G) rfl, Subgroup.index_ker]
    refine (Subgroup.card_subgroup_dvd_card (cyclicActionCharacter (G := G) rfl).range).trans
      (dvd_of_eq ?_)
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  · simp [Nat.card_eq_zero_of_infinite]

/-- **The quotient by the kernel of an action on a cyclic group is commutative**: it embeds into
the automorphism group of `A`, the units of `ZMod (Nat.card A)`. -/
theorem isMulCommutative_quotient_ker_toPermHom :
    IsMulCommutative (G ⧸ (MulAction.toPermHom G A).ker) :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
    (ker_cyclicActionCharacter (G := G) (A := A) rfl ▸
      Group.Abelianization.commutator_le_ker (cyclicActionCharacter rfl))

end TauCeti
