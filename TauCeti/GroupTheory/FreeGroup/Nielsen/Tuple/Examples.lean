/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.FreeGroup.Nielsen.Tuple

/-!
# Representations of the free group of rank two in `S₃`

There are `36` homomorphisms `F₂ → S₃` and `11` conjugacy classes of them. Through
`TauCeti.FreeGroup.conjugacyClassEquivTuple` the classes are the pairs of permutations up to
simultaneous conjugation, and Burnside's lemma counts them: a permutation with centralizer `C`
fixes `|C|²` pairs, so the sum over `S₃` of the fixed points is `36 + 3 · 4 + 2 · 9 = 66`, and
there are `66 / 6 = 11` orbits.

For the thrice-punctured sphere, whose fundamental group is `F₂`, this is the set of `11` classes
on which the mapping class group acts, lifted to the `36` points of the representation variety.

## Main results

* `TauCeti.FreeGroup.card_monoidHom_freeGroup_fin_two_perm_fin_three`: `|Hom(F₂, S₃)| = 36`.
* `TauCeti.FreeGroup.card_conjugacyClass_freeGroup_fin_two_perm_fin_three`: `|Rep(F₂, S₃)| = 11`.
-/

public section

namespace TauCeti.FreeGroup

/-- There are `36` homomorphisms from the free group of rank two to `S₃`: one for each pair of
permutations. -/
theorem card_monoidHom_freeGroup_fin_two_perm_fin_three :
    Nat.card (_root_.FreeGroup (Fin 2) →* Equiv.Perm (Fin 3)) = 36 := by
  simp [_root_.FreeGroup.natCard_monoidHom, Fintype.card_perm, Nat.factorial]

/-- **Burnside's count** for pairs in `S₃`: the numbers of pairs fixed by simultaneous
conjugation by the elements of `S₃` sum to `66`. -/
private theorem sum_card_fixedBy_pair_perm_fin_three :
    ∑ k : ConjAct (Equiv.Perm (Fin 3)),
      Nat.card (MulAction.fixedBy (Fin 2 → Equiv.Perm (Fin 3)) k) = 66 := by
  simp only [Nat.card_eq_fintype_card]
  decide

/-- There are `11` conjugacy classes of homomorphisms from the free group of rank two to `S₃`. -/
theorem card_conjugacyClass_freeGroup_fin_two_perm_fin_three :
    Nat.card (MonoidHom.ConjugacyClass (_root_.FreeGroup (Fin 2)) (Equiv.Perm (Fin 3))) = 11 := by
  classical
  rw [Nat.card_congr (conjugacyClassEquivTuple (Fin 2) (Equiv.Perm (Fin 3)))]
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (ConjAct (Equiv.Perm (Fin 3))) (Fin 2 → Equiv.Perm (Fin 3))
  simp only [Fintype.card_eq_nat_card, sum_card_fixedBy_pair_perm_fin_three] at h
  rw [Nat.card_eq_fintype_card (α := ConjAct _), ConjAct.card, Fintype.card_perm,
    Fintype.card_fin, Nat.factorial_succ, Nat.factorial_two] at h
  -- Burnside's lemma counts `Quotient (orbitRel _ _)`, which `orbitRel.Quotient` abbreviates.
  unfold MulAction.orbitRel.Quotient
  omega

end TauCeti.FreeGroup
