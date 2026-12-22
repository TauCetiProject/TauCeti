/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import TauCeti.Algebra.Group.Subgroup.ZPowers
import TauCeti.GroupTheory.SpecificGroups.Quaternion.Basic
import TauCeti.GroupTheory.ZStar.Isolated

/-!
# Isolated and non-isolated involutions

The transposition `(0 1)` in `S₃` is isolated by weak closure. In contrast, the double
transposition `(0 1)(2 3)` in `S₄` is central in a Sylow `2`-subgroup but has a distinct
commuting conjugate. The same conjugacy occurs in `A₅`. We also test the dihedral
half-turn and the need for isolation in product conjugacy.
-/

open Equiv Equiv.Perm Subgroup TauCeti

-- The only involution of Q₈ is central.
example : IsIsolatedInvolution (QuaternionGroup.a 2 : QuaternionGroup 2) :=
  isIsolatedInvolution_of_mem_center (orderOf_eq_two_quaternionGroup_iff.mpr rfl)
    (quaternionGroup_a_self_mem_center 2)

open DihedralGroup in
-- In D₈ the half-turn is isolated, but a reflection commutes with the opposite reflection.
example : IsIsolatedInvolution (r 2 : DihedralGroup 4) ∧
    ¬ IsIsolatedInvolution (sr 0 : DihedralGroup 4) := by
  refine ⟨isIsolatedInvolution_of_mem_center ?_ ?_, fun h ↦ ?_⟩
  · rw [orderOf_r]
    decide
  · rw [mem_center_iff]
    decide
  · have he := h.eq_of_commute (isConj_iff.mpr ⟨r 1, rfl⟩)
      (by rw [Commute, SemiconjBy]; decide)
    exact (by decide : r 1 * sr 0 * (r 1)⁻¹ ≠ (sr 0 : DihedralGroup 4)) he

-- In S₃ the transposition generates a Sylow subgroup. Its only other element is 1.
example : IsIsolatedInvolution (swap (0 : Fin 3) 1) := by
  let t := swap (0 : Fin 3) 1
  have ht : orderOf t = 2 := IsSwap.orderOf ⟨0, 1, by decide, rfl⟩
  have hp : IsPGroup 2 (zpowers t) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, ht, pow_one])
  let S := hp.toSylow (by
    rw [index_eq_card_div, Nat.card_zpowers, ht, Nat.card_perm, Nat.card_fin]
    decide)
  apply (S.isIsolatedInvolution_iff ht (mem_zpowers t)).mpr
  intro g hg
  rcases (mem_zpowers_iff_of_orderOf_eq_two ht).mp hg with he | he
  · have hc : IsConj t 1 := isConj_iff.mpr ⟨g⁻¹, by rwa [inv_inv]⟩
    exact ((orderOf_eq_prime_iff.mp ht).2 (isConj_one_left.mp hc)).elim
  · exact he

-- The centralizer of the double transposition in S₄ has order eight. A different
-- double transposition in that Sylow subgroup is conjugate to it in S₄.
example :
    let t := swap (0 : Fin 4) 1 * swap 2 3
    orderOf t = 2 ∧ (∃ S : Sylow 2 (Perm (Fin 4)), t ∈ S ∧
      (S : Subgroup (Perm (Fin 4))) ≤ centralizer {t}) ∧ ¬ IsIsolatedInvolution t := by
  intro t
  have hcard : Nat.card (centralizer {t}) = 8 := by
    rw [nat_card_centralizer, cycleType_swap_mul_swap_of_nodup (by decide :
      [(0 : Fin 4), 1, 2, 3].Nodup), Fintype.card_fin]
    decide
  let S : Sylow 2 (Perm (Fin 4)) := (IsPGroup.of_card (n := 3) hcard).toSylow (by
    rw [index_eq_card_div, hcard, Nat.card_perm, Nat.card_fin]
    decide)
  refine ⟨orderOf_eq_prime (by decide) (by decide),
    ⟨S, mem_centralizer_singleton_iff.mpr (.refl t), le_rfl⟩, fun h ↦ ?_⟩
  have he := h.eq_of_commute (isConj_iff.mpr ⟨swap 1 2, rfl⟩)
    (by rw [Commute, SemiconjBy]; decide)
  exact (by decide : swap 1 2 * t * (swap 1 2)⁻¹ ≠ t) he

-- In A₅ a three-cycle already supplies the conjugation.
example :
    let t : alternatingGroup (Fin 5) :=
      ⟨swap 0 1 * swap 2 3, mem_alternatingGroup.mpr (by decide)⟩
    orderOf t = 2 ∧ ¬ IsIsolatedInvolution t := by
  intro t
  let g : alternatingGroup (Fin 5) :=
    ⟨swap 1 2 * swap 2 3, mem_alternatingGroup.mpr (by decide)⟩
  refine ⟨orderOf_eq_prime (by decide) (by decide), fun h ↦ ?_⟩
  have he := h.eq_of_commute (isConj_iff.mpr ⟨g, rfl⟩)
    (by rw [Commute, SemiconjBy]; decide)
  exact (by decide : g * t * g⁻¹ ≠ t) he

-- Product conjugacy can fail for a non-isolated involution in S₄.
example :
    let t := swap (0 : Fin 4) 1
    let a := swap (2 : Fin 4) 3
    Commute a t ∧ IsConj a t ∧ ¬ IsConj (t * a) (t * t) := by
  intro t a
  refine ⟨by rw [Commute, SemiconjBy]; decide, isConj_swap (by decide) (by decide), ?_⟩
  rw [swap_mul_self, isConj_one_left]
  decide
