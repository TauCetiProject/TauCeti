/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Supersolvable.Huppert
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Examples of supersolvable groups

The trivial group, the symmetric group on three letters, the dihedral group of order eight and the
quaternion group of order eight are supersolvable. The alternating group on four letters is not,
although it is an extension of a cyclic group of order three by the Klein four-group and both of
these are supersolvable. So supersolvable groups are not closed under extensions, and a finite
solvable group need not be supersolvable. By Huppert's criterion the alternating group on four
letters has a maximal subgroup whose index is not prime.
-/

public section

namespace TauCeti

open Equiv

/-- The trivial group is supersolvable. -/
example : IsSupersolvable PUnit := inferInstance

/-- The symmetric group on three letters is supersolvable: the alternating group is a cyclic normal
subgroup of order three and index two. -/
example : IsSupersolvable (Perm (Fin 3)) := by
  have h3 : Nat.card (alternatingGroup (Fin 3)) = 3 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have h2 : Nat.card (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) = 2 := by
    rw [← Subgroup.index_eq_card]; exact alternatingGroup.index_eq_two
  have : IsCyclic (alternatingGroup (Fin 3)) :=
    isCyclic_of_prime_card (hp := ⟨Nat.prime_three⟩) h3
  have : IsCyclic (Perm (Fin 3) ⧸ alternatingGroup (Fin 3)) :=
    isCyclic_of_prime_card (hp := ⟨Nat.prime_two⟩) h2
  exact .of_isCyclic_normal (alternatingGroup (Fin 3))

/-- The dihedral group of order eight is supersolvable, being a finite `2`-group. -/
example : IsSupersolvable (DihedralGroup 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent (DihedralGroup 4) :=
    (IsPGroup.of_card (p := 2) (n := 3) (by rw [DihedralGroup.nat_card]; norm_num)).isNilpotent
  infer_instance

/-- The quaternion group of order eight is supersolvable, being a finite `2`-group. -/
example : IsSupersolvable (QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent (QuaternionGroup 2) :=
    (IsPGroup.of_card (p := 2) (n := 3)
      (by simp [Nat.card_eq_fintype_card, QuaternionGroup.card])).isNilpotent
  infer_instance

/-- The alternating group on four letters is not supersolvable: it has no nontrivial cyclic normal
subgroup. -/
theorem not_isSupersolvable_alternatingGroup_fin_four :
    ¬ IsSupersolvable (alternatingGroup (Fin 4)) := by
  intro h
  obtain ⟨C, -, hCn, hC, hCbot⟩ := IsSupersolvable.exists_isCyclic_normal_le
    (G := alternatingGroup (Fin 4)) (N := ⊤) top_ne_bot
  obtain ⟨c, rfl⟩ := C.isCyclic_iff_exists_zpowers_eq.mp hC
  have key : ∀ c : alternatingGroup (Fin 4), c ≠ 1 →
      ∃ g, ∀ k < 6, c ^ 6 = 1 ∧ g * c * g⁻¹ ≠ c ^ k := by
    decide +kernel
  obtain ⟨g, hg⟩ := key c (Subgroup.zpowers_ne_bot.mp hCbot)
  obtain ⟨k, hk⟩ := Submonoid.mem_powers_iff _ _ |>.mp (mem_powers_iff_mem_zpowers.mpr
    (hCn.conj_mem c (Subgroup.mem_zpowers c) g))
  refine (hg (k % 6) (Nat.mod_lt _ (by simp))).2 (hk.symm.trans ?_)
  exact pow_eq_pow_mod k (hg 0 (by simp)).1

/-- Supersolvable groups are not closed under extensions: the alternating group on four letters has
the Klein four-group as a supersolvable normal subgroup, with cyclic quotient of order three, yet it
is not supersolvable. -/
theorem exists_normal_isSupersolvable_quotient_and_not_isSupersolvable_alternatingGroup_fin_four :
    ∃ N : Subgroup (alternatingGroup (Fin 4)), ∃ _ : N.Normal, IsSupersolvable N ∧
      IsSupersolvable (alternatingGroup (Fin 4) ⧸ N) ∧
        ¬ IsSupersolvable (alternatingGroup (Fin 4)) := by
  have h4 : Nat.card (Fin 4) = 4 := Nat.card_fin 4
  let V := alternatingGroup.kleinFour (Fin 4)
  have hVn : V.Normal := alternatingGroup.normal_kleinFour h4
  have hV : Nat.card V = 4 := alternatingGroup.kleinFour_card_of_card_eq_four h4
  have hA : Nat.card (alternatingGroup (Fin 4)) = 12 := by
    rw [nat_card_alternatingGroup]; simp [Nat.factorial]
  have hq : Nat.card (alternatingGroup (Fin 4) ⧸ V) = 3 := by
    have := V.card_eq_card_quotient_mul_card_subgroup
    lia
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Group.IsNilpotent V := (IsPGroup.of_card (p := 2) (n := 2) hV).isNilpotent
  have : IsCyclic (alternatingGroup (Fin 4) ⧸ V) :=
    isCyclic_of_prime_card (hp := ⟨Nat.prime_three⟩) hq
  exact ⟨V, hVn, inferInstance, inferInstance, not_isSupersolvable_alternatingGroup_fin_four⟩

/-- By Huppert's criterion, the alternating group on four letters has a maximal subgroup whose index
is not prime. -/
example : ∃ M : Subgroup (alternatingGroup (Fin 4)), IsCoatom M ∧ ¬ M.index.Prime := by
  simpa [isSupersolvable_iff_forall_isCoatom_index_prime] using
    not_isSupersolvable_alternatingGroup_fin_four

end TauCeti
