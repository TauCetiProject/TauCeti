/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.Induction
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Basic

/-!
# Cyclicity from the elements of prime order

A finite commutative group is cyclic as soon as, for every prime `p`, at most `p` of its elements
satisfy `a ^ p = 1`, that is, it has at most one subgroup of order `p`
(`TauCeti.isCyclic_of_card_ker_powMonoidHom_le`). Mathlib's `isCyclic_of_card_pow_eq_one_le`
asks for the bound `#{a | a ^ n = 1} ≤ n` at every `n`; for commutative groups the prime exponents
suffice, because the number of solutions of `a ^ (m * n) = 1` is at most the product of the
numbers of solutions of `a ^ m = 1` and of `a ^ n = 1` (`TauCeti.card_ker_powMonoidHom_mul_le`).

For a finite commutative `p`-group only the prime `p` matters
(`IsPGroup.isCyclic_of_card_ker_powMonoidHom_le`). At `p = 2` the condition reads: there is at
most one involution. So a finite commutative `2`-group with at most one involution is cyclic
(`IsPGroup.isCyclic_of_subsingleton_orderOf_eq_two`), and in a group with at most one involution
every finite commutative `2`-subgroup is cyclic
(`IsPGroup.isCyclic_subgroup_of_subsingleton_orderOf_eq_two`). This is the step that reduces a
`2`-group with a unique involution to the classification of `2`-groups all of whose abelian
subgroups are cyclic: such a group is cyclic or generalized quaternion.

Commutativity is needed: the quaternion group of order eight has a unique involution and is not
cyclic. So is the restriction to `2`-groups in the last two statements: the group `C₃ × C₃` has
no involution and is not cyclic.

Conversely a cyclic group has at most one involution, so the product of two of its elements of
square one is trivial exactly when both or neither are trivial
(`IsCyclic.mul_eq_one_iff_of_sq_eq_one`), and a finite product of such elements is trivial exactly
when an even number of the factors are nontrivial
(`IsCyclic.prod_eq_one_iff_even_card_filter_ne_one`).

## References

* D. Gorenstein, *Finite Groups*, Chapter 5, Theorem 4.10 (a `p`-group with a unique subgroup of
  order `p` is cyclic or generalized quaternion).
-/

public section

namespace TauCeti

variable {α : Type*} [CommGroup α]

/-- In a finite commutative group, the number of solutions of `a ^ (m * n) = 1` is at most the
product of the numbers of solutions of `a ^ m = 1` and of `a ^ n = 1`: the `m`-th power map sends
the first set into the third, with fibres of the size of the second. -/
theorem card_ker_powMonoidHom_mul_le [Finite α] (m n : ℕ) :
    Nat.card (powMonoidHom (m * n) : α →* α).ker ≤
      Nat.card (powMonoidHom m : α →* α).ker * Nat.card (powMonoidHom n : α →* α).ker := by
  set K := (powMonoidHom (m * n) : α →* α).ker
  let f : K →* α := (powMonoidHom m).comp K.subtype
  have hker : Nat.card f.ker ≤ Nat.card (powMonoidHom m : α →* α).ker := by
    rw [← Subgroup.card_map_of_injective K.subtype_injective]
    refine Subgroup.card_le_of_le ?_
    rintro _ ⟨x, hx, rfl⟩
    simpa [f] using hx
  have hrange : Nat.card f.range ≤ Nat.card (powMonoidHom n : α →* α).ker := by
    refine Subgroup.card_le_of_le ?_
    rintro _ ⟨x, rfl⟩
    simpa [f, ← pow_mul] using MonoidHom.mem_ker.mp x.property
  calc Nat.card K = Nat.card f.ker * Nat.card f.range := (Subgroup.card_ker_mul_card_range f).symm
    _ ≤ _ := Nat.mul_le_mul hker hrange

/-- **A finite commutative group with at most `p` solutions of `a ^ p = 1` for every prime `p` is
cyclic.** Equivalently, it has at most one subgroup of order `p` for every prime `p`. -/
theorem isCyclic_of_card_ker_powMonoidHom_le [Finite α]
    (h : ∀ p : ℕ, p.Prime → Nat.card (powMonoidHom p : α →* α).ker ≤ p) : IsCyclic α := by
  classical
  have := Fintype.ofFinite α
  -- The bound at every positive exponent follows from the prime case by multiplicativity.
  have key : ∀ n : ℕ, 0 < n → Nat.card (powMonoidHom n : α →* α).ker ≤ n := by
    intro n
    induction n using Nat.recOnMul with
    | zero => exact fun h ↦ absurd h (lt_irrefl 0)
    | one =>
      intro _
      rw [Subgroup.card_le_one_iff_eq_bot, eq_bot_iff]
      intro x hx
      simpa using hx
    | prime p hp => exact fun _ ↦ h p hp
    | mul a b ha hb =>
      intro hab
      exact (card_ker_powMonoidHom_mul_le a b).trans
        (Nat.mul_le_mul (ha (Nat.pos_of_mul_pos_right hab)) (hb (Nat.pos_of_mul_pos_left hab)))
  refine isCyclic_of_card_pow_eq_one_le fun n hn ↦ ?_
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ MonoidHom.mem_ker.symm)).trans_le
    (key n hn)

end TauCeti

namespace IsCyclic

/-- A cyclic group has at most one element of order two, so the product of two elements of square
one is trivial exactly when both or neither are trivial. -/
theorem mul_eq_one_iff_of_sq_eq_one {G : Type*} [Group G] [IsCyclic G] {g h : G}
    (hg : g ^ 2 = 1) (hh : h ^ 2 = 1) : g * h = 1 ↔ (g = 1 ↔ h = 1) := by
  classical
  rcases finite_or_infinite G with _ | _
  swap
  · -- An infinite cyclic group is torsion-free.
    simp [(pow_eq_one_iff_left two_ne_zero).mp hg, (pow_eq_one_iff_left two_ne_zero).mp hh]
  have := Fintype.ofFinite G
  refine ⟨fun hgh ↦ by rw [eq_inv_of_mul_eq_one_left hgh, inv_eq_one], fun hiff ↦ ?_⟩
  by_cases hg1 : g = 1
  · rw [hg1, hiff.mp hg1, one_mul]
  have hh1 := hiff.not.mp hg1
  suffices g = h by rw [this, ← sq, hh]
  by_contra hne
  have hcard := IsCyclic.card_pow_eq_one_le (α := G) two_pos
  have hsub : ({1, g, h} : Finset G) ⊆ Finset.univ.filter fun a ↦ a ^ 2 = 1 := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hg, hh]
  have h3 : ({1, g, h} : Finset G).card = 3 := Finset.card_eq_three.mpr
    ⟨1, g, h, Ne.symm hg1, Ne.symm hh1, hne, rfl⟩
  have := Finset.card_le_card hsub
  omega

/-- In a cyclic group, a finite product of elements of square one is trivial exactly when an even
number of the factors are nontrivial. -/
theorem prod_eq_one_iff_even_card_filter_ne_one {G ι : Type*} [CommGroup G] [IsCyclic G]
    [DecidableEq G] {s : Finset ι} {f : ι → G} (hf : ∀ i ∈ s, f i ^ 2 = 1) :
    ∏ i ∈ s, f i = 1 ↔ Even (s.filter fun i ↦ f i ≠ 1).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hs : ∀ j ∈ s, f j ^ 2 = 1 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, mul_eq_one_iff_of_sq_eq_one (hf i (Finset.mem_insert_self i s))
      (by rw [← Finset.prod_pow, Finset.prod_eq_one hs]), ih hs, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp [hi]), Nat.even_add_one]
      exact iff_of_eq (by simp [h])
    · simp [not_not.mp h]

end IsCyclic

namespace IsPGroup

open TauCeti

variable {α : Type*} [CommGroup α] [Finite α]

/-- **A finite commutative `p`-group with at most `p` solutions of `a ^ p = 1` is cyclic.**
Equivalently, a finite commutative `p`-group with at most one subgroup of order `p` is cyclic. -/
theorem isCyclic_of_card_ker_powMonoidHom_le {p : ℕ} [Fact p.Prime] (hα : IsPGroup p α)
    (h : Nat.card (powMonoidHom p : α →* α).ker ≤ p) : IsCyclic α := by
  refine TauCeti.isCyclic_of_card_ker_powMonoidHom_le fun q hq ↦ ?_
  rcases eq_or_ne q p with rfl | hqp
  · exact h
  -- For a prime `q ≠ p` the `q`-th power map of a `p`-group is injective.
  refine ((Subgroup.card_le_one_iff_eq_bot _).mpr ?_).trans hq.one_le
  have hinj := (hα.powEquiv ((Nat.coprime_primes Fact.out hq).mpr hqp.symm)).injective
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  exact hinj (by simpa [powEquiv_apply] using hx)

/-- **A finite commutative `2`-group with at most one involution is cyclic.** -/
theorem isCyclic_of_subsingleton_orderOf_eq_two (hα : IsPGroup 2 α)
    (h : {a : α | orderOf a = 2}.Subsingleton) : IsCyclic α := by
  refine hα.isCyclic_of_card_ker_powMonoidHom_le ?_
  -- Every solution of `a ^ 2 = 1` is `1` or an involution.
  have hsub : ((powMonoidHom 2 : α →* α).ker : Set α) ⊆ insert 1 {a : α | orderOf a = 2} := by
    intro a ha
    by_cases ha1 : a = 1
    · exact Or.inl ha1
    · exact Or.inr (orderOf_eq_prime (by simpa using ha) ha1)
  rw [← SetLike.coe_sort_coe, Nat.card_coe_set_eq]
  calc ((powMonoidHom 2 : α →* α).ker : Set α).ncard ≤ (insert 1 {a : α | orderOf a = 2}).ncard :=
        Set.ncard_le_ncard hsub
    _ ≤ {a : α | orderOf a = 2}.ncard + 1 := Set.ncard_insert_le _ _
    _ ≤ 2 := by
        have := (Set.ncard_le_one_iff_subsingleton (s := {a : α | orderOf a = 2})).mpr h
        omega

open scoped IsMulCommutative in
/-- **In a group with at most one involution, every finite commutative `2`-subgroup is cyclic.** -/
theorem isCyclic_subgroup_of_subsingleton_orderOf_eq_two {G : Type*} [Group G]
    {A : Subgroup G} [IsMulCommutative A] [Finite A] (hA : IsPGroup 2 A)
    (h : {g : G | orderOf g = 2}.Subsingleton) : IsCyclic A := by
  refine hA.isCyclic_of_subsingleton_orderOf_eq_two fun a ha b hb ↦ Subtype.ext ?_
  exact h (by simpa [Set.mem_ofPred_eq, Subgroup.orderOf_coe] using ha)
    (by simpa [Set.mem_ofPred_eq, Subgroup.orderOf_coe] using hb)

end IsPGroup
