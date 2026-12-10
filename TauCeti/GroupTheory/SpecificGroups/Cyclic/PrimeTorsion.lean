/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Factorization.Induction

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

/-- **In a group with at most one involution, every finite commutative `2`-subgroup is cyclic.** -/
theorem isCyclic_subgroup_of_subsingleton_orderOf_eq_two {G : Type*} [Group G]
    {A : Subgroup G} [IsMulCommutative A] [Finite A] (hA : IsPGroup 2 A)
    (h : {g : G | orderOf g = 2}.Subsingleton) : IsCyclic A := by
  let : CommGroup A := { A.toGroup with mul_comm := IsMulCommutative.is_comm.comm }
  refine hA.isCyclic_of_subsingleton_orderOf_eq_two fun a ha b hb ↦ Subtype.ext ?_
  exact h (show orderOf (a : G) = 2 by rwa [Subgroup.orderOf_coe])
    (show orderOf (b : G) = 2 by rwa [Subgroup.orderOf_coe])

end IsPGroup
