/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.FiniteAbelian.HallNumber.Basic

/-!
# Associativity of Hall numbers

A chain `K ≤ L ≤ G` with prescribed successive factors can be counted starting at either end.
Fixing `K` gives a Hall number in `G ⧸ K`, while fixing `L` gives one in `L`. The resulting
identity `TauCeti.hallNumber_assoc` is independent of the classification of finite abelian groups.

For finite abelian `p`-groups, sorting by the partition class of the intermediate group gives
`TauCeti.hallCoeff_assoc`, the structure constant identity for the Hall product.

## References

* O. Schiffmann, *Lectures on Hall algebras*, arXiv:math/0611617, Proposition 1.1 (Ringel)
  and its proof by counting filtrations.
-/

public section

namespace TauCeti

section Chains

variable {G : Type*} [AddCommGroup G] (A B C : Type*) [AddGroup A] [AddGroup B] [AddGroup C]

/-- The Hall number in a quotient counts overgroups of the kernel with the prescribed
intermediate and top quotients. -/
theorem hallNumber_quotient (K : AddSubgroup G) :
    hallNumber (G ⧸ K) A B = Nat.card {L : AddSubgroup G // K ≤ L ∧
      Nonempty ((G ⧸ L) ≃+ A) ∧ Nonempty ((L ⧸ K.addSubgroupOf L) ≃+ B)} := by
  rw [hallNumber_def]
  symm
  refine Nat.card_congr <| (Equiv.subtypeSubtypeEquivSubtypeInter (K ≤ ·)
    (fun L ↦ Nonempty ((G ⧸ L) ≃+ A) ∧ Nonempty ((L ⧸ K.addSubgroupOf L) ≃+ B))).symm.trans
      ((QuotientAddGroup.comapMk'OrderIso K).symm.toEquiv.subtypeEquiv fun L ↦ ?_)
  -- The inverse correspondence sends L to its image under the quotient map.
  let e := QuotientAddGroup.quotientQuotientEquivQuotient K L.val L.property
  let f := QuotientAddGroup.liftEquiv (K.addSubgroupOf L.val)
    ((QuotientAddGroup.mk' K).addSubgroupMap_surjective L.val)
    (by rw [AddSubgroup.ker_addSubgroupMap, QuotientAddGroup.ker_mk'])
  exact and_congr (Nonempty.congr e.trans e.symm.trans) (Nonempty.congr f.symm.trans f.trans)

/-- The Hall number in a subgroup counts subgroups of the ambient group lying below it,
with the prescribed type and relative quotient. -/
theorem hallNumber_addSubgroup (L : AddSubgroup G) :
    hallNumber L B C = Nat.card {K : AddSubgroup G // K ≤ L ∧
      Nonempty ((L ⧸ K.addSubgroupOf L) ≃+ B) ∧ Nonempty (K ≃+ C)} := by
  rw [hallNumber_def]
  symm
  refine Nat.card_congr <| (Equiv.subtypeSubtypeEquivSubtypeInter (· ≤ L)
    (fun K ↦ Nonempty ((L ⧸ K.addSubgroupOf L) ≃+ B) ∧ Nonempty (K ≃+ C))).symm.trans
      ((AddSubgroup.MapSubtype.orderIso L).symm.toEquiv.subtypeEquiv fun K ↦ ?_)
  let e := AddSubgroup.addSubgroupOfEquivOfLe K.property
  exact and_congr Iff.rfl (Nonempty.congr e.trans e.symm.trans)

variable (G)

open Classical in
/-- Count chains `K ≤ L ≤ G` with successive factors `G/L ≃+ A`, `L/K ≃+ B` and `K ≃+ C`
by fixing the lower or the upper subgroup first. -/
theorem hallNumber_assoc [Fintype (AddSubgroup G)] :
    (∑ K : AddSubgroup G, if Nonempty (K ≃+ C) then hallNumber (G ⧸ K) A B else 0) =
      ∑ L : AddSubgroup G, if Nonempty ((G ⧸ L) ≃+ A) then hallNumber L B C else 0 := by
  simp only [hallNumber_quotient, hallNumber_addSubgroup, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun L _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
  simp only [← ite_and, and_assoc, and_left_comm, and_comm]

end Chains

/-- A nonzero Hall number forces the ambient order to be the product of the orders of
the two factors. -/
theorem card_eq_mul_of_hallNumber_ne_zero {G A B : Type*} [AddCommGroup G] [AddGroup A]
    [AddGroup B] (h : hallNumber G A B ≠ 0) : Nat.card G = Nat.card A * Nat.card B := by
  rw [hallNumber_def] at h
  obtain ⟨H, ⟨e⟩, ⟨f⟩⟩ := (Nat.card_ne_zero.mp h).1
  rw [H.card_eq_card_quotient_mul_card_addSubgroup, Nat.card_congr e.toEquiv,
    Nat.card_congr f.toEquiv]

open FinAbPGroupClass

open Classical in
/-- Expand a Hall number in the ambient group by partition class. Only the class of `G`
can contribute. Both sides vanish unless `G` has order `p ^ (mu.1 + nu.1)`. -/
theorem sum_ite_hallCoeff_eq_hallNumber {p : ℕ} (hp : p.Prime) (G : Type*) [AddCommGroup G]
    (mu nu : FinAbPGroupClass) :
    (∑ β : Nat.Partition (mu.1 + nu.1),
      if Nonempty (G ≃+ toGroup p ⟨_, β⟩) then hallCoeff p ⟨_, β⟩ mu nu else 0) =
        hallNumber G (mu.toGroup p) (nu.toGroup p) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hG : Nat.card G = p ^ (mu.1 + nu.1)
  · have : Finite G := Nat.finite_of_card_ne_zero (hG ▸ pow_ne_zero _ hp.ne_zero)
    obtain ⟨⟨n, β⟩, ⟨e⟩⟩ := exists_nonempty_addEquiv_toGroup hp G
      (IsAddPGroup.iff_card.mpr ⟨_, hG⟩)
    have hn : n = mu.1 + nu.1 := Nat.pow_right_injective hp.one_lt <|
      (card_toGroup p ⟨n, β⟩).symm.trans ((Nat.card_congr e.toEquiv).symm.trans hG)
    subst n
    rw [Finset.sum_eq_single_of_mem β (Finset.mem_univ _), ite_eq_left ⟨e⟩, hallCoeff_def]
    · exact hallNumber_congr e.symm (AddEquiv.refl _) (AddEquiv.refl _)
    intro γ _ hγ
    refine ite_eq_right fun ⟨f⟩ ↦ hγ ?_
    have h := (nonempty_addEquiv_toGroup_iff hp.one_lt).mp ⟨f.symm.trans e⟩
    simpa using h
  · have hzero : hallNumber G (mu.toGroup p) (nu.toGroup p) = 0 := by
      by_contra h
      apply hG
      simpa only [card_toGroup, pow_add] using card_eq_mul_of_hallNumber_ne_zero h
    rw [hzero]
    refine Finset.sum_eq_zero fun β _ ↦ ite_eq_right fun ⟨e⟩ ↦ hG ?_
    exact (Nat.card_congr e.toEquiv).trans (card_toGroup p ⟨_, β⟩)

/-- **Associativity of Hall numbers.** The two ways to multiply three basis elements
of the Hall algebra give the same coefficient at every partition class. -/
theorem hallCoeff_assoc {p : ℕ} (hp : p.Prime) (lam mu nu rho : FinAbPGroupClass) :
    ∑ β : Nat.Partition (mu.1 + nu.1),
        hallCoeff p ⟨_, β⟩ mu nu * hallCoeff p lam ⟨_, β⟩ rho =
      ∑ γ : Nat.Partition (nu.1 + rho.1),
        hallCoeff p lam mu ⟨_, γ⟩ * hallCoeff p ⟨_, γ⟩ nu rho := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  let _ := Fintype.ofFinite (AddSubgroup (lam.toGroup p))
  -- Expand only the counts in the outer group, then sum over the intermediate class.
  simp only [hallCoeff_def p lam, hallNumber_def (lam.toGroup p), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Eq.trans ?_ ((hallNumber_assoc (lam.toGroup p) (mu.toGroup p) (nu.toGroup p)
    (rho.toGroup p)).trans ?_)
  · refine Finset.sum_congr rfl fun K _ ↦ ?_
    by_cases h : Nonempty (K ≃+ rho.toGroup p)
    · simpa only [h, and_true, ite_true, mul_ite, mul_one, mul_zero] using
        sum_ite_hallCoeff_eq_hallNumber hp (lam.toGroup p ⧸ K) mu nu
    · simp [h]
  · refine Finset.sum_congr rfl fun L _ ↦ ?_
    by_cases h : Nonempty ((lam.toGroup p ⧸ L) ≃+ mu.toGroup p)
    · simpa only [h, true_and, ite_true, ite_mul, one_mul, zero_mul] using
        (sum_ite_hallCoeff_eq_hallNumber hp L nu rho).symm
    · simp [h]

end TauCeti
