/-
Copyright (c) 2026 Alexander Antonov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Antonov
-/
module

public import TauCeti.GroupTheory.Elementary

/-!
# Elementary and hyperelementary prime products

For a finite group, these products count each qualifying prime divisor of the group order once.
The elementary product divides the hyperelementary product and equals one exactly for the
trivial group and for groups that are not elementary.
-/

public section

namespace TauCeti

variable {G : Type*} [Group G]

/-- The product of the distinct prime divisors `p` of the group order for which `G` is
`p`-elementary. -/
@[expose] noncomputable def elementaryPrimeProduct (G : Type*) [Group G] : ℕ := by
  classical
  exact ∏ p ∈ (Nat.card G).primeFactors.filter (fun p ↦ IsPElementary p G), p

/-- The product of the distinct prime divisors `p` of the group order for which `G` is
`p`-hyperelementary. -/
@[expose] noncomputable def hyperelementaryPrimeProduct (G : Type*) [Group G] : ℕ := by
  classical
  exact ∏ p ∈ (Nat.card G).primeFactors.filter (fun p ↦ IsPHyperelementary p G), p

/-- The elementary prime product divides the hyperelementary prime product. -/
theorem elementaryPrimeProduct_dvd_hyperelementaryPrimeProduct :
    elementaryPrimeProduct G ∣ hyperelementaryPrimeProduct G := by
  classical
  unfold elementaryPrimeProduct hyperelementaryPrimeProduct
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hcard, he⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hcard, he.isPHyperelementary⟩

/-- The elementary prime product of a cyclic group includes every distinct prime divisor of its
order. -/
theorem elementaryPrimeProduct_eq_prod_primeFactors [IsCyclic G] :
    elementaryPrimeProduct G = ∏ p ∈ (Nat.card G).primeFactors, p := by
  classical
  unfold elementaryPrimeProduct
  rw [Finset.filter_true_of_mem]
  intro p hp
  have : Finite G := Nat.finite_of_card_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact isPElementary_of_isCyclic p

/-- A `p`-elementary group is cyclic if `p` is prime and does not divide its order. -/
theorem IsPElementary.isCyclic_of_not_dvd_card {p : ℕ} [Fact p.Prime]
    (h : IsPElementary p G) (hp : ¬ p ∣ Nat.card G) : IsCyclic G := by
  have : Finite G := Nat.finite_of_card_ne_zero (by
    intro hcard
    exact hp (hcard ▸ dvd_zero p))
  obtain ⟨C, P, hC, -, hP, -, hCP⟩ := isPElementary_def.mp h
  have hPbot : P = ⊥ := Subgroup.card_eq_one.mp <|
    hP.card_eq_or_dvd.resolve_right fun hd ↦ hp (hd.trans (Subgroup.card_subgroup_dvd_card P))
  have hCtop : C = ⊤ := Subgroup.isComplement'_bot_right.mp (hPbot ▸ hCP)
  have : IsCyclic (⊤ : Subgroup G) := hCtop ▸ hC
  exact isCyclic_of_surjective Subgroup.topEquiv Subgroup.topEquiv.surjective

/-- The elementary prime product is one exactly when the finite group is trivial or fails to
be elementary. -/
theorem elementaryPrimeProduct_eq_one_iff [Finite G] :
    elementaryPrimeProduct G = 1 ↔ Subsingleton G ∨ ¬ IsElementary G := by
  classical
  unfold elementaryPrimeProduct
  constructor
  · intro h
    by_cases htrivial : Subsingleton G
    · exact Or.inl htrivial
    right
    intro he
    obtain ⟨p, hp, hep⟩ := isElementary_def.mp he
    have hcard : ∃ q, q ∈ (Nat.card G).primeFactors ∧ IsPElementary q G := by
      by_cases hpd : p ∣ Nat.card G
      · exact ⟨p, hp.mem_primeFactors hpd Nat.card_pos.ne', hep⟩
      have : Fact p.Prime := ⟨hp⟩
      have : IsCyclic G := hep.isCyclic_of_not_dvd_card hpd
      have hn : Nat.card G ≠ 1 :=
        fun hn ↦ htrivial (Nat.card_eq_one_iff_unique.mp hn).1
      obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hn
      have : Fact q.Prime := ⟨hq⟩
      exact ⟨q, hq.mem_primeFactors hqd Nat.card_pos.ne', isPElementary_of_isCyclic q⟩
    obtain ⟨q, hq, heq⟩ := hcard
    exact (Nat.prime_of_mem_primeFactors hq).ne_one
      (Nat.dvd_one.mp (h ▸ Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨hq, heq⟩)))
  · rintro (htrivial | he)
    · simp [Nat.card_unique]
    · have hfilter : (Nat.card G).primeFactors.filter (fun p ↦ IsPElementary p G) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hq, hep⟩ := Finset.mem_filter.mp hp
        exact he (isElementary_def.mpr ⟨p, Nat.prime_of_mem_primeFactors hq, hep⟩)
      simp [hfilter]

end TauCeti
