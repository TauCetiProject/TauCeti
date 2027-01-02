/-
Copyright (c) 2026 Alexander Antonov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Antonov
-/
module

public import TauCeti.GroupTheory.Elementary

import Mathlib.Data.Nat.Squarefree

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
noncomputable def elementaryPrimeProduct (G : Type*) [Group G] : ℕ := by
  classical
  exact ∏ p ∈ (Nat.card G).primeFactors.filter (fun p ↦ IsPElementary p G), p

/-- The product of the distinct prime divisors `p` of the group order for which `G` is
`p`-hyperelementary. -/
noncomputable def hyperelementaryPrimeProduct (G : Type*) [Group G] : ℕ := by
  classical
  exact ∏ p ∈ (Nat.card G).primeFactors.filter (fun p ↦ IsPHyperelementary p G), p

open Classical in
/-- The elementary prime product as a product over the qualifying prime divisors. -/
theorem elementaryPrimeProduct_def :
    elementaryPrimeProduct G =
      ∏ p ∈ (Nat.card G).primeFactors.filter (fun p ↦ IsPElementary p G), p :=
  (rfl)

open Classical in
/-- The hyperelementary prime product as a product over the qualifying prime divisors. -/
theorem hyperelementaryPrimeProduct_def :
    hyperelementaryPrimeProduct G =
      ∏ p ∈ (Nat.card G).primeFactors.filter (fun p ↦ IsPHyperelementary p G), p :=
  (rfl)

/-- The prime divisors of the elementary prime product are exactly its indexing primes. -/
@[simp high, grind =] theorem mem_primeFactors_elementaryPrimeProduct {p : ℕ} :
    p ∈ (elementaryPrimeProduct G).primeFactors ↔
      p ∈ (Nat.card G).primeFactors ∧ IsPElementary p G := by
  classical
  rw [elementaryPrimeProduct_def, Nat.primeFactors_prod]
  · exact Finset.mem_filter
  · exact fun _ hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

/-- The prime divisors of the hyperelementary prime product are exactly its indexing primes. -/
@[simp high, grind =] theorem mem_primeFactors_hyperelementaryPrimeProduct {p : ℕ} :
    p ∈ (hyperelementaryPrimeProduct G).primeFactors ↔
      p ∈ (Nat.card G).primeFactors ∧ IsPHyperelementary p G := by
  classical
  rw [hyperelementaryPrimeProduct_def, Nat.primeFactors_prod]
  · exact Finset.mem_filter
  · exact fun _ hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

/-- The elementary prime product is nonzero. -/
@[simp] theorem elementaryPrimeProduct_ne_zero : elementaryPrimeProduct G ≠ 0 := by
  classical
  rw [elementaryPrimeProduct_def, Finset.prod_ne_zero_iff]
  exact fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

/-- The hyperelementary prime product is nonzero. -/
@[simp] theorem hyperelementaryPrimeProduct_ne_zero : hyperelementaryPrimeProduct G ≠ 0 := by
  classical
  rw [hyperelementaryPrimeProduct_def, Finset.prod_ne_zero_iff]
  exact fun _ hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero

/-- A prime divides the elementary product exactly when it occurs in the defining product. -/
theorem _root_.Nat.Prime.dvd_elementaryPrimeProduct_iff {p : ℕ} (hp : p.Prime) :
    p ∣ elementaryPrimeProduct G ↔
      p ∈ (Nat.card G).primeFactors ∧ IsPElementary p G := by
  rw [← mem_primeFactors_elementaryPrimeProduct,
    Nat.mem_primeFactors_of_ne_zero elementaryPrimeProduct_ne_zero, and_iff_right hp]

/-- A prime divides the hyperelementary product exactly when it occurs in the defining product. -/
theorem _root_.Nat.Prime.dvd_hyperelementaryPrimeProduct_iff {p : ℕ} (hp : p.Prime) :
    p ∣ hyperelementaryPrimeProduct G ↔
      p ∈ (Nat.card G).primeFactors ∧ IsPHyperelementary p G := by
  rw [← mem_primeFactors_hyperelementaryPrimeProduct,
    Nat.mem_primeFactors_of_ne_zero hyperelementaryPrimeProduct_ne_zero, and_iff_right hp]

/-- The elementary prime product divides the hyperelementary prime product. -/
theorem elementaryPrimeProduct_dvd_hyperelementaryPrimeProduct :
    elementaryPrimeProduct G ∣ hyperelementaryPrimeProduct G := by
  classical
  rw [elementaryPrimeProduct_def, hyperelementaryPrimeProduct_def]
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hcard, he⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨hcard, he.isPHyperelementary⟩

/-- The elementary prime product of a cyclic group includes every distinct prime divisor of its
order. -/
theorem elementaryPrimeProduct_eq_prod_primeFactors [IsCyclic G] :
    elementaryPrimeProduct G = ∏ p ∈ (Nat.card G).primeFactors, p := by
  classical
  rw [elementaryPrimeProduct_def, Finset.filter_true_of_mem]
  intro p hp
  have : Finite G := Nat.finite_of_card_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  exact isPElementary_of_isCyclic p

/-- The hyperelementary prime product of a cyclic group includes every distinct prime divisor of
its order. -/
theorem hyperelementaryPrimeProduct_eq_prod_primeFactors [IsCyclic G] :
    hyperelementaryPrimeProduct G = ∏ p ∈ (Nat.card G).primeFactors, p := by
  refine Nat.dvd_antisymm ?_ (elementaryPrimeProduct_eq_prod_primeFactors (G := G) ▸
    elementaryPrimeProduct_dvd_hyperelementaryPrimeProduct)
  classical
  rw [hyperelementaryPrimeProduct_def]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)

private theorem primeProduct_eq_one_iff [Finite G] {n : ℕ} (hn : n ≠ 0)
    {P : ℕ → Prop} (hmem : ∀ {p}, p ∈ n.primeFactors ↔ p ∈ (Nat.card G).primeFactors ∧ P p)
    (hcyclic : IsCyclic G → ∀ {p}, p ∈ (Nat.card G).primeFactors → P p)
    (hnotdvd : ∀ {p}, p.Prime → ¬ p ∣ Nat.card G → P p → IsCyclic G) :
    n = 1 ↔ Subsingleton G ∨ ¬ ∃ p, p.Prime ∧ P p := by
  have hunit : n.primeFactors = ∅ ↔ n = 1 := by
    simp [Nat.primeFactors_eq_empty, hn]
  rw [← hunit, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hempty
    by_cases htrivial : Subsingleton G
    · exact Or.inl htrivial
    right
    rintro ⟨p, hp, hP⟩
    by_cases hd : p ∣ Nat.card G
    · exact hempty p (hmem.mpr ⟨hp.mem_primeFactors hd Nat.card_pos.ne', hP⟩)
    have hcard : Nat.card G ≠ 1 := fun h ↦ htrivial (Nat.card_eq_one_iff_unique.mp h).1
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hcard
    have hqmem := hq.mem_primeFactors hqd Nat.card_pos.ne'
    exact hempty q (hmem.mpr ⟨hqmem, hcyclic (hnotdvd hp hd hP) hqmem⟩)
  · intro h p hp
    obtain ⟨hcard, hP⟩ := hmem.mp hp
    rcases h with htrivial | hnone
    · simp [Nat.card_unique] at hcard
    · exact hnone ⟨p, Nat.prime_of_mem_primeFactors hcard, hP⟩

/-- The elementary prime product is one exactly when the finite group is trivial or fails to
be elementary. -/
@[simp] theorem elementaryPrimeProduct_eq_one_iff [Finite G] :
    elementaryPrimeProduct G = 1 ↔ Subsingleton G ∨ ¬ IsElementary G := by
  rw [isElementary_def]
  refine primeProduct_eq_one_iff elementaryPrimeProduct_ne_zero
    mem_primeFactors_elementaryPrimeProduct ?_ ?_
  · intro h p hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact isPElementary_of_isCyclic p
  · intro p hp hd he
    have : Fact p.Prime := ⟨hp⟩
    exact he.isPHyperelementary.isCyclic_of_not_dvd_card hd

/-- The hyperelementary prime product is one exactly when the finite group is trivial or fails to
be hyperelementary. -/
@[simp] theorem hyperelementaryPrimeProduct_eq_one_iff [Finite G] :
    hyperelementaryPrimeProduct G = 1 ↔ Subsingleton G ∨ ¬ IsHyperelementary G := by
  rw [isHyperelementary_def]
  refine primeProduct_eq_one_iff hyperelementaryPrimeProduct_ne_zero
    mem_primeFactors_hyperelementaryPrimeProduct ?_ ?_
  · intro h p hp
    have : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact (isPElementary_of_isCyclic p).isPHyperelementary
  · intro p hp hd he
    have : Fact p.Prime := ⟨hp⟩
    exact he.isCyclic_of_not_dvd_card hd

end TauCeti
