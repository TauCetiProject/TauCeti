/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Pairwise.Lattice
public import Mathlib.Order.Zorn
public import TauCeti.Data.Set.Countable

/-!
# The Δ-system lemma

A family of sets indexed by `s` is a *Δ-system* with *root* `r` when any two members with distinct
indices in `s` meet exactly in `r`. The Δ-system lemma says that every uncountable family of finite
sets has an uncountable subfamily which is a Δ-system. Here a family is a map `f : ι → Finset α`
restricted to an uncountable set `s` of indices, and the subfamily is the restriction to an
uncountable `t ⊆ s`; distinct indices may carry equal sets.

This is the combinatorial input of the countable chain condition, and indeed of the Knaster
property, for forcing with finite partial functions: in an uncountable family of finite
conditions, first pass to an uncountable Δ-system of their domains, and then to an uncountable
subfamily agreeing on the root. The second step needs only that the conditions take countably many
values at each point.

## Main statements

* `TauCeti.exists_subset_pairwise_inter_eq_of_not_countable`: the Δ-system lemma for families of
  `Finset`s.
* `TauCeti.exists_subset_pairwise_inter_eq_of_not_countable_of_finite`: the same for families of
  finite sets.
* `TauCeti.exists_subset_pairwise_inter_eq_and_apply_eq_of_not_countable`: the Δ-subfamily can be
  chosen so that assignments of countably many values to the points of each member agree on the
  root.

## References

* Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland (1980),
  Chapter II, Theorem 1.5.
* Thomas Jech, *Set Theory*, third millennium edition, Springer (2003), Theorem 9.18.
-/

public section

namespace TauCeti

open Set

variable {ι α : Type*}

section Finset

variable [DecidableEq α]

/-- If every element lies in the members of an uncountable family of nonempty finite sets for only
countably many indices, then the family has an uncountable pairwise disjoint subfamily. -/
private theorem exists_subset_pairwise_inter_eq_empty {s : Set ι} (hs : ¬s.Countable)
    {f : ι → Finset α} (hne : ∀ i ∈ s, (f i).Nonempty)
    (hcount : ∀ a, {i | i ∈ s ∧ a ∈ f i}.Countable) :
    ∃ t ⊆ s, ¬t.Countable ∧ t.Pairwise fun i j ↦ f i ∩ f j = ∅ := by
  -- A maximal pairwise disjoint subfamily exists by Zorn's lemma.
  obtain ⟨m, ⟨hms, hm⟩, hmax⟩ := zorn_subset
    {u | u ⊆ s ∧ u.Pairwise fun i j ↦ f i ∩ f j = ∅} fun c hcS hc ↦
      ⟨⋃₀ c, ⟨sUnion_subset fun u hu ↦ (hcS hu).1,
        (pairwise_sUnion hc.directedOn).2 fun u hu ↦ (hcS hu).2⟩,
        fun _ ↦ subset_sUnion_of_mem⟩
  refine ⟨m, hms, fun hmc ↦ ?_, hm⟩
  -- If it were countable, so would be the indices of the members meeting its union.
  have hU : (⋃ i ∈ m, (f i : Set α)).Countable :=
    hmc.biUnion fun i _ ↦ (f i).finite_toSet.countable
  have hB : (⋃ a ∈ ⋃ i ∈ m, (f i : Set α), {j | j ∈ s ∧ a ∈ f j}).Countable :=
    hU.biUnion fun a _ ↦ hcount a
  obtain ⟨j, hjs, hj⟩ : ∃ j ∈ s, j ∉ (⋃ a ∈ ⋃ i ∈ m, (f i : Set α), {j | j ∈ s ∧ a ∈ f j}) := by
    by_contra! h
    exact hs (hB.mono h)
  -- Such an index `j` gives a member disjoint from every member of `m`, so `j ∈ m` by maximality,
  -- and then `f j` meets the union after all.
  have hdisj : ∀ i ∈ m, f j ∩ f i = ∅ := fun i hi ↦ by
    by_contra h
    obtain ⟨a, ha⟩ := Finset.ne_empty_iff_nonempty.1 h
    rw [Finset.mem_inter] at ha
    exact hj (mem_biUnion (mem_biUnion hi ha.2) ⟨hjs, ha.1⟩)
  have hjm : j ∈ m := hmax ⟨insert_subset hjs hms, hm.insert fun i hi _ ↦
    ⟨hdisj i hi, by rw [Finset.inter_comm]; exact hdisj i hi⟩⟩ (subset_insert j m)
    (mem_insert j m)
  obtain ⟨a, ha⟩ := hne j hjs
  exact hj (mem_biUnion (mem_biUnion hjm ha) ⟨hjs, ha⟩)

/-- The Δ-system lemma for uncountable families of sets of a fixed finite size. -/
private theorem exists_subset_pairwise_inter_eq_of_card_eq (n : ℕ) {s : Set ι}
    (hs : ¬s.Countable) {f : ι → Finset α} (hcard : ∀ i ∈ s, (f i).card = n) :
    ∃ t ⊆ s, ¬t.Countable ∧ ∃ r, t.Pairwise fun i j ↦ f i ∩ f j = r := by
  induction n generalizing s f with
  | zero =>
    refine ⟨s, subset_rfl, hs, ∅, fun i hi _ _ _ ↦ ?_⟩
    simp [Finset.card_eq_zero.1 (hcard i hi)]
  | succ n ih =>
    by_cases ha : ∃ a, ¬{i | i ∈ s ∧ a ∈ f i}.Countable
    · -- Some element `a` lies in uncountably many members: remove it from them, and apply the
      -- induction hypothesis to the remaining sets of size `n`.
      obtain ⟨a, ha⟩ := ha
      obtain ⟨t, hts, ht, r, hr⟩ := ih ha (f := fun i ↦ (f i).erase a) fun i hi ↦ by
        rw [Finset.card_erase_of_mem hi.2, hcard i hi.1, Nat.add_sub_cancel]
      refine ⟨t, fun i hi ↦ (hts hi).1, ht, insert a r, fun i hi j hj hij ↦ ?_⟩
      simp only [← hr hi hj hij, Finset.insert_inter_distrib, Finset.insert_erase (hts hi).2,
        Finset.insert_erase (hts hj).2]
    · -- Otherwise every element lies in countably many members, which gives a disjoint
      -- subfamily.
      push Not at ha
      obtain ⟨t, hts, ht, hr⟩ := exists_subset_pairwise_inter_eq_empty hs
        (fun i hi ↦ Finset.card_pos.1 (by rw [hcard i hi]; exact n.succ_pos)) ha
      exact ⟨t, hts, ht, ∅, hr⟩

/-- **The Δ-system lemma.** Every uncountable family of finite sets has an uncountable subfamily
which is a Δ-system: any two of its members with distinct indices meet in the same set `r`. -/
theorem exists_subset_pairwise_inter_eq_of_not_countable {s : Set ι} (hs : ¬s.Countable)
    (f : ι → Finset α) :
    ∃ t ⊆ s, ¬t.Countable ∧ ∃ r, t.Pairwise fun i j ↦ f i ∩ f j = r := by
  -- Uncountably many of the sets have the same size.
  obtain ⟨n, hn⟩ := exists_not_countable_inter_preimage_singleton hs fun i ↦ (f i).card
  obtain ⟨t, hts, ht, r, hr⟩ := exists_subset_pairwise_inter_eq_of_card_eq n hn
    fun i hi ↦ mem_singleton_iff.1 (mem_preimage.1 hi.2)
  exact ⟨t, fun i hi ↦ (hts hi).1, ht, r, hr⟩

/-- **Thinning to a common root assignment.** Let `f i` be an uncountable family of finite sets,
and let `v i` assign to each point `a` a value in a countable type `β a`. Then there is an
uncountable Δ-subfamily with root `r` whose assignments agree pairwise on `r`.

For finite partial functions with domains `f i` and values `v i`, two members of this subfamily
agree on their common domain `r`, so they are compatible. -/
theorem exists_subset_pairwise_inter_eq_and_apply_eq_of_not_countable {β : α → Type*}
    [∀ a, Countable (β a)] {s : Set ι} (hs : ¬s.Countable) (f : ι → Finset α)
    (v : ι → ∀ a, β a) :
    ∃ t ⊆ s, ¬t.Countable ∧ ∃ r : Finset α,
      t.Pairwise fun i j ↦ f i ∩ f j = r ∧ ∀ a ∈ r, v i a = v j a := by
  obtain ⟨t, hts, ht, r, hr⟩ := exists_subset_pairwise_inter_eq_of_not_countable hs f
  -- Only countably many assignments on the finite root are possible.
  obtain ⟨c, hc⟩ := exists_not_countable_inter_preimage_singleton ht
    fun i (a : r) ↦ v i a
  refine ⟨t ∩ _ ⁻¹' {c}, fun i hi ↦ hts hi.1, hc, r, fun i hi j hj hij ↦
    ⟨hr hi.1 hj.1 hij, fun a ha ↦ ?_⟩⟩
  exact (congrFun (mem_singleton_iff.1 (mem_preimage.1 hi.2)) ⟨a, ha⟩).trans
    (congrFun (mem_singleton_iff.1 (mem_preimage.1 hj.2)) ⟨a, ha⟩).symm

end Finset

/-- **The Δ-system lemma** for families of finite sets given as `Set`s: every uncountable family of
finite sets has an uncountable subfamily any two of whose members with distinct indices meet in the
same set `r`. -/
theorem exists_subset_pairwise_inter_eq_of_not_countable_of_finite {s : Set ι}
    (hs : ¬s.Countable) {f : ι → Set α} (hf : ∀ i ∈ s, (f i).Finite) :
    ∃ t ⊆ s, ¬t.Countable ∧ ∃ r, t.Pairwise fun i j ↦ f i ∩ f j = r := by
  classical
  have : ∀ i, ∃ u : Finset α, i ∈ s → (u : Set α) = f i := fun i ↦ by
    by_cases hi : i ∈ s
    · exact ⟨(hf i hi).toFinset, fun _ ↦ (hf i hi).coe_toFinset⟩
    · exact ⟨∅, fun h ↦ (hi h).elim⟩
  choose g hg using this
  obtain ⟨t, hts, ht, r, hr⟩ := exists_subset_pairwise_inter_eq_of_not_countable hs g
  refine ⟨t, hts, ht, r, fun i hi j hj hij ↦ ?_⟩
  simp only [← hg i (hts hi), ← hg j (hts hj), ← Finset.coe_inter, hr hi hj hij]

end TauCeti
