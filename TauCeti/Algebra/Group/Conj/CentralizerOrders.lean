/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Sort
public import TauCeti.Algebra.Group.Conj
public import TauCeti.Data.Fintype.Fiber

/-!
# Sorted centralizer orders of conjugacy classes

For a finite group, this module packages the orders of the centralizers of chosen conjugacy-class
representatives into a nondecreasing list. Multiplicity is retained: two different conjugacy
classes with equal centralizer order give two list entries.

The ordered entries supply denominators for class-equation arguments that bound the group order.
Every entry is positive and at most the group order, and the final entry equals the group order.
-/

public section

namespace MulAut

/-- A multiplicative automorphism preserves the order of the centralizer of an element. -/
theorem natCard_centralizer_eq_apply {G : Type*} [Group G] (φ : MulAut G) (g : G) :
    Nat.card (Subgroup.centralizer {g}) = Nat.card (Subgroup.centralizer {φ g}) := by
  apply Nat.card_congr
  exact φ.toEquiv.subtypeEquiv fun x ↦ by
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
    -- The application of the underlying equivalence `φ.toEquiv` is definitionally `φ x`.
    change g * x = x * g ↔ φ g * φ x = φ x * φ g
    constructor
    · intro h
      simpa only [map_mul] using congrArg φ h
    · intro h
      apply φ.injective
      simpa only [map_mul] using h

end MulAut

namespace IsConj

/-- Conjugate elements have centralizers of the same order. No finiteness assumption is needed. -/
theorem natCard_centralizer_eq {G : Type*} [Group G] {g h : G}
    (hgh : IsConj g h) :
    Nat.card (Subgroup.centralizer {g}) = Nat.card (Subgroup.centralizer {h}) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp hgh
  simpa only [MulAut.conj_apply, hc] using (MulAut.conj c).natCard_centralizer_eq_apply g

end IsConj

namespace TauCeti

/-- The chosen representative of the class of an element has the same centralizer order. -/
theorem natCard_centralizer_out {G : Type*} [Group G] (g : G) :
    Nat.card (Subgroup.centralizer {(ConjClasses.mk g).out}) =
      Nat.card (Subgroup.centralizer {g}) :=
  (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk_out _)).natCard_centralizer_eq

/-- The multiset of conjugacy-class-indexed centralizer orders, retaining multiplicities. -/
noncomputable def centralizerOrdersMultiset (G : Type*) [Group G] [Finite G] : Multiset ℕ := by
  let _ := Fintype.ofFinite (ConjClasses G)
  exact Finset.univ.val.map fun C : ConjClasses G ↦
    Nat.card (Subgroup.centralizer {C.out})

/-- The centralizer orders of the conjugacy classes of `G`, sorted in nondecreasing order. -/
noncomputable def centralizerOrders (G : Type*) [Group G] [Finite G] : List ℕ :=
  (centralizerOrdersMultiset G).sort (· ≤ ·)

/-- The sorted orders are a permutation of the orders obtained from any finite enumeration of
conjugacy classes, retaining repeated values from distinct classes. -/
theorem centralizerOrders_perm (G : Type*) [Group G] [Finite G]
    [Fintype (ConjClasses G)] :
    (centralizerOrders G).Perm
      (Finset.univ.toList.map fun C : ConjClasses G ↦
        Nat.card (Subgroup.centralizer {C.out})) := by
  classical
  apply Multiset.coe_eq_coe.mp
  rw [centralizerOrders, Multiset.sort_eq, ← Multiset.map_coe, Finset.coe_toList]
  dsimp only [centralizerOrdersMultiset]
  apply congrArg (Multiset.map fun C : ConjClasses G ↦ Nat.card (Subgroup.centralizer {C.out}))
  apply congrArg Finset.val
  ext C
  simp

/-- The centralizer orders are nondecreasing. -/
theorem sortedLE_centralizerOrders (G : Type*) [Group G] [Finite G] :
    (centralizerOrders G).SortedLE := by
  classical
  rw [centralizerOrders]
  exact List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)

/-- The length of the list is the number of conjugacy classes, retaining multiplicities. -/
@[simp]
theorem length_centralizerOrders (G : Type*) [Group G] [Finite G] :
    (centralizerOrders G).length = Nat.card (ConjClasses G) := by
  classical
  rw [centralizerOrders, Multiset.length_sort, centralizerOrdersMultiset]
  simp [Fintype.card_eq_nat_card]

/-- An entry occurs exactly when it is the centralizer order of a class representative. -/
theorem mem_centralizerOrders_iff {G : Type*} [Group G] [Finite G] {d : ℕ} :
    d ∈ centralizerOrders G ↔
      ∃ C : ConjClasses G, d = Nat.card (Subgroup.centralizer {C.out}) := by
  classical
  simp [centralizerOrders, centralizerOrdersMultiset, eq_comm]

/-- Membership can be tested using ordinary group elements, without choosing class
representatives. -/
theorem mem_centralizerOrders_iff_exists {G : Type*} [Group G] [Finite G] {d : ℕ} :
    d ∈ centralizerOrders G ↔ ∃ g : G, d = Nat.card (Subgroup.centralizer {g}) := by
  constructor
  · intro hd
    obtain ⟨C, hC⟩ := mem_centralizerOrders_iff.mp hd
    exact ⟨C.out, hC⟩
  · rintro ⟨g, rfl⟩
    exact mem_centralizerOrders_iff.mpr
      ⟨ConjClasses.mk g, (natCard_centralizer_out g).symm⟩

/-- The centralizer order of any element occurs in the sorted list. -/
theorem natCard_centralizer_mem_centralizerOrders {G : Type*} [Group G] [Finite G] (g : G) :
    Nat.card (Subgroup.centralizer {g}) ∈ centralizerOrders G :=
  mem_centralizerOrders_iff_exists.mpr ⟨g, rfl⟩

/-- Summing a function of the sorted centralizer orders is the same as summing it over the
conjugacy classes, including multiplicities. -/
@[simp]
theorem sum_map_centralizerOrders {G : Type*} [Group G] [Finite G]
    [Fintype (ConjClasses G)] {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ((centralizerOrders G).map f).sum =
      ∑ C : ConjClasses G, f (Nat.card (Subgroup.centralizer {C.out})) := by
  rw [((centralizerOrders_perm G).map f).sum_eq]
  simp

/-- The multiplicity of `d` in the sorted centralizer-order list is the number of conjugacy
classes whose chosen representative has centralizer order `d`. -/
@[simp]
theorem count_centralizerOrders {G : Type*} [Group G] [Finite G]
    (d : ℕ) :
    (centralizerOrders G).count d =
      Nat.card {C : ConjClasses G // Nat.card (Subgroup.centralizer {C.out}) = d} := by
  classical
  let _ := Fintype.ofFinite (ConjClasses G)
  rw [centralizerOrders, ← Multiset.coe_count, Multiset.sort_eq, centralizerOrdersMultiset,
    ← Function.occCount_eq_count_map_univ, Function.occCount_def]

/-- Every entry is positive for a finite group. -/
theorem pos_of_mem_centralizerOrders {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hd : d ∈ centralizerOrders G) : 0 < d := by
  obtain ⟨C, rfl⟩ := mem_centralizerOrders_iff.mp hd
  exact Nat.card_pos

/-- Every entry is at most the order of the finite group. -/
theorem le_natCard_of_mem_centralizerOrders {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hd : d ∈ centralizerOrders G) : d ≤ Nat.card G := by
  obtain ⟨C, rfl⟩ := mem_centralizerOrders_iff.mp hd
  exact Subgroup.card_le_card_group _

/-- The identity conjugacy class supplies an entry equal to the group order. -/
theorem natCard_mem_centralizerOrders (G : Type*) [Group G] [Finite G] :
    Nat.card G ∈ centralizerOrders G := by
  have hcent : Subgroup.centralizer ({1} : Set G) = ⊤ := by
    exact Subgroup.centralizer_eq_top_iff_subset.mpr
      (Set.singleton_subset_iff.mpr (Subgroup.center G).one_mem)
  simpa only [hcent, Subgroup.card_top] using
    natCard_centralizer_mem_centralizerOrders (1 : G)

/-- The sorted centralizer-order list of a finite group is nonempty. -/
theorem centralizerOrders_ne_nil (G : Type*) [Group G] [Finite G] :
    centralizerOrders G ≠ [] :=
  List.ne_nil_of_mem (natCard_mem_centralizerOrders G)

/-- The last sorted centralizer order is the order of the group. -/
@[simp]
theorem getLast_centralizerOrders (G : Type*) [Group G] [Finite G] :
    (centralizerOrders G).getLast (centralizerOrders_ne_nil G) = Nat.card G := by
  apply le_antisymm
  · exact le_natCard_of_mem_centralizerOrders (List.getLast_mem _)
  · exact (sortedLE_centralizerOrders G).pairwise.rel_getLast
      (natCard_mem_centralizerOrders G)

end TauCeti
