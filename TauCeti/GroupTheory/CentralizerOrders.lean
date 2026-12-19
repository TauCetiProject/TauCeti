/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.List.Sort
public import Mathlib.GroupTheory.ClassEquation
public import TauCeti.Algebra.Group.Conj

/-!
# Sorted centralizer orders of conjugacy classes

For a finite group, this module packages the orders of the centralizers of chosen conjugacy-class
representatives into a nondecreasing list. Multiplicity is retained: two different conjugacy
classes with equal centralizer order give two list entries.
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

namespace ConjClasses

/-- The chosen representative of the class of an element has the same centralizer order. -/
theorem natCard_centralizer_out {G : Type*} [Group G] (g : G) :
    Nat.card (Subgroup.centralizer {(ConjClasses.mk g).out}) =
      Nat.card (Subgroup.centralizer {g}) :=
  (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mk_out _)).natCard_centralizer_eq

/-- The conjugacy-class-indexed centralizer orders before sorting. -/
noncomputable def unsortedCentralizerOrders (G : Type*) [Group G] [Finite G] : List ℕ := by
  let _ := Fintype.ofFinite (ConjClasses G)
  exact Finset.univ.toList.map fun C : ConjClasses G ↦
    Nat.card (Subgroup.centralizer {C.out})

/-- The centralizer orders of the conjugacy classes of `G`, sorted in nondecreasing order. -/
noncomputable def centralizerOrders (G : Type*) [Group G] [Finite G] : List ℕ :=
  (unsortedCentralizerOrders G).mergeSort (· ≤ ·)

/-- Sorting preserves the conjugacy-class-indexed list of centralizer orders, including repeated
values from distinct conjugacy classes. -/
theorem centralizerOrders_perm_unsorted (G : Type*) [Group G] [Finite G] :
    (centralizerOrders G).Perm (unsortedCentralizerOrders G) := by
  exact List.mergeSort_perm _ _

/-- The unsorted list agrees, up to permutation, with the list obtained from any chosen finite
enumeration of the conjugacy classes. -/
theorem unsortedCentralizerOrders_perm (G : Type*) [Group G] [Finite G]
    [Fintype (ConjClasses G)] :
    (unsortedCentralizerOrders G).Perm
      (Finset.univ.toList.map fun C : ConjClasses G ↦
        Nat.card (Subgroup.centralizer {C.out})) := by
  classical
  rw [unsortedCentralizerOrders]
  exact List.Perm.map _ (Finset.perm_toList.mpr (Finset.ext fun _ ↦ by simp))

/-- Sorting preserves the list obtained from any chosen finite enumeration of the conjugacy
classes. -/
theorem centralizerOrders_perm (G : Type*) [Group G] [Finite G]
    [Fintype (ConjClasses G)] :
    (centralizerOrders G).Perm
      (Finset.univ.toList.map fun C : ConjClasses G ↦
        Nat.card (Subgroup.centralizer {C.out})) :=
  (centralizerOrders_perm_unsorted G).trans (unsortedCentralizerOrders_perm G)

theorem sortedLE_centralizerOrders (G : Type*) [Group G] [Finite G] :
    (centralizerOrders G).SortedLE := by
  classical
  rw [centralizerOrders]
  exact List.sortedLE_mergeSort

theorem monotone_get_centralizerOrders (G : Type*) [Group G] [Finite G] :
    Monotone (centralizerOrders G).get :=
  List.sortedLE_iff_monotone_get.mp (sortedLE_centralizerOrders G)

@[simp]
theorem length_centralizerOrders (G : Type*) [Group G] [Finite G] :
    (centralizerOrders G).length = Nat.card (ConjClasses G) := by
  classical
  rw [centralizerOrders, List.length_mergeSort, unsortedCentralizerOrders]
  simp [Fintype.card_eq_nat_card]

theorem mem_centralizerOrders_iff {G : Type*} [Group G] [Finite G] {d : ℕ} :
    d ∈ centralizerOrders G ↔
      ∃ C : ConjClasses G, d = Nat.card (Subgroup.centralizer {C.out}) := by
  classical
  simp [centralizerOrders, unsortedCentralizerOrders, eq_comm]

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
  rw [(centralizerOrders_perm G).count_eq]
  let g := fun C : ConjClasses G ↦ Nat.card (Subgroup.centralizer {C.out})
  let l := (Finset.univ : Finset (ConjClasses G)).toList
  calc
    (l.map g).count d = l.countP (fun C ↦ g C = d) := by
      simp only [List.count, List.countP_map]
      congr 1
    _ = (l.toFinset.filter fun C ↦ g C = d).card :=
      (Finset.nodup_toList _).card_eq_countP.symm
    _ = Nat.card {C : ConjClasses G // Nat.card (Subgroup.centralizer {C.out}) = d} := by
      simp [l, g, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem pos_of_mem_centralizerOrders {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hd : d ∈ centralizerOrders G) : 0 < d := by
  obtain ⟨C, rfl⟩ := mem_centralizerOrders_iff.mp hd
  exact Nat.card_pos

theorem le_natCard_of_mem_centralizerOrders {G : Type*} [Group G] [Finite G] {d : ℕ}
    (hd : d ∈ centralizerOrders G) : d ≤ Nat.card G := by
  obtain ⟨C, rfl⟩ := mem_centralizerOrders_iff.mp hd
  exact Subgroup.card_le_card_group _

theorem natCard_mem_centralizerOrders (G : Type*) [Group G] [Finite G] :
    Nat.card G ∈ centralizerOrders G := by
  have hcent : Subgroup.centralizer ({1} : Set G) = ⊤ := by
    ext x
    simp [Subgroup.mem_centralizer_iff]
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
  · obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp (natCard_mem_centralizerOrders G)
    have hlen := List.length_pos_of_ne_nil (centralizerOrders_ne_nil G)
    calc
      Nat.card G = (centralizerOrders G).get ⟨i, hi⟩ := he.symm
      _ ≤ (centralizerOrders G).get ⟨(centralizerOrders G).length - 1, by omega⟩ :=
        (sortedLE_centralizerOrders G).monotone_get
          -- The order on `Fin` is defined by comparing the underlying natural-number values;
          -- `change` exposes that defining comparison for these two indices.
          (by change i ≤ (centralizerOrders G).length - 1; omega)
      _ = (centralizerOrders G).getLast _ := (List.getLast_eq_getElem _).symm

end ConjClasses
