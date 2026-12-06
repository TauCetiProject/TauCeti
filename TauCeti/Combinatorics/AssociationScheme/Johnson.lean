/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Basic
public import Mathlib.Data.Set.PowersetCard
import TauCeti.Combinatorics.SetFamily.ConstantWeight
import TauCeti.Data.Finset.Equiv
import TauCeti.Data.Set.PowersetCard

/-!
# The Johnson association scheme

The Johnson relations on the `k`-element subsets of a ground type classify a pair by
`k - |A ∩ B|`, the number of replacements needed to turn one subset into the other.
If the finite ground type has at least `2 * k` elements, these relations form a symmetric
association scheme with `k` classes. Its class `i` has valency
`k.choose i * (Fintype.card α - k).choose i`.

Permutations of the ground type preserve the relations and act transitively on pairs in
each class; this makes the intersection counts independent of the chosen pair. These
relations provide the adjacency matrices whose spectra are the Eberlein values.

## References

* C. Godsil, *Association Schemes*, lecture notes, 2010, Example 1.1.1.
-/

public section

open Finset

namespace TauCeti

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {k : ℕ}

/-- The Johnson class of two `k`-element subsets is the number of elements to replace,
`k - |A ∩ B|`. The definition makes sense without any bound on the ground type. -/
def johnsonRel (A B : Set.powersetCard α k) : Fin (k + 1) :=
  ⟨k - #(A.val ∩ B.val), Nat.lt_succ_of_le (Nat.sub_le _ _)⟩

/-- The natural-number value of a Johnson class. -/
@[simp]
theorem johnsonRel_val (A B : Set.powersetCard α k) :
    (johnsonRel A B).val = k - #(A.val ∩ B.val) :=
  (rfl)

/-- The Johnson class counts the elements removed from the first subset. -/
theorem johnsonRel_val_eq_card_sdiff (A B : Set.powersetCard α k) :
    (johnsonRel A B).val = #(A.val \ B.val) := by
  have h := card_sdiff_add_card_inter A.val B.val
  rw [A.property] at h
  simp only [johnsonRel_val]
  omega

/-- Johnson classes are symmetric. -/
theorem johnsonRel_comm (A B : Set.powersetCard α k) : johnsonRel A B = johnsonRel B A := by
  apply Fin.ext
  simp only [johnsonRel_val, inter_comm]

/-- The diagonal is exactly Johnson class zero. -/
@[simp]
theorem johnsonRel_eq_zero_iff (A B : Set.powersetCard α k) : johnsonRel A B = 0 ↔ A = B := by
  rw [Fin.ext_iff, johnsonRel_val_eq_card_sdiff, Fin.val_zero, card_eq_zero,
    sdiff_eq_empty_iff_subset]
  exact (Set.powersetCard.eq_iff_subset).symm

/-- The Johnson class of a subset with itself is zero. -/
@[simp]
theorem johnsonRel_self (A : Set.powersetCard α k) : johnsonRel A A = 0 :=
  (johnsonRel_eq_zero_iff A A).mpr rfl

/-- A Johnson class determines the intersection cardinality. -/
theorem johnsonRel_eq_iff_card_inter (A B : Set.powersetCard α k) (i : Fin (k + 1)) :
    johnsonRel A B = i ↔ #(A.val ∩ B.val) = k - i.val := by
  have h : #(A.val ∩ B.val) ≤ #A.val := card_le_card inter_subset_left
  rw [A.property] at h
  rw [Fin.ext_iff, johnsonRel_val]
  have hi := i.isLt
  omega

/-- An embedding of ground types preserves Johnson classes. -/
@[simp]
theorem johnsonRel_map (f : α ↪ β) (A B : Set.powersetCard α k) :
    johnsonRel (Set.powersetCard.map k f A) (Set.powersetCard.map k f B) = johnsonRel A B := by
  apply Fin.ext
  simp only [johnsonRel_val, Set.powersetCard.val_map, ← map_inter, card_map]

/-- Two pairs in the same Johnson class differ by a permutation of the ground type. -/
theorem exists_perm_map_eq_of_johnsonRel_eq
    (A B A' B' : Set.powersetCard α k) (h : johnsonRel A B = johnsonRel A' B') :
    ∃ σ : Equiv.Perm α,
      Set.powersetCard.map k σ.toEmbedding A = A' ∧
      Set.powersetCard.map k σ.toEmbedding B = B' := by
  have hinter : #(A.val ∩ B.val) = #(A'.val ∩ B'.val) := by
    have h₁ := (johnsonRel_eq_iff_card_inter A B (johnsonRel A' B')).mp h
    have h₂ := (johnsonRel_eq_iff_card_inter A' B' (johnsonRel A' B')).mp rfl
    omega
  obtain ⟨σ, hA, hB⟩ := exists_perm_map_eq_and_map_eq
    (A.property.trans A'.property.symm) (B.property.trans B'.property.symm) hinter
  exact ⟨σ, Subtype.ext hA, Subtype.ext hB⟩

section Finite

variable [Fintype α]

/-- Every Johnson sphere has the usual product of binomial coefficients as its size. -/
theorem card_filter_johnsonRel (A : Set.powersetCard α k) (i : Fin (k + 1)) :
    #{B : Set.powersetCard α k | johnsonRel A B = i} =
      k.choose i.val * (Fintype.card α - k).choose i.val := by
  have hcount : #{B : Set.powersetCard α k | johnsonRel A B = i} =
      #((univ.powersetCard k).filter fun B ↦ #(B \ A.val) = i.val) := by
    refine card_bij (fun B _ ↦ B.val) ?_ ?_ ?_
    · intro B hB
      rw [mem_filter, mem_powersetCard_univ]
      refine ⟨B.property, ?_⟩
      have h := congrArg Fin.val (mem_filter.mp hB).2
      rwa [johnsonRel_comm, johnsonRel_val_eq_card_sdiff] at h
    · intro B _ C _ h
      exact Subtype.ext h
    · intro B hB
      obtain ⟨hBk, hBi⟩ := mem_filter.mp hB
      let C : Set.powersetCard α k := ⟨B, mem_powersetCard_univ.mp hBk⟩
      refine ⟨C, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [johnsonRel_comm, Fin.ext_iff, johnsonRel_val_eq_card_sdiff]
      exact hBi
  rw [hcount, card_filter_powersetCard_card_sdiff_eq_choose_mul_choose
    (subset_univ _) A.property, card_univ]

/-- If there is room for two disjoint `k`-sets, every class occurs in every row. -/
theorem exists_johnsonRel_eq (hn : 2 * k ≤ Fintype.card α)
    (A : Set.powersetCard α k) (i : Fin (k + 1)) : ∃ B, johnsonRel A B = i := by
  have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
  have hpos : 0 < #{B : Set.powersetCard α k | johnsonRel A B = i} := by
    rw [card_filter_johnsonRel]
    exact Nat.mul_pos (Nat.choose_pos hi) (Nat.choose_pos (by omega))
  obtain ⟨B, hB⟩ := card_pos.mp hpos
  exact ⟨B, (mem_filter.mp hB).2⟩

/-- Johnson intersection counts depend only on the class of the pair. -/
theorem card_filter_johnsonRel_and_eq_of_johnsonRel_eq (i j : Fin (k + 1))
    (A B A' B' : Set.powersetCard α k) (h : johnsonRel A B = johnsonRel A' B') :
    #{C | johnsonRel A C = i ∧ johnsonRel C B = j} =
      #{C | johnsonRel A' C = i ∧ johnsonRel C B' = j} := by
  obtain ⟨σ, hA, hB⟩ := exists_perm_map_eq_of_johnsonRel_eq A B A' B' h
  let e : Set.powersetCard α k ≃ Set.powersetCard α k :=
    σ.finsetCongr.subtypeEquiv (by intro s; simp)
  have he (C : Set.powersetCard α k) : e C = Set.powersetCard.map k σ.toEmbedding C :=
    Subtype.ext (by simp only [e, Equiv.subtypeEquiv_apply, Equiv.finsetCongr_apply,
      Set.powersetCard.val_map])
  apply card_equiv e
  intro C
  rw [mem_filter, mem_filter]
  simp only [mem_univ, true_and, he, ← hA, ← hB, johnsonRel_map]

/-- The Johnson relations form a symmetric association scheme whenever `2 * k ≤ |α|`. -/
theorem isAssocScheme_johnsonRel (hn : 2 * k ≤ Fintype.card α) :
    IsAssocScheme (johnsonRel (α := α) (k := k)) where
  rel_eq_zero_iff := johnsonRel_eq_zero_iff
  rel_comm := johnsonRel_comm
  exists_rel_eq i := by
    obtain ⟨A, _, hA⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k) (by
      simp only [card_univ]
      omega)
    let A' : Set.powersetCard α k := ⟨A, hA⟩
    obtain ⟨B, hB⟩ := exists_johnsonRel_eq hn A' i
    exact ⟨A', B, hB⟩
  card_eq := card_filter_johnsonRel_and_eq_of_johnsonRel_eq

/-- The Johnson relations form a scheme exactly when the ground type has at least
`2 * k` elements. -/
@[simp]
theorem isAssocScheme_johnsonRel_iff :
    IsAssocScheme (johnsonRel (α := α) (k := k)) ↔ 2 * k ≤ Fintype.card α := by
  refine ⟨fun h ↦ ?_, isAssocScheme_johnsonRel⟩
  obtain ⟨A, B, hAB⟩ := h.exists_rel_eq ⟨k, Nat.lt_succ_self k⟩
  have hinter := (johnsonRel_eq_iff_card_inter A B ⟨k, Nat.lt_succ_self k⟩).mp hAB
  have hunion := card_union_add_card_inter A.val B.val
  have hle := card_le_univ (A.val ∪ B.val)
  rw [A.property, B.property] at hunion
  simp only [Nat.sub_self] at hinter
  omega

/-- The averaged Johnson valencies are the sphere sizes as soon as a `k`-subset exists;
the relation need not have all its classes nonempty. -/
theorem valency_johnsonRel (hk : k ≤ Fintype.card α) (i : Fin (k + 1)) :
    valency (johnsonRel (α := α) (k := k)) i =
      (k.choose i.val * (Fintype.card α - k).choose i.val : ℕ) := by
  have hpos : 0 < Fintype.card (Set.powersetCard α k) := by
    rw [Set.powersetCard.fintypeCard]
    exact Nat.choose_pos hk
  have hne : (Fintype.card (Set.powersetCard α k) : ℝ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  apply (mul_left_cancel₀ hne)
  rw [card_mul_valency]
  have hcount : #{p : Set.powersetCard α k × Set.powersetCard α k | johnsonRel p.1 p.2 = i} =
      Fintype.card (Set.powersetCard α k) *
        (k.choose i.val * (Fintype.card α - k).choose i.val) := by
    calc
      _ = ∑ A : Set.powersetCard α k, #{B | johnsonRel A B = i} := by
        simp only [card_filter, Fintype.sum_prod_type]
      _ = _ := by simp [card_filter_johnsonRel]
  exact_mod_cast hcount

end Finite

end TauCeti
