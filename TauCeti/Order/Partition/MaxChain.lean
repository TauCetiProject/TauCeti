/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Preorder.Chain
public import TauCeti.Order.Partition.Finpartition

import TauCeti.Order.Chain.Maximal
import TauCeti.Order.Grade.MaxChain
import TauCeti.Order.Partition.Equiv
import TauCeti.Order.Partition.Grade

/-!
# Maximal chains of the partition lattice

Along a maximal chain of partitions of a nonempty finite set `s`, from the partition into singletons
to the partition with one part, each step merges two parts into one. So all maximal chains have `#s`
elements, and among nonempty finite sets the partition lattice of `s` determines the number of
elements of `s`. The empty set has a single partition, like a point.

## Main results

* `IsMaxChain.ncard_eq_card_of_finpartition`: the maximal chains of the partitions of a nonempty
  finite set `s` have `#s` elements.
* `OrderIso.card_eq_of_finpartition`: nonempty finite sets with isomorphic partition lattices have
  the same number of elements.
* `OrderIso.sum_card_sub_one_eq_of_pi_finpartition`: isomorphic finite products of the partition
  lattices of finite sets `s i` and `t j` have equal ranks `∑ i, (#(s i) - 1) = ∑ j, (#(t j) - 1)`.
* `OrderIso.nonempty_orderIso_Ici_of_ncard_eq`: in a poset whose maximal chains have `n` elements,
  if the elements above a minimal element form the partition lattice of a finite set, then they form
  that of `Fin n`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Example 3.10.4.
* `OrderIso.nonempty_orderIso_Ici_of_ncard_eq` is adapted from the proof of
  `IsExponentialStructure.nonempty_orderIso_Icc_of_isMin` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructure.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {s : Finset α} {t : Finset β}

/-- Every maximal chain of partitions of a nonempty finite set `s` has `#s` elements. -/
theorem IsMaxChain.ncard_eq_card_of_finpartition (hs : s.Nonempty) {C : Set (Finpartition s)}
    (hC : IsMaxChain (· ≤ ·) C) : C.ncard = #s := by
  rw [hC.ncard_eq_grade_add_one (isGreatest_top_iff.2 hC.top_mem), Finpartition.grade_top,
    Nat.sub_add_cancel hs.card_pos]

/-- Two nonempty finite sets with isomorphic partition lattices have the same number of elements. -/
theorem OrderIso.card_eq_of_finpartition (hs : s.Nonempty) (ht : t.Nonempty)
    (e : Finpartition s ≃o Finpartition t) : #s = #t := by
  obtain ⟨C, hC, -⟩ := (IsChain.empty (α := Finpartition s) (r := (· ≤ ·))).exists_maxChain
  rw [← hC.ncard_eq_card_of_finpartition hs, ← (hC.image e).ncard_eq_card_of_finpartition ht,
    Set.ncard_image_of_injective _ e.injective]

/-- If the finite product of the partition lattices of finite sets `s i` is isomorphic to the finite
product of the partition lattices of finite sets `t j`, then
`∑ i, (#(s i) - 1) = ∑ j, (#(t j) - 1)`. The sets may be empty: the empty set has one partition, and
its summand is `0`. -/
theorem OrderIso.sum_card_sub_one_eq_of_pi_finpartition {ι κ : Type*} [Fintype ι] [Fintype κ]
    {α : ι → Type*} {β : κ → Type*} [∀ i, DecidableEq (α i)] [∀ j, DecidableEq (β j)]
    {s : ∀ i, Finset (α i)} {t : ∀ j, Finset (β j)}
    (e : (∀ i, Finpartition (s i)) ≃o ∀ j, Finpartition (t j)) :
    ∑ i, (#(s i) - 1) = ∑ j, (#(t j) - 1) := by
  obtain ⟨C, hC, -⟩ := (IsChain.empty (α := ∀ i, Finpartition (s i)) (r := (· ≤ ·))).exists_maxChain
  have h := (hC.image e).ncard_eq_of_pi_finpartition
  rw [Set.ncard_image_of_injective _ e.injective, hC.ncard_eq_of_pi_finpartition] at h
  exact Nat.succ_injective h

/-- If all maximal chains of a poset `P` have `n` elements, and the elements above a minimal
element `ρ` form the partition lattice of a finite set, then they form the lattice of partitions of
`Fin n`. -/
theorem OrderIso.nonempty_orderIso_Ici_of_ncard_eq {P : Type*} [PartialOrder P] {n : ℕ} {ρ : P}
    (e : Set.Ici ρ ≃o Finpartition s) (hρ : IsMin ρ)
    (hP : ∀ C : Set P, IsMaxChain (· ≤ ·) C → C.ncard = n) :
    Nonempty (Set.Ici ρ ≃o Finpartition (univ : Finset (Fin n))) := by
  obtain ⟨C, hC, -⟩ := (IsChain.empty (α := Set.Iic ρ) (r := (· ≤ ·))).exists_maxChain
  obtain ⟨D, hD, -⟩ := (IsChain.empty (α := Set.Ici ρ) (r := (· ≤ ·))).exists_maxChain
  -- as `ρ` is minimal, a maximal chain `D` above `ρ` is a maximal chain of `P`
  have hCD : Subtype.val '' C ⊆ Subtype.val '' D := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨⟨ρ, le_rfl⟩, hD.bot_mem, (hρ.eq_of_le x.property).symm⟩
  have hcard := hP _ (hC.image_val_union_image_val hD)
  rw [Set.union_eq_self_of_subset_left hCD,
    Set.ncard_image_of_injective _ Subtype.val_injective] at hcard
  rw [← Set.ncard_image_of_injective D e.injective] at hcard
  rcases s.eq_empty_or_nonempty with rfl | hs
  · -- the empty set has a single partition, like `Fin 1`
    have := Finpartition.subsingleton_of_card_le_one (s := (∅ : Finset α)) (by simp)
    have hn1 : n ≤ 1 := hcard ▸ Set.ncard_le_one_of_subsingleton _
    have := Finpartition.subsingleton_of_card_le_one (s := (univ : Finset (Fin n))) (by simpa)
    have := uniqueOfSubsingleton (⊥ : Finpartition (∅ : Finset α))
    have := uniqueOfSubsingleton (⊥ : Finpartition (univ : Finset (Fin n)))
    exact ⟨e.trans (.ofUnique _ _)⟩
  · rw [(hD.image e).ncard_eq_card_of_finpartition hs] at hcard
    exact ⟨e.trans (Finpartition.congr (equivOfCardEq (hcard.trans (card_fin n).symm)))⟩
