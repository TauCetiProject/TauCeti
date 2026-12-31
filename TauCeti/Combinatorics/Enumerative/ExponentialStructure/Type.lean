/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.Fintype
public import TauCeti.Combinatorics.Enumerative.ExponentialStructure
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

import TauCeti.Order.Hom.Pi
import TauCeti.Order.Interval.Set.Basic
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Partition.Fin
import TauCeti.Order.Partition.MaxChain
import TauCeti.Order.Partition.ProductFactors

/-!
# Types of elements of an exponential structure

Let `Q` be an exponential structure. For every element `π` of `Q n` there is exactly one partition
of `n` such that the elements below `π` form the product of the `Q i` over its parts `i`
(`TauCeti.IsExponentialStructure.existsUnique_nonempty_orderIso_Iic`). This partition is the *type*
of `π`. It plays the role of the block sizes of a set partition: the exponential formula weights `π`
by a product over the parts of its type.

This file defines the type and describes the order around `π` by its parts. It also shows that the
type can be read off from any decomposition, with positive indices of sum `n`, of the elements below
`π` into members of `Q`, or of an interval `[ρ, π]` with `ρ` minimal into partition lattices.

## Main definitions

* `TauCeti.IsExponentialStructure.type`: the type of an element of `Q n`, a partition of `n`.

## Main results

* `TauCeti.IsExponentialStructure.existsUnique_nonempty_orderIso_Iic`: the type is well defined.
* `TauCeti.IsExponentialStructure.type_eq_iff`: the type of `π` is `p` exactly when the elements
  below `π` form the product of the `Q i` over the parts `i` of `p`.
* `TauCeti.IsExponentialStructure.nonempty_orderIso_Iic`,
  `TauCeti.IsExponentialStructure.nonempty_orderIso_Icc`: the elements below `π`, and the interval
  `[ρ, π]` for every minimal `ρ ≤ π`, decompose along the parts of the type of `π`.
* `TauCeti.IsExponentialStructure.map_eq_type_parts`,
  `TauCeti.IsExponentialStructure.map_eq_type_parts_of_orderIso_Iic`: conversely, if the interval
  `[ρ, π]` above a minimal `ρ ≤ π` is the product of the lattices of partitions of `Fin (b j)`, or
  the elements below `π` form the product of the `Q (b j)`, for positive `b j` with sum `n`, then
  the `b j` are the parts of the type of `π`.
* `TauCeti.IsExponentialStructure.map_card_parts_eq_type_parts`: an isomorphism from the elements
  above some `ρ ≤ π` onto the lattice of partitions of a set with `n` elements sends `π` to a set
  partition whose block sizes are the parts of the type of `π`.
* `TauCeti.IsExponentialStructure.nonempty_orderIso_Ici`: the elements above `π` form the partition
  lattice `Π_k`, where `k` is the number of parts of the type of `π`.
* `TauCeti.IsExponentialStructure.type_eq_ones_iff`,
  `TauCeti.IsExponentialStructure.type_eq_indiscrete_iff`: the minimal elements are those of type
  `(1, …, 1)`, and the greatest element is the one of type `(n)`.
* `TauCeti.IsExponentialStructure.natCard_isMin_and_le`: the number of minimal elements below `π` is
  the product of the denominators `M(i)` over the parts `i` of the type of `π`.
* `Finpartition.parts_type_finpartition`: the type of a set partition consists of its block sizes.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, the discussion after Definition 5.5.1, and,
  for `natCard_isMin_and_le`, the proof of Lemma 5.5.3.
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978), Section 2.
* The definition and most results are adapted from
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`:
  * `type` from `expType` in `EnumerativeCombinatorics/Definitions.lean`;
  * `nonempty_orderIso_Iic` and `nonempty_orderIso_Ici` from
    `IsExponentialStructure.exists_realization_expType` and
    `IsExponentialStructure.nonempty_orderIso_Icc_expRank` in
    `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructure.lean`;
  * `nonempty_orderIso_Icc` and `map_card_parts_eq_type_parts` from
    `IsExponentialStructure.nonempty_orderIso_Icc_of_orderIso_Iic` and
    `IsExponentialStructure.expType_parts_eq_map_card` in
    `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureType.lean`;
  * `natCard_isMin_and_le` from `IsExponentialStructure.card_isMin_Iic_eq_prod_denomSeq` in
    `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureFormula.lean`.
-/

public section

open Finset

namespace TauCeti

namespace IsExponentialStructure

variable {Q : ℕ → Type*} [∀ n, PartialOrder (Q n)] {n : ℕ} {π ρ : Q n}

/-- **The type is well defined.** For every element `π` of the member `Q n` of an exponential
structure there is exactly one partition `p` of `n` such that the elements below `π` form the
product of the `Q i` over the parts `i` of `p`. -/
theorem existsUnique_nonempty_orderIso_Iic (hQ : IsExponentialStructure Q) (π : Q n) :
    ∃! p : n.Partition, Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) := by
  obtain ⟨ρ, hρ, hρπ⟩ := hQ.exists_isMin_le π
  obtain ⟨e⟩ := hQ.nonempty_orderIso_Ici_of_isMin hρ
  -- the parts of every such partition are the block sizes of the set partition `e π`
  have huniq (q : n.Partition) (hq : Nonempty (Set.Iic π ≃o ((i : q.parts) → Q i))) :
      (e ⟨π, hρπ⟩).parts.val.map card = q.parts := by
    obtain ⟨g⟩ := hq
    exact (e.nonempty_orderIso_Icc_pi_iff hρπ (card_fin n) q).1 <|
      g.nonempty_orderIso_Icc_pi_of_isMin hρ hρπ fun _ _ => hQ.nonempty_orderIso_Ici_of_isMin
  obtain ⟨m, b, hb, hsum, -, ⟨f⟩⟩ := hQ.exists_orderIso_pi hρ hρπ
  obtain ⟨p, hp⟩ : ∃ p : n.Partition, univ.val.map b = p.parts :=
    ⟨⟨univ.val.map b, by simpa using hb, by simpa only [sum_map_val] using hsum⟩, rfl⟩
  obtain ⟨g⟩ := nonempty_orderIso_pi_of_map_univ_eq (Q := Q)
    (hp.trans (Multiset.map_univ_coe p.parts).symm)
  have hpπ : Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) := ⟨f.trans g⟩
  exact ⟨p, hpπ, fun q hq => Nat.Partition.ext ((huniq q hq).symm.trans (huniq p hpπ))⟩

/-- The *type* `λ(π)` of an element `π` of the member `Q n` of an exponential structure: the only
partition of `n` such that the elements below `π` form the product of the `Q i` over its parts `i`
(`TauCeti.IsExponentialStructure.type_eq_iff`). -/
noncomputable def type (hQ : IsExponentialStructure Q) (π : Q n) : n.Partition :=
  (hQ.existsUnique_nonempty_orderIso_Iic π).choose

/-- The type of `π` is `p` exactly when the elements below `π` form the product of the `Q i` over
the parts `i` of `p`. -/
theorem type_eq_iff (hQ : IsExponentialStructure Q) {p : n.Partition} :
    hQ.type π = p ↔ Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) := by
  have h := hQ.existsUnique_nonempty_orderIso_Iic π
  exact ⟨fun hp => hp ▸ h.choose_spec.1, h.unique h.choose_spec.1⟩

/-- If the numbers `b j` are the parts of the type of `π`, in any order, then the elements below `π`
form the product of the `Q (b j)`. -/
theorem nonempty_orderIso_Iic (hQ : IsExponentialStructure Q) {ι : Type*} [Fintype ι] {b : ι → ℕ}
    (hb : univ.val.map b = (hQ.type π).parts) :
    Nonempty (Set.Iic π ≃o ((j : ι) → Q (b j))) := by
  obtain ⟨f⟩ := hQ.type_eq_iff.1 (rfl : hQ.type π = _)
  obtain ⟨g⟩ := nonempty_orderIso_pi_of_map_univ_eq (Q := Q)
    ((Multiset.map_univ_coe _).trans hb.symm)
  exact ⟨f.trans g⟩

/-- If the numbers `b j` are the parts of the type of `π`, in any order, and `ρ ≤ π` is minimal,
then the interval `[ρ, π]` is the product of the lattices of partitions of `Fin (b j)`. -/
theorem nonempty_orderIso_Icc (hQ : IsExponentialStructure Q) (hρ : IsMin ρ) (hρπ : ρ ≤ π)
    {ι : Type*} [Fintype ι] {b : ι → ℕ} (hb : univ.val.map b = (hQ.type π).parts) :
    Nonempty (Set.Icc ρ π ≃o ((j : ι) → Finpartition (univ : Finset (Fin (b j))))) := by
  obtain ⟨f⟩ := hQ.nonempty_orderIso_Iic hb
  exact f.nonempty_orderIso_Icc_pi_of_isMin hρ hρπ fun _ _ => hQ.nonempty_orderIso_Ici_of_isMin

/-- **The type is independent of the choices.** If the interval `[ρ, π]` above some minimal `ρ ≤ π`
is the product of the lattices of partitions of `Fin (b j)`, where the `b j` are positive numbers
with sum `n`, then the `b j` are the parts of the type of `π`. -/
theorem map_eq_type_parts (hQ : IsExponentialStructure Q) (hρ : IsMin ρ) {ι : Type*} [Fintype ι]
    {b : ι → ℕ} (hb : ∀ j, 0 < b j) (hsum : ∑ j, b j = n)
    (e : Set.Icc ρ π ≃o ((j : ι) → Finpartition (univ : Finset (Fin (b j))))) :
    univ.val.map b = (hQ.type π).parts := by
  have hρπ : ρ ≤ π := (e.symm ⊥).property.1.trans (e.symm ⊥).property.2
  obtain ⟨f⟩ := hQ.nonempty_orderIso_Icc hρ hρπ (Multiset.map_univ_coe _)
  rw [multiset_eq_of_orderIso_pi b (fun i : (hQ.type π).parts => (i : ℕ)) hb
    (fun _ => (hQ.type π).parts_pos Multiset.coe_mem)
    (by rw [hsum, ← Multiset.sum_eq_sum_coe, (hQ.type π).parts_sum]) (e.symm.trans f),
    Multiset.map_univ_coe]

/-- If the elements below `π` form the product of the `Q (b j)`, where the `b j` are positive
numbers with sum `n`, then the `b j` are the parts of the type of `π`. -/
theorem map_eq_type_parts_of_orderIso_Iic (hQ : IsExponentialStructure Q) {ι : Type*} [Fintype ι]
    {b : ι → ℕ} (hb : ∀ j, 0 < b j) (hsum : ∑ j, b j = n) (f : Set.Iic π ≃o ((j : ι) → Q (b j))) :
    univ.val.map b = (hQ.type π).parts := by
  obtain ⟨ρ, hρ, hρπ⟩ := hQ.exists_isMin_le π
  obtain ⟨e⟩ := f.nonempty_orderIso_Icc_pi_of_isMin hρ hρπ fun _ _ =>
    hQ.nonempty_orderIso_Ici_of_isMin
  exact hQ.map_eq_type_parts hρ hb hsum e

/-- Let `ρ ≤ π`. Every isomorphism `e` from the elements above `ρ` onto the lattice of partitions of
a finite set with `n` elements sends `π` to a partition whose block sizes are the parts of the type
of `π`. The existence of `e` forces `ρ` to be minimal
(`TauCeti.IsExponentialStructure.isMin_of_equiv_Ici`). -/
theorem map_card_parts_eq_type_parts {β : Type*} [DecidableEq β] {s : Finset β}
    (hQ : IsExponentialStructure Q) (hρπ : ρ ≤ π) (e : Set.Ici ρ ≃o Finpartition s)
    (hs : #s = n) : (e ⟨π, hρπ⟩).parts.val.map card = (hQ.type π).parts :=
  (e.nonempty_orderIso_Icc_pi_iff hρπ hs _).1 <|
    hQ.nonempty_orderIso_Icc (hQ.isMin_of_equiv_Ici e.toEquiv hs) hρπ (Multiset.map_univ_coe _)

/-- The elements above `π` form the lattice of partitions of `Fin k`, where `k` is the number of
parts of the type of `π`. -/
theorem nonempty_orderIso_Ici (hQ : IsExponentialStructure Q) (π : Q n) :
    Nonempty (Set.Ici π ≃o
      Finpartition (univ : Finset (Fin (Multiset.card (hQ.type π).parts)))) := by
  obtain ⟨ρ, hρ, hρπ⟩ := hQ.exists_isMin_le π
  obtain ⟨e⟩ := hQ.nonempty_orderIso_Ici_of_isMin hρ
  -- the parts of the type are the block sizes of the partition `e π`
  rw [← hQ.map_card_parts_eq_type_parts hρπ e (card_fin n), Multiset.card_map]
  exact e.nonempty_orderIso_Ici_fin hρπ

/-- For `n ≠ 0`, if the elements above `π` in `Q n` form the lattice of partitions of `Fin k` with
`k ≠ 0`, then the type of `π` has `k` parts. -/
theorem card_parts_type_eq (hQ : IsExponentialStructure Q) (hn : n ≠ 0) {k : ℕ} (hk : k ≠ 0)
    (e : Set.Ici π ≃o Finpartition (univ : Finset (Fin k))) :
    Multiset.card (hQ.type π).parts = k := by
  obtain ⟨f⟩ := hQ.nonempty_orderIso_Ici π
  have : NeZero k := ⟨hk⟩
  have : NeZero (Multiset.card (hQ.type π).parts) :=
    ⟨fun h => (hQ.type π).parts_ne_zero hn (Multiset.card_eq_zero.1 h)⟩
  simpa using OrderIso.card_eq_of_finpartition univ_nonempty univ_nonempty (f.symm.trans e)

/-- The elements of type `(n)` are the greatest elements of `Q n`. -/
@[simp]
theorem type_eq_indiscrete_iff (hQ : IsExponentialStructure Q) :
    hQ.type π = .indiscrete n ↔ IsTop π := by
  obtain ⟨t, ht⟩ := hQ.exists_isTop n
  obtain ⟨e⟩ := hQ.nonempty_orderIso_Ici π
  rw [← Nat.Partition.card_parts_le_one_iff, ← isExponentialStructure_finpartition.subsingleton_iff,
    ← e.toEquiv.subsingleton_congr, Set.subsingleton_coe, Set.subsingleton_Ici_iff]
  exact ⟨fun h => ht.mono (h (ht π)), IsTop.isMax⟩

/-- The elements of type `(1, …, 1)` are the minimal elements of `Q n`. -/
@[simp]
theorem type_eq_ones_iff (hQ : IsExponentialStructure Q) :
    hQ.type π = Nat.Partition.ones n ↔ IsMin π := by
  obtain ⟨f⟩ := hQ.nonempty_orderIso_Iic (π := π) (Multiset.map_univ_coe _)
  rw [_root_.Nat.Partition.eq_ones_iff, ← Set.subsingleton_Iic_iff, ← Set.subsingleton_coe]
  refine ⟨fun h => ?_, fun _ x hx => ?_⟩
  · have (i : (hQ.type π).parts) : Subsingleton (Q i) :=
      hQ.subsingleton_iff.2 (h i Multiset.coe_mem).le
    exact f.injective.subsingleton
  · rw [← Multiset.map_univ_coe (hQ.type π).parts] at hx
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    have (j : (hQ.type π).parts) : Nonempty (Q j) := ⟨(hQ.exists_isTop j).choose⟩
    have := f.symm.injective.subsingleton
    have := (Function.surjective_eval (β := fun j : (hQ.type π).parts => Q j) i).subsingleton
    exact (hQ.subsingleton_iff.1 this).antisymm ((hQ.type π).parts_pos Multiset.coe_mem)

/-- The number of minimal elements below `π` is the product of the denominators `M(i)` over the
parts `i` of the type of `π`. -/
theorem natCard_isMin_and_le (hQ : IsExponentialStructure Q) (π : Q n) :
    Nat.card {ρ : Q n // IsMin ρ ∧ ρ ≤ π} =
      ((hQ.type π).parts.map (ExponentialStructure.denom Q)).prod := by
  obtain ⟨f⟩ := hQ.nonempty_orderIso_Iic (π := π) (Multiset.map_univ_coe _)
  rw [f.natCard_isMin_and_le_eq_prod, ← Multiset.map_univ, prod_map_val]
  simp only [ExponentialStructure.denom_def]

end IsExponentialStructure

end TauCeti

/-- In the exponential structure of partition lattices, the type of a set partition consists of its
block sizes. -/
@[simp]
theorem Finpartition.parts_type_finpartition {n : ℕ} (σ : Finpartition (univ : Finset (Fin n))) :
    (TauCeti.isExponentialStructure_finpartition.type σ).parts = σ.parts.val.map card :=
  ((σ.nonempty_orderIso_Iic_pi_iff (card_fin n) _).1
    (TauCeti.isExponentialStructure_finpartition.type_eq_iff.1 rfl)).symm
