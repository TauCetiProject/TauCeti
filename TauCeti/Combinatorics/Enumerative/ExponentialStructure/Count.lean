/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Combinatorics.Enumerative.Bell
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Fintype
public import TauCeti.Combinatorics.Enumerative.ExponentialStructure

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Combinatorics.Enumerative.Bell.Finpartition
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Order.Interval.Set.Pi
import TauCeti.Order.Partition.ProductFactors

/-!
# Counting the elements of an exponential structure

Let `Q` be an exponential structure and let `π` be an element of `Q n`. The elements below `π` form
a product `Q_{b_1} × ⋯ × Q_{b_m}` with positive `b_j` and `b_1 + ⋯ + b_m = n`. This file shows that
the numbers `b_j` are determined by `π` up to order, so that they form a partition of `n`, which
Stanley calls the *type* of `π`, and it counts the elements of `Q n` with a given type.

That `π` has the type `p : n.Partition` is expressed by
`Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i))`, where `i` runs over the parts of `p` with their
multiplicities.

The count compares `Q n` with the lattice `Π_n` of partitions of `Fin n`. For a minimal `ρ` in
`Q n`, an isomorphism from the elements above `ρ` onto `Π_n` turns types into block sizes. So the
number of pairs `ρ ≤ π` with `ρ` minimal and `π` of type `p` is the number `M(n)` of minimal
elements times the number of set partitions with block sizes `p`. It is also the number of elements
of type `p` times `∏ M(i)`, because `∏ M(i)` minimal elements lie below each of them.

## Main results

* `TauCeti.IsExponentialStructure.map_card_parts_eq`: if the elements below `π` form the product of
  the `Q i` over the parts `i` of `p`, then every isomorphism from the elements above a minimal
  `ρ ≤ π` onto the lattice of partitions of a set with `n` elements sends `π` to a set partition
  with block sizes `p`. `TauCeti.IsExponentialStructure.nonempty_orderIso_Iic_iff` is the
  equivalence.
* `TauCeti.IsExponentialStructure.existsUnique_nonempty_orderIso_Iic`: there is exactly one such
  partition `p` of `n`: the type is well defined.
* `TauCeti.IsExponentialStructure.natCard_nonempty_orderIso_Iic_mul_prod_denom`,
  `TauCeti.IsExponentialStructure.natCard_nonempty_orderIso_Iic_mul_eq_factorial_mul_denom`: the
  number of elements of type `p`.
* `TauCeti.IsExponentialStructure.one_div_denom_smul_sum_eq_sum_partition`: the sum over `Q n`
  of any weight that depends only on the type, as a sum over the partitions of `n`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 5.5: the discussion after
  Definition 5.5.1, and Lemma 5.5.3.
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978), 73–82, §2 and
  Lemma 3.1.
* The results are adapted from https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant,
  Apache-2.0), commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: `map_card_parts_eq` from
  `IsExponentialStructure.expType_parts_eq_map_card` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureType.lean`, and the counts from
  `IsExponentialStructure.card_expType_Ici_eq_card_blockType` and
  `IsExponentialStructure.ncard_expType_mul_prod` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureFormula.lean`. The sum over types
  `one_div_denom_smul_sum_eq_sum_partition` generalizes a step in the proof of
  `IsExponentialStructure.denomEGF_eq_subst` in the same file. There the type is a function chosen
  on the elements of `Q n`; here the statements refer to the decomposition itself.
-/

public section

open Finset
open scoped Nat

namespace TauCeti

namespace IsExponentialStructure

open ExponentialStructure

variable {Q : ℕ → Type*} [∀ n, PartialOrder (Q n)] {n : ℕ} {π ρ : Q n} {p : n.Partition}

/-- Suppose that the elements below `π` form the product of the `Q i` over the parts `i` of the
partition `p` of `n`. Then every isomorphism `e` from the elements above a minimal `ρ ≤ π` onto the
lattice of partitions of a finite set with `n` elements sends `π` to a partition whose block sizes
are the parts of `p`. -/
theorem map_card_parts_eq {β : Type*} [DecidableEq β] {s : Finset β}
    (hQ : IsExponentialStructure Q) (hρ : IsMin ρ) (hρπ : ρ ≤ π)
    (e : Set.Ici ρ ≃o Finpartition s) (hs : #s = n)
    (f : Set.Iic π ≃o ((i : p.parts) → Q i)) :
    (e ⟨π, hρπ⟩).parts.val.map card = p.parts :=
  (e.nonempty_orderIso_Icc_pi_iff hρπ hs p).1 <|
    f.nonempty_orderIso_Icc_pi_of_isMin hρ hρπ fun _ _ hσ => hQ.nonempty_orderIso_Ici_of_isMin hσ

/-- In an exponential structure, the elements below `π` in `Q n` form the product of the `Q i` over
the parts `i` of some partition of `n`. -/
theorem exists_nonempty_orderIso_Iic (hQ : IsExponentialStructure Q) (π : Q n) :
    ∃ p : n.Partition, Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) := by
  obtain ⟨-, -, -, -, -, hlower⟩ := isExponentialStructure_iff.1 hQ
  obtain ⟨m, b, hb, hsum, ⟨f⟩⟩ := hlower n π
  obtain ⟨p, hp⟩ : ∃ p : n.Partition, univ.val.map b = p.parts :=
    ⟨⟨univ.val.map b, by simpa using hb, by simpa only [sum_map_val] using hsum⟩, rfl⟩
  obtain ⟨σ, rfl⟩ :=
    Function.exists_equiv_of_map_univ_eq (hp.trans (Multiset.map_univ_coe p.parts).symm)
  exact ⟨p, ⟨f.trans (OrderIso.piCongrLeft' (fun i : p.parts => Q i) σ.symm).symm⟩⟩

/-- Let `e` be an isomorphism from the elements above a minimal `ρ ≤ π` onto the lattice of
partitions of a finite set with `n` elements. The elements below `π` form the product of the `Q i`
over the parts `i` of the partition `p` of `n` exactly when `p` consists of the block sizes of
`e π`. -/
theorem nonempty_orderIso_Iic_iff {β : Type*} [DecidableEq β] {s : Finset β}
    (hQ : IsExponentialStructure Q) (hρ : IsMin ρ) (hρπ : ρ ≤ π)
    (e : Set.Ici ρ ≃o Finpartition s) (hs : #s = n) :
    Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) ↔
      (e ⟨π, hρπ⟩).parts.val.map card = p.parts := by
  refine ⟨fun ⟨f⟩ => hQ.map_card_parts_eq hρ hρπ e hs f, fun h => ?_⟩
  obtain ⟨q, ⟨f⟩⟩ := hQ.exists_nonempty_orderIso_Iic π
  obtain rfl : q = p := Nat.Partition.ext ((hQ.map_card_parts_eq hρ hρπ e hs f).symm.trans h)
  exact ⟨f⟩

/-- **The type is well defined.** For every element `π` of the member `Q n` of an exponential
structure there is exactly one partition `p` of `n` such that the elements below `π` form the
product of the `Q i` over the parts `i` of `p`. -/
theorem existsUnique_nonempty_orderIso_Iic (hQ : IsExponentialStructure Q) (π : Q n) :
    ∃! p : n.Partition, Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) := by
  have := hQ.finite n
  obtain ⟨ρ, hρπ, hρ⟩ := Finite.exists_le_minimal (p := fun _ : Q n => True) (a := π) trivial
  obtain ⟨e⟩ := hQ.nonempty_orderIso_Ici_of_isMin (minimal_true.1 hρ)
  obtain ⟨p, hp⟩ := hQ.exists_nonempty_orderIso_Iic π
  refine ⟨p, hp, fun q hq => Nat.Partition.ext ?_⟩
  rw [← (hQ.nonempty_orderIso_Iic_iff (minimal_true.1 hρ) hρπ e (card_fin n)).1 hp,
    (hQ.nonempty_orderIso_Iic_iff (minimal_true.1 hρ) hρπ e (card_fin n)).1 hq]

/-- Let `ρ` be a minimal element of `Q n` and let `p` be a partition of `n`. The number of `π` above
`ρ` for which the elements below `π` form the product of the `Q i` over the parts `i` of `p` is the
number `Multiset.bell p.parts` of partitions of `Fin n` with block sizes `p`. -/
theorem natCard_le_and_nonempty_orderIso_Iic (hQ : IsExponentialStructure Q) (hρ : IsMin ρ)
    (p : n.Partition) :
    Nat.card {π : Q n // ρ ≤ π ∧ Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i))} =
      p.parts.bell := by
  obtain ⟨e⟩ := hQ.nonempty_orderIso_Ici_of_isMin hρ
  have hp : 0 ∉ p.parts := fun h => (p.parts_pos h).ne rfl
  rw [← Finpartition.card_filter_map_card_parts_eq_bell (univ : Finset (Fin n)) hp
    (p.parts_sum.trans (card_fin n).symm), ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr <| (Equiv.subtypeSubtypeEquivSubtypeInter (ρ ≤ ·) _).symm.trans <|
    e.toEquiv.subtypeEquiv fun π => hQ.nonempty_orderIso_Iic_iff hρ π.property e (card_fin n)

/-- **The number of elements of a given type**, in terms of set partitions. Let `p` be a partition
of `n`, and let `N` be the number of `π` in `Q n` of type `p`, that is, for which the elements below
`π` form the product of the `Q i` over the parts `i` of `p`. Then `N * ∏ M(i)`, with the product
over the parts `i` of `p`, is `M(n)` times the number of partitions of `Fin n` with block sizes
`p`. -/
theorem natCard_nonempty_orderIso_Iic_mul_prod_denom (hQ : IsExponentialStructure Q)
    (p : n.Partition) :
    Nat.card {π : Q n // Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i))} *
        (p.parts.map (denom Q)).prod = denom Q n * p.parts.bell := by
  classical
  have := hQ.finite n
  have := Fintype.ofFinite (Q n)
  rw [denom_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  refine (card_mul_eq_card_mul (· ≤ ·) (fun ρ hρ => ?_) fun π hπ => ?_).symm
  · rw [← hQ.natCard_le_and_nonempty_orderIso_Iic (mem_filter.1 hρ).2 p,
      Nat.card_eq_fintype_card, Fintype.card_subtype, bipartiteAbove, filter_filter]
    simp only [and_comm]
  · obtain ⟨f⟩ := (mem_filter.1 hπ).2
    rw [bipartiteBelow, filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      f.natCard_isMin_and_le_eq_prod, ← Multiset.map_univ, prod_map_val]
    simp only [denom_def]

/-- **The number of elements of a given type** (Stanley, *Enumerative Combinatorics*, vol. 2,
Lemma 5.5.3). Let the partition `p` of `n` have `a i` parts equal to `i`. If `N` elements `π` of
`Q n` have the type `p`, that is, the elements below `π` form the product of the `Q i` over the
parts `i` of `p`, then `N * ∏ i, i! ^ a i * M(i) ^ a i * (a i)! = n! * M(n)`. The product of the
`i! ^ a i * M(i) ^ a i` is written as a product over the parts of `p`. -/
theorem natCard_nonempty_orderIso_Iic_mul_eq_factorial_mul_denom (hQ : IsExponentialStructure Q)
    (p : n.Partition) :
    Nat.card {π : Q n // Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i))} *
        ((p.parts.map fun i => i ! * denom Q i).prod * ∏ i ∈ p.parts.toFinset, (p.parts.count i)!) =
      n ! * denom Q n := by
  have hbell := p.parts.bell_mul_eq
  rw [erase_eq_of_notMem fun h => (p.parts_pos (Multiset.mem_toFinset.1 h)).ne rfl,
    p.parts_sum] at hbell
  rw [Multiset.prod_map_mul, ← hbell]
  linear_combination ((p.parts.map (· !)).prod * ∏ i ∈ p.parts.toFinset, (p.parts.count i)!) *
    hQ.natCard_nonempty_orderIso_Iic_mul_prod_denom p

/-- Let the weights lie in a `ℚ`-module. If an element of `Q n` of type `p` has the weight `G p`,
then the sum of the weights, divided by `M(n)`, is the sum over the partitions `p` of `n` of
`G p / ∏ M(i)` times the number of partitions of `Fin n` with block sizes `p`. The product is over
the parts `i` of `p`. -/
theorem one_div_denom_smul_sum_eq_sum_partition {V : Type*} [AddCommMonoid V] [Module ℚ V]
    (hQ : IsExponentialStructure Q) [Fintype (Q n)] (w : Q n → V) (G : n.Partition → V)
    (hw : ∀ π, ∃ p : n.Partition,
      Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) ∧ w π = G p) :
    (1 / denom Q n : ℚ) • ∑ π, w π =
      ∑ p : n.Partition, p.parts.bell • (1 / (p.parts.map (denom Q)).prod : ℚ) • G p := by
  classical
  choose t ht hwt using hw
  have hiff (π : Q n) (p : n.Partition) :
      t π = p ↔ Nonempty (Set.Iic π ≃o ((i : p.parts) → Q i)) :=
    ⟨fun h => h ▸ ht π, (hQ.existsUnique_nonempty_orderIso_Iic π).unique (ht π)⟩
  simp_rw [hwt]
  rw [← sum_card_filter_nsmul_eq_sum_comp (g := t) (fun _ _ => mem_univ _) G, smul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hN := hQ.natCard_nonempty_orderIso_Iic_mul_prod_denom p
  simp_rw [← hiff] at hN
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hN
  have hM : (denom Q n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (denom_pos hQ n).ne'
  have hP : ((p.parts.map (denom Q)).prod : ℚ) ≠ 0 := Nat.cast_ne_zero.2 <|
    Multiset.prod_ne_zero fun h => by
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
      exact (denom_pos hQ i).ne' hi
  have key : (1 / denom Q n : ℚ) * #{π | t π = p} =
      p.parts.bell * (1 / (p.parts.map (denom Q)).prod) := by
    field_simp
    exact_mod_cast hN
  simpa only [mul_smul, Nat.cast_smul_eq_nsmul] using congrArg (· • G p) key

end IsExponentialStructure

end TauCeti
