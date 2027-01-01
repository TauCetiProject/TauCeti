/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Combinatorics.Enumerative.Bell
public import TauCeti.Combinatorics.Enumerative.ExponentialStructure.Type

import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Combinatorics.Enumerative.Bell.Finpartition

/-!
# Counting the elements of an exponential structure

Let `Q` be an exponential structure. This file counts the elements of `Q n` with a given type
(`TauCeti.IsExponentialStructure.type`).

The count compares `Q n` with the lattice `Π_n` of partitions of `Fin n`. For a minimal `ρ` in
`Q n`, an isomorphism from the elements above `ρ` onto `Π_n` turns types into block sizes. So the
number of pairs `ρ ≤ π` with `ρ` minimal and `π` of type `p` is the number `M(n)` of minimal
elements times the number of set partitions with block sizes `p`. It is also the number of elements
of type `p` times `∏ M(i)`, because `∏ M(i)` minimal elements lie below each of them.

## Main results

* `TauCeti.IsExponentialStructure.natCard_type_eq_mul_prod_denom`,
  `TauCeti.IsExponentialStructure.natCard_type_eq_mul_eq_factorial_mul_denom`: the number of
  elements of type `p`.
* `TauCeti.IsExponentialStructure.one_div_denom_smul_sum_type_eq_sum_partition`: the sum over `Q n`
  of any weight that depends only on the type, as a sum over the partitions of `n`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Lemma 5.5.3.
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978), 73–82,
  Lemma 3.1.
* The counts are adapted from `IsExponentialStructure.card_expType_Ici_eq_card_blockType` and
  `IsExponentialStructure.ncard_expType_mul_prod` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureFormula.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The sum over types
  `one_div_denom_smul_sum_type_eq_sum_partition` generalizes a step in the proof of
  `IsExponentialStructure.denomEGF_eq_subst` in the same file.
-/

public section

open Finset
open scoped Nat

namespace TauCeti

namespace IsExponentialStructure

open ExponentialStructure

variable {Q : ℕ → Type*} [∀ n, PartialOrder (Q n)] {n : ℕ} {ρ : Q n}

/-- Let `ρ` be a minimal element of `Q n` and let `p` be a partition of `n`. The number of elements
above `ρ` of type `p` is the number `Multiset.bell p.parts` of partitions of `Fin n` with block
sizes `p`. -/
theorem natCard_le_and_type_eq (hQ : IsExponentialStructure Q) (hρ : IsMin ρ) (p : n.Partition) :
    Nat.card {π : Q n // ρ ≤ π ∧ hQ.type π = p} = p.parts.bell := by
  obtain ⟨e⟩ := hQ.nonempty_orderIso_Ici_of_isMin hρ
  have hp : 0 ∉ p.parts := fun h => (p.parts_pos h).ne rfl
  rw [← Finpartition.card_filter_map_card_parts_eq_bell (univ : Finset (Fin n)) hp
    (p.parts_sum.trans (card_fin n).symm), ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr <| (Equiv.subtypeSubtypeEquivSubtypeInter (ρ ≤ ·) _).symm.trans <|
    e.toEquiv.subtypeEquiv fun π => ?_
  rw [Nat.Partition.ext_iff, ← hQ.map_card_parts_eq_type_parts π.property e (card_fin n),
    Subtype.coe_eta, OrderIso.coe_toEquiv]

/-- **The number of elements of a given type**, in terms of set partitions. Let `p` be a partition
of `n`, and let `N` be the number of elements of `Q n` of type `p`. Then `N * ∏ M(i)`, with the
product over the parts `i` of `p`, is `M(n)` times the number of partitions of `Fin n` with block
sizes `p`. -/
theorem natCard_type_eq_mul_prod_denom (hQ : IsExponentialStructure Q) (p : n.Partition) :
    Nat.card {π : Q n // hQ.type π = p} * (p.parts.map (denom Q)).prod =
      denom Q n * p.parts.bell := by
  classical
  have := hQ.finite n
  have := Fintype.ofFinite (Q n)
  rw [denom_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
    Fintype.card_subtype]
  refine (card_mul_eq_card_mul (· ≤ ·) (fun ρ hρ => ?_) fun π hπ => ?_).symm
  · rw [← hQ.natCard_le_and_type_eq (mem_filter.1 hρ).2 p, Nat.card_eq_fintype_card,
      Fintype.card_subtype, bipartiteAbove, filter_filter]
    simp only [and_comm]
  · rw [bipartiteBelow, filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      hQ.natCard_isMin_and_le, (mem_filter.1 hπ).2]

/-- **The number of elements of a given type** (Stanley, *Enumerative Combinatorics*, vol. 2,
Lemma 5.5.3). Let the partition `p` of `n` have `a i` parts equal to `i`. If `N` elements of `Q n`
have type `p`, then `N * ∏ i, i! ^ a i * M(i) ^ a i * (a i)! = n! * M(n)`. The product of the
`i! ^ a i * M(i) ^ a i` is written as a product over the parts of `p`. -/
theorem natCard_type_eq_mul_eq_factorial_mul_denom (hQ : IsExponentialStructure Q)
    (p : n.Partition) :
    Nat.card {π : Q n // hQ.type π = p} *
        ((p.parts.map fun i => i ! * denom Q i).prod * ∏ i ∈ p.parts.toFinset, (p.parts.count i)!) =
      n ! * denom Q n := by
  have hbell := p.parts.bell_mul_eq
  rw [erase_eq_of_notMem fun h => (p.parts_pos (Multiset.mem_toFinset.1 h)).ne rfl,
    p.parts_sum] at hbell
  rw [Multiset.prod_map_mul, ← hbell]
  linear_combination ((p.parts.map (· !)).prod * ∏ i ∈ p.parts.toFinset, (p.parts.count i)!) *
    hQ.natCard_type_eq_mul_prod_denom p

/-- Let the weights `G p` lie in a `ℚ`-module. The sum over `Q n` of the weights of the types,
divided by `M(n)`, is the sum over the partitions `p` of `n` of `G p / ∏ M(i)` times the number of
partitions of `Fin n` with block sizes `p`. The product is over the parts `i` of `p`. -/
theorem one_div_denom_smul_sum_type_eq_sum_partition {V : Type*} [AddCommMonoid V] [Module ℚ V]
    (hQ : IsExponentialStructure Q) [Fintype (Q n)] (G : n.Partition → V) :
    (1 / denom Q n : ℚ) • ∑ π : Q n, G (hQ.type π) =
      ∑ p : n.Partition, p.parts.bell • (1 / (p.parts.map (denom Q)).prod : ℚ) • G p := by
  classical
  rw [← sum_card_filter_nsmul_eq_sum_comp (g := hQ.type) (fun _ _ => mem_univ _) G, smul_sum]
  refine sum_congr rfl fun p _ => ?_
  have hN := hQ.natCard_type_eq_mul_prod_denom p
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hN
  have hM : (denom Q n : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (denom_pos hQ n).ne'
  have hP : ((p.parts.map (denom Q)).prod : ℚ) ≠ 0 := Nat.cast_ne_zero.2 <|
    Multiset.prod_ne_zero fun h => by
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h
      exact (denom_pos hQ i).ne' hi
  have key : (1 / denom Q n : ℚ) * #{π | hQ.type π = p} =
      p.parts.bell * (1 / (p.parts.map (denom Q)).prod) := by
    field_simp
    exact_mod_cast hN
  simpa only [mul_smul, Nat.cast_smul_eq_nsmul] using congrArg (· • G p) key

end IsExponentialStructure

end TauCeti
