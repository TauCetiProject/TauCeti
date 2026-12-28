/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.GroupTheory.Perm.FiberSubgroup
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.Order.Partition.Finpartition
import TauCeti.RepresentationTheory.Symmetric.ClassSize

/-!
# Counting permutations with prescribed cycles

A finite type with `n` points has `(n - 1)!` permutations with at most one cycle. Hence, for a map
`f : α → ι` of finite types, the permutations of `α` whose cycles, fixed points included, are the
nonempty fibres of `f` number `∏ i, (#(f ⁻¹ {i}) - 1)!`: such a permutation preserves the fibres of
`f`, so it is a family of permutations of the fibres
(`TauCeti.fiberSubgroupMulEquivPiPerm`), each of them with at most one cycle. Applied to the map
sending a point to its part, this counts the permutations whose cycles are the parts of a finite
partition `P` as `∏ B ∈ P.parts, (#B - 1)!`.

The last count turns a sum over permutations of a function of the cycle lengths into a sum over set
partitions of a function of the block sizes, which is how the exponential formula applies to
permutations.

## Main results

* `TauCeti.natCard_perm_forall_sameCycle`: the permutations with at most one cycle.
* `TauCeti.natCard_perm_sameCycle_eq_prod_factorial_fiber`: the permutations whose cycles are
  the nonempty fibres of a map.
* `Finpartition.natCard_perm_sameCycle_eq_prod_factorial`: the permutations whose cycles are the
  parts of a finite partition.

## References

* R. P. Stanley, *Enumerative Combinatorics*, vol. 2, Cambridge University Press, 1999, §5.1, the
  derivation of Corollary 5.1.8, p. 6.
* C. Defant, AxiomMath/EnumerativeCombinatorics (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/ExponentialFormula/PermutationFormula.lean`, from which the counts are
  adapted.
-/

public section

open Equiv Equiv.Perm Finset

open scoped Nat

namespace TauCeti

/-- A finite type with `n` points has `(n - 1)!` permutations any two of whose points lie on a
common cycle. For `n ≤ 1` the only permutation is the identity, and `(n - 1)! = 1`. -/
theorem natCard_perm_forall_sameCycle (α : Type*) [Finite α] :
    Nat.card {σ : Perm α // ∀ x y, σ.SameCycle x y} = (Nat.card α - 1)! := by
  classical
  cases nonempty_fintype α
  rw [Nat.card_eq_fintype_card (α := α), ← card_partition_indiscrete]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun σ => ?_)
  rw [Nat.Partition.ext_iff, ← fullCycleType_def]
  rcases isEmpty_or_nonempty α with h | h
  · simp [Nat.Partition.indiscrete, Multiset.filter_singleton]
  · rw [Nat.Partition.indiscrete_parts Fintype.card_ne_zero, fullCycleType_eq_singleton_iff]
    exact ⟨fun hσ => ⟨⟨Classical.arbitrary α, hσ _⟩, rfl⟩,
      fun ⟨⟨x, hx⟩, _⟩ y z => (hx y).symm.trans (hx z)⟩

/-- The permutations of a finite type `α` whose cycles, fixed points included, are the nonempty
fibres of `f : α → ι` number `∏ i, (nᵢ - 1)!`, where `nᵢ` is the number of points of the fibre
over `i`. An empty fibre contributes the factor `(0 - 1)! = 1`. -/
theorem natCard_perm_sameCycle_eq_prod_factorial_fiber {α ι : Type*} [Finite α] [Fintype ι]
    (f : α → ι) :
    Nat.card {σ : Perm α // ∀ x y, σ.SameCycle x y ↔ f x = f y} =
      ∏ i, (Nat.card {a // f a = i} - 1)! := by
  -- Such a permutation preserves the fibres of `f`, and has at most one cycle on each of them.
  have hmem {σ : Perm α} (hσ : ∀ x y, σ.SameCycle x y ↔ f x = f y) : σ ∈ fiberSubgroup f :=
    mem_fiberSubgroup.2 fun x => ((hσ x (σ x)).1 (SameCycle.refl σ x).apply_right).symm
  have hiff (σ : fiberSubgroup f) : (∀ x y, (σ : Perm α).SameCycle x y ↔ f x = f y) ↔
      ∀ i x y, (fiberSubgroupMulEquivPiPerm f σ i).SameCycle x y := by
    simp only [sameCycle_fiberSubgroupMulEquivPiPerm_iff]
    refine ⟨fun h i x y => (h x y).2 (x.property.trans y.property.symm), fun h x y => ⟨?_, ?_⟩⟩
    · rintro ⟨k, rfl⟩
      exact (mem_fiberSubgroup.1 (σ ^ k).property x).symm
    · exact fun hxy => h (f y) ⟨x, hxy⟩ ⟨y, rfl⟩
  calc Nat.card {σ : Perm α // ∀ x y, σ.SameCycle x y ↔ f x = f y}
      = Nat.card {σ : fiberSubgroup f // ∀ x y, (σ : Perm α).SameCycle x y ↔ f x = f y} :=
        Nat.card_congr (Equiv.subtypeSubtypeEquivSubtype hmem).symm
    _ = Nat.card {τ : ∀ i, Perm {a // f a = i} // ∀ i x y, (τ i).SameCycle x y} :=
        Nat.card_congr ((fiberSubgroupMulEquivPiPerm f).toEquiv.subtypeEquiv hiff)
    _ = ∏ i, (Nat.card {a // f a = i} - 1)! := by
        rw [Nat.card_congr (Equiv.subtypePiEquivPi
          (p := fun i (τ : Perm {a // f a = i}) => ∀ x y, τ.SameCycle x y)), Nat.card_pi]
        exact prod_congr rfl fun i _ => natCard_perm_forall_sameCycle _

end TauCeti

/-- **The permutations with prescribed cycles** (Stanley, *Enumerative Combinatorics*, vol. 2,
p. 6). The permutations of a finite type whose cycles, fixed points included, are the parts of `P`
number `∏ B ∈ P.parts, (#B - 1)!`. -/
theorem Finpartition.natCard_perm_sameCycle_eq_prod_factorial {α : Type*} [Fintype α]
    [DecidableEq α] (P : Finpartition (univ : Finset α)) :
    Nat.card {σ : Perm α // ∀ x y, σ.SameCycle x y ↔ ∃ B ∈ P.parts, x ∈ B ∧ y ∈ B} =
      ∏ B ∈ P.parts, (#B - 1)! := by
  have h (x y : α) : (∃ B ∈ P.parts, x ∈ B ∧ y ∈ B) ↔
      P.partOf (mem_univ x) = P.partOf (mem_univ y) := by
    rw [← P.mem_part_iff_exists, P.partOf_eq_iff, coe_partOf]
  simp_rw [h]
  rw [TauCeti.natCard_perm_sameCycle_eq_prod_factorial_fiber, ← prod_coe_sort P.parts]
  refine prod_congr rfl fun B _ => ?_
  simp_rw [P.partOf_eq_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
