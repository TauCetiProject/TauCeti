/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

import Mathlib.Basic.Rel.Cover
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Large subsets whose quotients avoid a symmetric set

Let `L` be a finite subset of a group closed under inversion. A subset `J` of a finite set `A`
whose quotients `x / y`, for distinct `x, y ∈ J`, all lie outside `L` can be chosen with
`#A ≤ #J · (#L + 1)`: take `J` maximal, which makes it a cover of `A` for the relation
`x / y ∈ L ∪ {1}` (Mathlib's `SetRel.IsCover.of_maximal_isSeparated`), so `A` is covered by
`(L ∪ {1}) · J`.

The additive form, with differences in place of quotients, is the greedy step in the proof of
the bound on weak elements in Tao and Vu's inverse Littlewood–Offord theorem: there `L` is the
set of integers `j` with `j z` close to a progression, and `J ⊆ [-k, k]` has all differences
outside `L`.

## Main results

* `Finset.exists_subset_pairwise_div_notMem_card_le`: the multiplicative form.
* `Finset.exists_subset_pairwise_sub_notMem_card_le`: the additive form.

## References

* T. Tao and V. Vu, *Random matrices: the circular law*, Commun. Contemp. Math. 10 (2008),
  261–307, https://arxiv.org/abs/0708.2895, proof of Lemma 9.1.
-/

public section

open scoped Pointwise SetRel

namespace Finset

variable {G : Type*} [Group G]

/-- **Greedy selection of a quotient-avoiding subset.** If a finite set `L` in a group is
closed under inversion, every finite set `A` contains a subset `J` such that `x / y ∉ L` for all
distinct `x, y ∈ J`, and `#A ≤ #J * (#L + 1)`. -/
@[to_additive /-- **Greedy selection of a difference-avoiding subset.** If a finite set `L` in an
additive group is closed under negation, every finite set `A` contains a subset `J` such that
`x - y ∉ L` for all distinct `x, y ∈ J`, and `#A ≤ #J * (#L + 1)`. -/]
theorem exists_subset_pairwise_div_notMem_card_le (A L : Finset G)
    (hL : ∀ x ∈ L, x⁻¹ ∈ L) :
    ∃ J ⊆ A, (J : Set G).Pairwise (fun x y ↦ x / y ∉ L) ∧ #A ≤ #J * (#L + 1) := by
  classical
  -- `x` and `y` are related when `x / y ∈ L ∪ {1}`, a reflexive and symmetric relation.
  let U : SetRel G G := {p | p.1 / p.2 ∈ insert 1 L}
  have hU {x y : G} : x ~[U] y ↔ x / y ∈ insert 1 L := by rw [Set.mem_ofPred_eq]
  have : U.IsRefl := ⟨fun x ↦ hU.2 (by simp)⟩
  have : U.IsSymm := ⟨fun x y h ↦ hU.2 <| by
    rw [hU, mem_insert, div_eq_one] at h
    rw [mem_insert, div_eq_one]
    exact h.imp Eq.symm fun h ↦ by simpa using hL _ h⟩
  -- A maximal `U`-separated subset of `A` is a `U`-cover of `A`.
  obtain ⟨N, hN⟩ := (A.finite_toSet.finite_subsets.subset
    (t := {N : Set G | N ⊆ A ∧ U.IsSeparated N}) fun _ h ↦ h.1).exists_maximal
    ⟨∅, Set.empty_subset _, SetRel.IsSeparated.empty⟩
  have hcov := SetRel.IsCover.of_maximal_isSeparated hN
  set J := (A.finite_toSet.subset hN.1.1).toFinset
  have hJ : (J : Set G) = N := Set.Finite.coe_toFinset _
  refine ⟨J, by simpa [← coe_subset, hJ] using hN.1.1, ?_, ?_⟩
  · rw [hJ]
    exact hN.1.2.mono' fun x y h hxy ↦ h (hU.2 (mem_insert_of_mem hxy))
  have hAJ : A ⊆ insert 1 L * J := fun a ha ↦ by
    obtain ⟨j, hj, haj⟩ := hcov (mem_coe.2 ha)
    have hjJ : j ∈ J := by rw [← mem_coe, hJ]; exact hj
    simpa using mul_mem_mul (hU.1 haj) hjJ
  calc #A ≤ #(insert 1 L * J) := card_le_card hAJ
    _ ≤ #(insert 1 L) * #J := card_mul_le
    _ ≤ (#L + 1) * #J := Nat.mul_le_mul_right _ (card_insert_le 1 L)
    _ = #J * (#L + 1) := Nat.mul_comm _ _

end Finset
