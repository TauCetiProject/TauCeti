/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.RPartition.Basic

/-!
# `2`-partitions as partitions of a disjoint union

A `2`-partition of a finite type `α` is a partition of `Fin 2 × α` all of whose parts have two
slices of the same size. The two copies of `α` in `Fin 2 × α` are also the two summands of `α ⊕ α`,
so a `2`-partition of `α` is the same as a partition of `α ⊕ α` each part of which has as many
points in the first summand as in the second. The second form is the one in which the rows and
columns of a square matrix are partitioned together; this file gives the isomorphism between the
two.

## Main declarations

* `TauCeti.RPartition.sumOrderIso`: the isomorphism, for the refinement order.
* `TauCeti.RPartition.parts_sumOrderIso`, `TauCeti.RPartition.parts_sumOrderIso_symm`: the parts of
  corresponding partitions.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, 2nd edition, Example 5.5.2(d) and the
  discussion preceding Proposition 5.5.8, where the pairs of a set of rows and a set of columns are
  turned into the blocks of a `2`-partition.
-/

public section

open Finset

namespace TauCeti.RPartition

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The `2`-partitions of `α` are the partitions of `α ⊕ α` each part of which has as many points in
the first summand as in the second. The slices of a part of the `2`-partition at `0` and at `1` are
the sets of the points of the corresponding part in the two summands. -/
def sumOrderIso : RPartition 2 α ≃o
    {P : Finpartition (univ : Finset (α ⊕ α)) // ∀ B ∈ P.parts, #B.toLeft = #B.toRight} :=
  (Finpartition.comapOrderIso ((sumEquivProdFinTwo α).trans (Equiv.prodComm α (Fin 2)))
    (Equiv.injective _).injOn (image_univ_equiv _)).subtypeEquiv fun P => by
      rw [Finpartition.isBalanced_def, Finpartition.parts_comapOrderIso, forall_mem_image]
      simp only [filter_sumEquivProdFinTwo_trans_prodComm_mem, toLeft_disjSum, toRight_disjSum]
      exact forall₂_congr fun B _ => ⟨fun h => h 0 1, fun h => by simp [Fin.forall_fin_two, h]⟩

/-- The parts of the partition of `α ⊕ α` that corresponds to the `2`-partition `π` are the disjoint
unions of the two slices of the parts of `π`. -/
theorem parts_sumOrderIso (π : RPartition 2 α) :
    (sumOrderIso π).val.parts =
      π.val.parts.image fun B => (B.prodSlice 0).disjSum (B.prodSlice 1) := by
  rw [sumOrderIso, OrderIso.subtypeEquiv_apply_coe, Finpartition.parts_comapOrderIso]
  simp only [filter_sumEquivProdFinTwo_trans_prodComm_mem]

/-- The parts of the `2`-partition that corresponds to the partition `P` of `α ⊕ α` are the sets
`{0} × S ∪ {1} × T`, where `S` and `T` are the sets of the points of a part of `P` in the two
summands. -/
theorem parts_sumOrderIso_symm
    (P : {P : Finpartition (univ : Finset (α ⊕ α)) // ∀ B ∈ P.parts, #B.toLeft = #B.toRight}) :
    (sumOrderIso.symm P).val.parts = P.val.parts.image fun B =>
      B.toLeft.map (Function.Embedding.sectR 0 α) ∪
        B.toRight.map (Function.Embedding.sectR 1 α) := by
  rw [sumOrderIso, OrderIso.subtypeEquiv_symm_apply_coe, Finpartition.parts_comapOrderIso_symm]
  exact image_congr fun B _ => image_sumEquivProdFinTwo_trans_prodComm B

/-- A set of pairs is a part of the `2`-partition that corresponds to the partition `P` of `α ⊕ α`
exactly when the disjoint union of its two slices is a part of `P`. -/
@[simp]
theorem mem_parts_sumOrderIso_symm
    {P : {P : Finpartition (univ : Finset (α ⊕ α)) // ∀ B ∈ P.parts, #B.toLeft = #B.toRight}}
    {B : Finset (Fin 2 × α)} :
    B ∈ (sumOrderIso.symm P).val.parts ↔
      (B.prodSlice 0).disjSum (B.prodSlice 1) ∈ P.val.parts := by
  obtain ⟨π, rfl⟩ := sumOrderIso.surjective P
  rw [OrderIso.symm_apply_apply, parts_sumOrderIso, disjSum_prodSlice_injective.mem_finset_image]

/-- A subset of `α ⊕ α` is a part of the partition that corresponds to the `2`-partition `π` exactly
when `{0} × S ∪ {1} × T` is a part of `π`, where `S` and `T` are the sets of its points in the two
summands. -/
@[simp]
theorem mem_parts_sumOrderIso {π : RPartition 2 α} {B : Finset (α ⊕ α)} :
    B ∈ (sumOrderIso π).val.parts ↔
      B.toLeft.map (Function.Embedding.sectR 0 α) ∪ B.toRight.map (Function.Embedding.sectR 1 α) ∈
        π.val.parts := by
  obtain ⟨P, rfl⟩ := sumOrderIso.symm.surjective π
  simp [toLeft_disjSum_toRight]

/-- A product over the parts of the partition of `α ⊕ α` that corresponds to `π` is a product over
the parts of `π`. -/
theorem prod_parts_sumOrderIso {M : Type*} [CommMonoid M] (π : RPartition 2 α)
    (w : Finset (α ⊕ α) → M) :
    ∏ B ∈ (sumOrderIso π).val.parts, w B =
      ∏ B ∈ π.val.parts, w ((B.prodSlice 0).disjSum (B.prodSlice 1)) := by
  rw [parts_sumOrderIso, prod_image disjSum_prodSlice_injective.injOn]

end TauCeti.RPartition
