/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Sum
public import Mathlib.Data.Fintype.Sum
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
* The set of pairs with slices `S` and `T` follows
  `EnumerativeCombinatorics.pairSlice_union_product_zero` and
  `EnumerativeCombinatorics.pairSlice_union_product_one` in
  `EnumerativeCombinatorics/ExponentialFormula/LineSumComponent.lean` of
  <https://github.com/AxiomMath/EnumerativeCombinatorics> (Colin Defant, Apache-2.0, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`).
-/

public section

open Finset

namespace TauCeti.RPartition

variable {α : Type*}

/-- The two summands of `α ⊕ α` as the two copies of `α` in `Fin 2 × α`. -/
private def sumEquivFinTwoProd : α ⊕ α ≃ Fin 2 × α :=
  (Equiv.boolProdEquivSum α).symm.trans (finTwoEquiv.symm.prodCongr (Equiv.refl α))

private theorem sumEquivFinTwoProd_inl (x : α) : sumEquivFinTwoProd (.inl x) = (0, x) := rfl

private theorem sumEquivFinTwoProd_inr (x : α) : sumEquivFinTwoProd (.inr x) = (1, x) := rfl

/-- A set of pairs is determined by the disjoint union of its two slices. -/
private theorem disjSum_prodSlice_injective :
    Function.Injective fun B : Finset (Fin 2 × α) =>
      (B.prodSlice 0).disjSum (B.prodSlice 1) := fun B C h => by
  obtain ⟨h0, h1⟩ := disjSum_inj.1 h
  exact ext_prodSlice (Fin.forall_fin_two.2 ⟨h0, h1⟩)

/-- The points of `α ⊕ α` whose pairs lie in `B` are the disjoint union of the slices of `B`. -/
private theorem filter_sumEquivFinTwoProd_mem [Fintype α] [DecidableEq α] (B : Finset (Fin 2 × α)) :
    ({x | sumEquivFinTwoProd x ∈ B} : Finset (α ⊕ α)) =
      (B.prodSlice 0).disjSum (B.prodSlice 1) := by
  ext (x | x) <;> simp [sumEquivFinTwoProd_inl, sumEquivFinTwoProd_inr]

/-- The pairs of the points of `B` have the two halves of `B` as their slices. -/
private theorem image_sumEquivFinTwoProd [DecidableEq α] (B : Finset (α ⊕ α)) :
    B.image sumEquivFinTwoProd =
      B.toLeft.map (Function.Embedding.sectR 0 α) ∪
        B.toRight.map (Function.Embedding.sectR 1 α) := by
  ext ⟨i, x⟩
  fin_cases i <;> simp [sumEquivFinTwoProd_inl, sumEquivFinTwoProd_inr]

variable [Fintype α] [DecidableEq α]

/-- The `2`-partitions of `α` are the partitions of `α ⊕ α` each part of which has as many points in
the first summand as in the second. The slices of a part of the `2`-partition at `0` and at `1` are
the sets of the points of the corresponding part in the two summands. -/
def sumOrderIso : RPartition 2 α ≃o
    {P : Finpartition (univ : Finset (α ⊕ α)) // ∀ B ∈ P.parts, #B.toLeft = #B.toRight} :=
  (Finpartition.comapOrderIso sumEquivFinTwoProd sumEquivFinTwoProd.injective.injOn
    (image_univ_equiv _)).subtypeEquiv fun P => by
      rw [Finpartition.isBalanced_def, Finpartition.parts_comapOrderIso, forall_mem_image]
      simp only [filter_sumEquivFinTwoProd_mem, toLeft_disjSum, toRight_disjSum]
      exact forall₂_congr fun B _ => ⟨fun h => h 0 1, fun h => by simp [Fin.forall_fin_two, h]⟩

/-- The parts of the partition of `α ⊕ α` that corresponds to the `2`-partition `π` are the disjoint
unions of the two slices of the parts of `π`. -/
theorem parts_sumOrderIso (π : RPartition 2 α) :
    (sumOrderIso π).val.parts =
      π.val.parts.image fun B => (B.prodSlice 0).disjSum (B.prodSlice 1) := by
  rw [sumOrderIso, OrderIso.subtypeEquiv_apply_coe, Finpartition.parts_comapOrderIso]
  simp only [filter_sumEquivFinTwoProd_mem]

/-- The parts of the `2`-partition that corresponds to the partition `P` of `α ⊕ α` are the sets
`{0} × S ∪ {1} × T`, where `S` and `T` are the sets of the points of a part of `P` in the two
summands. -/
theorem parts_sumOrderIso_symm
    (P : {P : Finpartition (univ : Finset (α ⊕ α)) // ∀ B ∈ P.parts, #B.toLeft = #B.toRight}) :
    (sumOrderIso.symm P).val.parts = P.val.parts.image fun B =>
      B.toLeft.map (Function.Embedding.sectR 0 α) ∪
        B.toRight.map (Function.Embedding.sectR 1 α) := by
  rw [sumOrderIso, OrderIso.subtypeEquiv_symm_apply_coe, Finpartition.parts_comapOrderIso_symm]
  exact image_congr fun B _ => image_sumEquivFinTwoProd B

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
