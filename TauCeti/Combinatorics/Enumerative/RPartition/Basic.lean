/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Hom.Set
public import TauCeti.Order.Partition.Balanced

/-!
# `r`-partitions

An `r`-partition of a finite type `α` is a partition of `Fin r × α` all of whose parts have slices
of equal size: the `j`-th slice of a part `B` is the set `{x | (j, x) ∈ B}`, for `j : Fin r`. For
each `j` the `j`-th slices of the parts form a partition of `α`. The `r`-partitions are ordered by
refinement. They have a greatest element, and the partitions coarser than an `r`-partition are
`r`-partitions, so the `r`-partitions above `π` are all the partitions of `Fin r × α` above `π`.

As `n` varies, the `r`-partitions of `Fin n` for a fixed `r ≥ 1` are one of the basic examples of an
exponential structure in the sense of Stanley. The irreducible components of a square matrix of
natural numbers, all of whose row and column sums equal the same positive number, form a
`2`-partition of its index type, with their row sets and column sets as slices.

## Main declarations

* `TauCeti.RPartition`: the `r`-partitions of `α`, with a greatest element.
* `TauCeti.RPartition.iciOrderIso`: the `r`-partitions above `π` are all the partitions above `π`.
* `TauCeti.RPartition.slicePartition`: the `j`-th slice partition of `α`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999,
  Example 5.5.2(d).
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978), 73–82,
  Example 2.5.
* The definitions follow `EnumerativeCombinatorics.RPartition` and
  `EnumerativeCombinatorics.RPartition.slicePartition` of
  `EnumerativeCombinatorics/Definitions.lean`. The greatest element and the interval above an
  `r`-partition follow `EnumerativeCombinatorics.RPartition.exists_parts_eq_singleton_univ` and
  `EnumerativeCombinatorics.RPartition.nonempty_orderIso_Icc_top` of
  `EnumerativeCombinatorics/ExponentialFormula/RPartitionBasic.lean`, and
  `TauCeti.RPartition.map_card_parts_slicePartition` follows the end of the proof of
  `EnumerativeCombinatorics.expType_rPartition` of
  `EnumerativeCombinatorics/ExponentialFormula/RPartition.lean`. All are by Colin Defant, in the
  formalization of Stanley's book by Axiom Math (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Finset

namespace TauCeti

/-- The **`r`-partitions** of a finite type `α`: the partitions of `Fin r × α` all of whose parts
have slices of equal size, ordered by refinement. -/
abbrev RPartition (r : ℕ) (α : Type*) [Fintype α] [DecidableEq α] : Type _ :=
  {P : Finpartition (univ : Finset (Fin r × α)) // P.IsBalanced}

namespace RPartition

variable {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α]

/-- The greatest `r`-partition is the coarsest partition of `Fin r × α`. -/
instance instOrderTop : OrderTop (RPartition r α) :=
  Subtype.orderTop Finpartition.isBalanced_top_univ

@[simp, norm_cast]
theorem coe_top :
    ((⊤ : RPartition r α) : Finpartition (univ : Finset (Fin r × α))) = ⊤ :=
  (rfl)

/-- The `r`-partitions coarser than an `r`-partition `π` are all the partitions of `Fin r × α`
coarser than `π`. -/
def iciOrderIso (π : RPartition r α) :
    Set.Ici π ≃o Set.Ici (π : Finpartition (univ : Finset (Fin r × α))) :=
  OrderIso.iciSubtype π fun _ h => π.property.mono h

@[simp]
theorem coe_iciOrderIso_apply (π : RPartition r α) (σ : Set.Ici π) :
    (iciOrderIso π σ : Finpartition (univ : Finset (Fin r × α))) = σ.val.val :=
  OrderIso.iciSubtype_apply_coe ..

@[simp]
theorem coe_iciOrderIso_symm_apply (π : RPartition r α)
    (σ : Set.Ici (π : Finpartition (univ : Finset (Fin r × α)))) :
    (((iciOrderIso π).symm σ : RPartition r α) : Finpartition (univ : Finset (Fin r × α))) = σ :=
  OrderIso.iciSubtype_symm_apply_coe ..

/-- The `j`-th slice partition of an `r`-partition `π` of `α`: the partition of `α` into the `j`-th
slices of the parts of `π`. -/
def slicePartition (π : RPartition r α) (j : Fin r) : Finpartition (univ : Finset α) :=
  (π.val.prodSlice j).copy (prodSlice_univ j)

/-- The parts of the `j`-th slice partition are the `j`-th slices of the parts. -/
theorem parts_slicePartition (π : RPartition r α) (j : Fin r) :
    (π.slicePartition j).parts = π.val.parts.image (·.prodSlice j) := by
  rw [slicePartition, Finpartition.copy_parts, π.property.parts_prodSlice]

/-- The part of the `j`-th slice partition through `x` is the `j`-th slice of the part through
`(j, x)`. -/
@[simp]
theorem part_slicePartition (π : RPartition r α) (j : Fin r) (x : α) :
    (π.slicePartition j).part x = (π.val.part (j, x)).prodSlice j := by
  rw [slicePartition, Finpartition.part_copy, Finpartition.part_prodSlice]

/-- Every slice partition of an `r`-partition `π` has as many parts as `π`. -/
@[simp]
theorem card_parts_slicePartition (π : RPartition r α) (j : Fin r) :
    #(π.slicePartition j).parts = #π.val.parts := by
  rw [slicePartition, Finpartition.copy_parts, π.property.card_parts_prodSlice]

/-- The sizes of the parts of any slice partition of an `r`-partition `π` are the common sizes of
the slices of the parts of `π`. -/
theorem map_card_parts_slicePartition (π : RPartition r α) (i j : Fin r) :
    (π.slicePartition i).parts.val.map card = π.val.parts.val.map fun B => #(B.prodSlice j) := by
  rw [slicePartition, Finpartition.copy_parts, π.property.map_card_parts_prodSlice i j]

/-- Taking the `j`-th slice partition is monotone for refinement. -/
@[gcongr]
theorem slicePartition_mono {π σ : RPartition r α} (h : π ≤ σ) (j : Fin r) :
    π.slicePartition j ≤ σ.slicePartition j := by
  simpa only [slicePartition, Finpartition.le_def, Finpartition.copy_parts] using
    Finpartition.prodSlice_mono (Subtype.coe_le_coe.2 h) j

/-- The slice partitions of the greatest `r`-partition are the coarsest partitions of `α`. -/
@[simp]
theorem slicePartition_top (j : Fin r) : (⊤ : RPartition r α).slicePartition j = ⊤ := by
  rw [slicePartition, coe_top, Finpartition.prodSlice_top, Finpartition.copy_top]

end RPartition

end TauCeti
