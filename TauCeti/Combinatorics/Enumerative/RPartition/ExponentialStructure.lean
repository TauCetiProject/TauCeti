/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialStructure.Type
public import TauCeti.Combinatorics.Enumerative.RPartition.Minimal

import TauCeti.Order.Chain
import TauCeti.Order.Chain.Maximal
import TauCeti.Order.Flag.Basic
import TauCeti.Order.Partition.Fin
import TauCeti.Order.Partition.MaxChain
import TauCeti.Order.Pi

/-!
# The exponential structure of r-partitions

For positive `r`, a minimal `r`-partition matches the points of the `r` copies of a finite set `α`.
Once this matching is fixed, a coarsening is determined by what it does on any one copy.
In fact `TauCeti.RPartition.slicePartitionOrderIso` identifies the coarsenings with all
partitions of `α`, by taking the slice partition. Thus each maximal chain of `r`-partitions
of a nonempty set has as many elements as the set, and the sizes of the parts seen in
the upper interval are precisely the slice sizes.

`TauCeti.isExponentialStructure_rPartition` gives Stanley's exponential
structure on the `r`-partitions of `Fin n`. Its denominator is `n! ^ (r - 1)`, so the
normalizing factor `n! M(n)` in the exponential formula is `n! ^ r`. The type of an `r`-partition
consists of the block sizes of any one of its slice partitions
(`TauCeti.RPartition.parts_type_rPartition`), so in that formula the weight of an `r`-partition is
a product over its parts `B` of a function of the common size of the slices of `B`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Example 5.5.2(d).
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978),
  Example 2.5.
* Colin Defant, `EnumerativeCombinatorics/ExponentialFormula/RPartition.lean` and
  `RPartitionBasic.lean`, in Axiom Math's formalization of Stanley's book (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The counterparts of the exponential structure,
  denominator and type theorems are `EnumerativeCombinatorics.isExponentialStructure_rPartition`,
  `EnumerativeCombinatorics.denomSeq_rPartition` and
  `EnumerativeCombinatorics.expType_rPartition`. Here the chain count and the type use
  `TauCeti.RPartition.slicePartitionOrderIso` to map the `r`-partitions above a minimal one
  directly to partitions of `α`.
* The proof of `TauCeti.isExponentialStructure_rPartition` follows
  `TauCeti.isExponentialStructure_finpartition`, using slice sizes in place of part sizes.
-/

public section

open Finset TauCeti

/-- Every maximal chain of `r`-partitions of a nonempty finite set has as many elements as
the set, provided `r` is positive. -/
theorem IsMaxChain.ncard_eq_card_of_rPartition {r : ℕ} [NeZero r] {α : Type*}
    [Fintype α] [DecidableEq α] [Nonempty α] {C : Set (RPartition r α)}
    (hC : IsMaxChain (· ≤ ·) C) : C.ncard = Fintype.card α := by
  obtain ⟨ρ, hρ⟩ := hC.isChain.exists_isLeast C.toFinite ⟨⊤, hC.top_mem⟩
  let e := RPartition.slicePartitionOrderIso (hC.isMin_of_isLeast hρ) 0
  -- The whole chain lies above ρ, so restriction retains every member.
  have hD := ((Flag.ofIsMaxChain C hC).restrict (Set.Ici ρ)
    fun _ _ _ hx hn => (hn (hρ.2 hx)).elim).maxChain
  rw [Flag.coe_restrict, Flag.coe_ofIsMaxChain] at hD
  have hsub : C ⊆ Set.range (Subtype.val : Set.Ici ρ → RPartition r α) :=
    fun π hπ => ⟨⟨π, hρ.2 hπ⟩, rfl⟩
  rw [← Set.ncard_preimage_of_injective_subset_range Subtype.val_injective hsub,
    ← Set.ncard_image_of_injective _ e.injective,
    (hD.image e).ncard_eq_card_of_finpartition univ_nonempty, card_univ]

namespace TauCeti

/-- **Stanley's Example 5.5.2(d)**. For positive `r`, the `r`-partitions of `Fin n` ordered
by refinement form an exponential structure. -/
theorem isExponentialStructure_rPartition (r : ℕ) [NeZero r] :
    IsExponentialStructure fun n => RPartition r (Fin n) := by
  refine isExponentialStructure_iff.2 ⟨fun _ => inferInstance, ?_, fun _ => ⟨⊤, isTop_top⟩,
    fun n hn C hC => ?_, fun n π => ?_, fun n π => ?_⟩
  · have := Finpartition.subsingleton_of_card_le_one
      (s := (univ : Finset (Fin r × Fin 0))) (by simp)
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⊤⟩⟩
  · have : NeZero n := ⟨hn⟩
    rw [hC.ncard_eq_card_of_rPartition, Fintype.card_fin]
  · obtain ⟨e⟩ := π.val.nonempty_orderIso_Ici_fin
    exact ⟨_, ⟨π.iciOrderIso.trans e⟩⟩
  · -- Index the factors by the parts, with sizes read off in slice zero.
    obtain ⟨e⟩ := π.nonempty_orderIso_Iic 0
    let f := π.val.parts.equivFin.symm
    refine ⟨_, fun j => #((f j).val.prodSlice 0),
      fun j => card_pos.2 (π.property.prodSlice_nonempty (f j).property 0), ?_,
      ⟨e.trans (.piCongrLeft' _ π.val.parts.equivFin)⟩⟩
    rw [Equiv.sum_comp f fun B : π.val.parts => #(B.val.prodSlice 0),
      sum_coe_sort π.val.parts (fun B => #(B.prodSlice 0)), π.val.sum_card_prodSlice_parts,
      prodSlice_univ, card_fin]

/-- The positivity condition in Stanley's example is necessary. With zero copies, even at
size two the poset has just one element. -/
@[simp]
theorem isExponentialStructure_rPartition_iff (r : ℕ) :
    (IsExponentialStructure fun n => RPartition r (Fin n)) ↔ r ≠ 0 := by
  refine ⟨fun h hr => ?_, fun hr => have : NeZero r := ⟨hr⟩; isExponentialStructure_rPartition r⟩
  subst r
  have := Finpartition.subsingleton_of_card_le_one
    (s := (univ : Finset (Fin 0 × Fin 2))) (by simp)
  obtain ⟨C, -⟩ := Flag.exists_mem (⊤ : RPartition 0 (Fin 2))
  have hc := Set.ncard_le_one_of_subsingleton (C : Set (RPartition 0 (Fin 2)))
  rw [h.ncard_of_isMaxChain (by decide : 2 ≠ 0) C.maxChain] at hc
  exact absurd hc (by decide)

/-- The denominator of the `r`-partitions at size `n` counts the matchings of the other
copies of `Fin n` with the first. For zero copies the count is also one. -/
@[simp]
theorem ExponentialStructure.denom_rPartition (r n : ℕ) :
    denom (fun k => RPartition r (Fin k)) n = n.factorial ^ (r - 1) := by
  rw [denom_def, RPartition.natCard_isMin, Fintype.card_fin]

namespace RPartition

variable {r n : ℕ} [NeZero r]

/-- **The type of an `r`-partition** consists of the block sizes of any one of its slice partitions.
By `TauCeti.RPartition.map_card_parts_slicePartition` these are the sizes of the `j`-th slices of
its parts. -/
theorem parts_type_rPartition (π : RPartition r (Fin n)) (j : Fin r) :
    ((isExponentialStructure_rPartition r).type π).parts =
      (π.slicePartition j).parts.val.map card := by
  obtain ⟨ρ, hρ, hρπ⟩ := (isExponentialStructure_rPartition r).exists_isMin_le π
  rw [← (isExponentialStructure_rPartition r).map_card_parts_eq_type_parts hρπ
    (slicePartitionOrderIso hρ j) (card_fin n), slicePartitionOrderIso_apply]

/-- The type of an `r`-partition has as many parts as the `r`-partition. -/
@[simp]
theorem card_parts_type_rPartition (π : RPartition r (Fin n)) :
    Multiset.card ((isExponentialStructure_rPartition r).type π).parts = #π.val.parts := by
  rw [π.parts_type_rPartition 0, Multiset.card_map, card_val, card_parts_slicePartition]

end RPartition

end TauCeti
