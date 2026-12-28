/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialStructure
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
normalizing factor `n! M(n)` in the exponential formula is `n! ^ r`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Example 5.5.2(d).
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978),
  Example 2.5.
-/

public section

open Finset

namespace TauCeti.RPartition

variable {r : ℕ} {α : Type*} [Fintype α] [DecidableEq α] {ρ π σ : RPartition r α}

/-- For two coarsenings of the same `r`-partition, refinement can be tested on any one slice. -/
theorem slicePartition_le_slicePartition_iff (hπ : ρ ≤ π) (hσ : ρ ≤ σ) (j : Fin r) :
    π.slicePartition j ≤ σ.slicePartition j ↔ π ≤ σ := by
  refine ⟨fun h => ?_, fun h => slicePartition_mono h j⟩
  have hs : π.val.prodSlice j ≤ σ.val.prodSlice j := by
    simpa only [Finpartition.le_def, parts_slicePartition, π.property.parts_prodSlice,
      σ.property.parts_prodSlice] using h
  -- The common refinement makes the meet balanced, so slicing preserves its part count.
  have hb := ρ.property.mono (le_inf (Subtype.coe_le_coe.2 hπ) (Subtype.coe_le_coe.2 hσ))
  apply Subtype.coe_le_coe.1
  apply inf_eq_left.mp
  refine Finpartition.eq_of_le_of_card_parts_le inf_le_left ?_
  rw [← hb.card_parts_prodSlice j, Finpartition.prodSlice_inf, inf_eq_left.mpr hs,
    π.property.card_parts_prodSlice]

/-- Above a minimal `r`-partition, taking the `j`-th slice partition is an order isomorphism
onto the lattice of partitions of `α`. -/
noncomputable def slicePartitionOrderIso (hρ : IsMin ρ) (j : Fin r) :
    Set.Ici ρ ≃o Finpartition (univ : Finset α) := by
  let f : Set.Ici ρ ↪o Finpartition (univ : Finset α) :=
    .ofMapLEIff (fun π => π.val.slicePartition j) fun π σ =>
      slicePartition_le_slicePartition_iff π.property σ.property j
  -- The interval and the target have the same size by relabelling the parts of ρ.
  have hc : #(univ : Finset ρ.val.parts) = #(univ : Finset α) := by
    have := j.neZero
    rw [card_univ, Fintype.card_coe, isMin_iff_card_parts_eq.1 hρ, card_univ]
  let e := (ρ.iciOrderIso.trans ρ.val.iciOrderIso).trans
    (Finpartition.congr (equivOfCardEq hc))
  exact RelIso.ofSurjective f (f.injective.surjective_of_finite e.toEquiv)

@[simp]
theorem slicePartitionOrderIso_apply (hρ : IsMin ρ) (j : Fin r) (π : Set.Ici ρ) :
    slicePartitionOrderIso hρ j π = π.val.slicePartition j :=
  (rfl)

/-- The unique coarsening of a minimal `r`-partition with prescribed slice partition `P`
has `P` as its `j`-th slice partition. -/
@[simp]
theorem slicePartition_slicePartitionOrderIso_symm (hρ : IsMin ρ) (j : Fin r)
    (P : Finpartition (univ : Finset α)) :
    ((slicePartitionOrderIso hρ j).symm P).val.slicePartition j = P := by
  rw [← slicePartitionOrderIso_apply hρ, OrderIso.apply_symm_apply]

end TauCeti.RPartition

open TauCeti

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

end TauCeti
