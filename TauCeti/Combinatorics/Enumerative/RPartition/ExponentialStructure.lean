/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.ExponentialStructure.Type
public import TauCeti.Combinatorics.Enumerative.RPartition.Basic

import TauCeti.Combinatorics.Enumerative.RPartition.Minimal
import TauCeti.Order.Chain
import TauCeti.Order.Chain.Maximal
import TauCeti.Order.Flag.Basic
import TauCeti.Order.Partition.Fin
import TauCeti.Order.Partition.MaxChain
import TauCeti.Order.Pi

/-!
# The `r`-partitions form an exponential structure

For `r ≥ 1`, the ordered sets `RPartition r (Fin n)` of `r`-partitions of `Fin n`, for `n = 0, 1,
2, …`, form an exponential structure in the sense of Stanley. Above an `r`-partition `π` lie the
partitions of the set of parts of `π`; below `π` lies the product, over the parts `B` of `π`, of the
`r`-partitions of a set with as many elements as a slice of `B`; and a maximal chain runs from a
minimal `r`-partition, which has `n` parts, up to the greatest one. The denominators are
`M(n) = n! ^ (r - 1)`, the numbers of minimal `r`-partitions, and the type of an `r`-partition is
the multiset of the sizes of the parts of any of its slice partitions.

So the exponential formula for exponential structures applies to the `r`-partitions, with the
series `∑ aₙ Xⁿ / n! ^ r`.

## Main results

* `IsMaxChain.ncard_eq_card_of_rPartition`: for `r ≥ 1`, every maximal chain of the `r`-partitions
  of a nonempty finite type `α` has `#α` elements.
* `TauCeti.isExponentialStructure_rPartition`: for `r ≥ 1`, the `r`-partitions of `Fin n`, for
  `n = 0, 1, 2, …`, form an exponential structure.
* `TauCeti.ExponentialStructure.denom_rPartition`: its denominators are `n! ^ (r - 1)`.
* `TauCeti.RPartition.parts_type_rPartition`: the type of an `r`-partition consists of the sizes of
  the parts of any of its slice partitions.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999,
  Example 5.5.2(d).
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978), 73–82,
  Example 2.5.
* `TauCeti.isExponentialStructure_rPartition`, `TauCeti.ExponentialStructure.denom_rPartition` and
  `TauCeti.RPartition.parts_type_rPartition` correspond to
  `EnumerativeCombinatorics.isExponentialStructure_rPartition`,
  `EnumerativeCombinatorics.denomSeq_rPartition` and `EnumerativeCombinatorics.expType_rPartition`
  of `EnumerativeCombinatorics/ExponentialFormula/RPartition.lean`, by Colin Defant, in the
  formalization of Stanley's book by Axiom Math (Apache-2.0),
  <https://github.com/AxiomMath/EnumerativeCombinatorics>, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`.
-/

public section

open Finset TauCeti

/-- For `r ≥ 1`, **every maximal chain of the `r`-partitions** of a nonempty finite type `α` has
`#α` elements: it runs from a minimal `r`-partition, which has `#α` parts, to the greatest one. -/
theorem IsMaxChain.ncard_eq_card_of_rPartition {r : ℕ} [NeZero r] {α : Type*} [Fintype α]
    [DecidableEq α] [Nonempty α] {C : Set (RPartition r α)} (hC : IsMaxChain (· ≤ ·) C) :
    C.ncard = Fintype.card α := by
  obtain ⟨ρ, hρ⟩ := hC.isChain.exists_isLeast_of_wellFoundedLT (hC.nonempty_iff.1 inferInstance)
  have hcard : #ρ.val.parts = Fintype.card α :=
    RPartition.isMin_iff_card_parts_eq.1 (hC.isMin_of_isLeast hρ)
  have : NeZero #ρ.val.parts := ⟨hcard ▸ Fintype.card_ne_zero⟩
  -- the chain lies above its least element `ρ`, where the `r`-partitions are a partition lattice
  obtain ⟨e⟩ := ρ.val.nonempty_orderIso_Ici_fin
  have h := (((Flag.ofIsMaxChain C hC).restrict (Set.Ici ρ) fun _ _ _ hb hbs =>
    absurd (hρ.2 hb) hbs).maxChain.image ((RPartition.iciOrderIso ρ).trans e)
    ).ncard_eq_card_of_finpartition univ_nonempty
  rwa [Set.ncard_image_of_injective _ ((RPartition.iciOrderIso ρ).trans e).injective,
    Flag.coe_restrict, Flag.coe_ofIsMaxChain,
    Set.ncard_preimage_of_injective_subset_range (f := (Subtype.val : Set.Ici ρ → _))
      Subtype.val_injective fun π hπ => ⟨⟨π, hρ.2 hπ⟩, rfl⟩,
    card_univ, Fintype.card_fin, hcard] at h

namespace TauCeti

/-- For `r ≥ 1`, **the `r`-partitions of `Fin n`, for `n = 0, 1, 2, …`, form an exponential
structure.** -/
theorem isExponentialStructure_rPartition (r : ℕ) [NeZero r] :
    IsExponentialStructure fun n => RPartition r (Fin n) := by
  refine isExponentialStructure_iff.2 ⟨fun _ => inferInstance, ?_, fun _ => ⟨⊤, isTop_top⟩,
    fun n hn C hC => ?_, fun n π => ?_, fun n π => ?_⟩
  · -- there is a single partition of the empty set `Fin r × Fin 0`
    have := Finpartition.subsingleton_of_card_le_one
      (s := (univ : Finset (Fin r × Fin 0))) (by simp)
    exact Nat.card_eq_one_iff_unique.2 ⟨inferInstance, ⟨⊤⟩⟩
  · have : NeZero n := ⟨hn⟩
    rw [hC.ncard_eq_card_of_rPartition, Fintype.card_fin]
  · obtain ⟨e⟩ := π.val.nonempty_orderIso_Ici_fin
    exact ⟨_, ⟨(RPartition.iciOrderIso π).trans e⟩⟩
  · -- the factors are indexed by the parts of `π`, enumerated by `Fin #π.parts`
    obtain ⟨e⟩ := π.nonempty_orderIso_Iic 0
    refine ⟨#π.val.parts, fun j => #((π.val.parts.equivFin.symm j).val.prodSlice 0),
      fun j => card_pos.2 (π.property.prodSlice_nonempty (coe_mem _) 0), ?_,
      ⟨e.trans (.piCongrLeft' _ π.val.parts.equivFin)⟩⟩
    rw [Equiv.sum_comp π.val.parts.equivFin.symm fun B : π.val.parts => #(B.val.prodSlice 0),
      sum_coe_sort π.val.parts fun B => #(B.prodSlice 0), π.val.sum_card_prodSlice_parts 0,
      prodSlice_univ, card_univ, Fintype.card_fin]

namespace ExponentialStructure

/-- The denominators of the exponential structure of `r`-partitions are `n! ^ (r - 1)`, the numbers
of minimal `r`-partitions of `Fin n`. -/
@[simp]
theorem denom_rPartition (r n : ℕ) :
    denom (fun n => RPartition r (Fin n)) n = n.factorial ^ (r - 1) := by
  rw [denom_def, RPartition.natCard_isMin, Fintype.card_fin]

end ExponentialStructure

namespace RPartition

variable {r : ℕ} [NeZero r] {n : ℕ}

/-- In the exponential structure of `r`-partitions, the type of an `r`-partition `π` consists of the
sizes of the parts of any of its slice partitions, that is, the common sizes of the slices of the
parts of `π`. -/
theorem parts_type_rPartition (π : RPartition r (Fin n)) (j : Fin r) :
    ((isExponentialStructure_rPartition r).type π).parts =
      (π.slicePartition j).parts.val.map card := by
  obtain ⟨e⟩ := π.nonempty_orderIso_Iic j
  rw [← (isExponentialStructure_rPartition r).map_eq_type_parts_of_orderIso_Iic
    (fun B => card_pos.2 (π.property.prodSlice_nonempty B.property j))
    (by rw [sum_coe_sort π.val.parts fun B => #(B.prodSlice j), π.val.sum_card_prodSlice_parts j,
      prodSlice_univ, card_univ, Fintype.card_fin]) e,
    π.map_card_parts_slicePartition j j]
  rw [univ_eq_attach, attach_val]
  exact Multiset.attach_map_val' _ fun B : Finset (Fin r × Fin n) => #(B.prodSlice j)

end RPartition

end TauCeti
