/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Partition.Finpartition
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import TauCeti.Order.Partition.Finpartition

/-!
# Partitions with a marked part

A finite partition `P` of a finset `s` together with one of its parts `B` is the same thing as a
nonempty subset `B ⊆ s` together with a finite partition of the complement `s \ B`: the remaining
parts of `P` partition `s \ B` (`Finpartition.restrict`), and conversely `B` can be added back as a
part (`Finpartition.extend`).

This decomposition is the combinatorial content of the derivative of an exponential generating
function: marking a part of a labelled structure and splitting it off is how the derivative form
of the exponential formula (Wilf's recurrence) is proved.

## Main statements

* `Finset.sum_finpartition_sum_parts`: a sum over the finite partitions `P` of `s` and the parts
  `B` of `P` of a function of `B` and the remaining parts `P.parts.erase B` is the sum over the
  nonempty subsets `B ⊆ s` and the partitions `Q` of `s \ B` of the same function of `B` and
  `Q.parts`; `Finset.prod_finpartition_prod_parts` is the same for products.
-/

public section

open Finset

namespace Finset

variable {α M : Type*} [DecidableEq α] [CommMonoid M]

/-- **Partitions with a marked part.** Multiplying over the finite partitions `P` of `s` and the
parts `B` of `P`, with the remaining parts `P.parts.erase B`, is multiplying over the nonempty
subsets `B ⊆ s` and the finite partitions `Q` of the complement `s \ B`, with the parts of `Q`. -/
@[to_additive /-- **Partitions with a marked part.** Summing over the finite partitions `P` of `s`
and the parts `B` of `P`, with the remaining parts `P.parts.erase B`, is summing over the nonempty
subsets `B ⊆ s` and the finite partitions `Q` of the complement `s \ B`, with the parts of `Q`. -/]
theorem prod_finpartition_prod_parts (s : Finset α) (f : Finset α → Finset (Finset α) → M) :
    ∏ P : Finpartition s, ∏ B ∈ P.parts, f B (P.parts.erase B) =
      ∏ B ∈ s.powerset with B.Nonempty, ∏ Q : Finpartition (s \ B), f B Q.parts := by
  -- Exchange the two products: `B` is a part of `P` exactly when `B` is a nonempty subset of `s`
  -- and `P` is one of the partitions having `B` as a part. Then delete the part `B`.
  rw [prod_comm' (s' := fun B => {P : Finpartition s | B ∈ P.parts})
    (t' := s.powerset.filter Finset.Nonempty) fun P B => ?_]
  · refine prod_congr rfl fun B hB => ?_
    obtain ⟨hBs, hB⟩ := mem_filter.1 hB
    exact Finpartition.prod_filter_mem_parts_erase hB.ne_empty disjoint_sdiff_self_right
      (sup_sdiff_cancel_right (mem_powerset.1 hBs)) (f B)
  · simp only [mem_univ, true_and, mem_filter, mem_powerset]
    exact ⟨fun hB => ⟨hB, P.le hB, P.nonempty_of_mem_parts hB⟩, fun h => h.1⟩

end Finset
