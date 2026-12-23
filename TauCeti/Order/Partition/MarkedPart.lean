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
  -- Removing the marked part `B` from `P` gives `P.restrict`, a partition of `s \ B`; adding it
  -- back to a partition `Q` of `s \ B` is `Q.extend`.
  have hrestrict {P : Finpartition s} {B : Finset α} (hB : B ∈ P.parts) :
      (P.restrict (sdiff_le : s \ B ≤ s)).parts = P.parts.erase B :=
    Finpartition.parts_restrict_of_disjoint_sup hB disjoint_sdiff_self_right
      (sup_sdiff_cancel_right (P.le hB))
  rw [prod_sigma', prod_sigma']
  refine prod_bij' (fun x _ => ⟨x.2, x.1.restrict (sdiff_le : s \ x.2 ≤ s)⟩)
    (fun x hx => ⟨x.2.extend (mem_filter.1 (mem_sigma.1 hx).1).2.ne_empty disjoint_sdiff_self_left
      (sdiff_sup_cancel (mem_powerset.1 (mem_filter.1 (mem_sigma.1 hx).1).1)), x.1⟩)
    (fun x hx => ?_) (fun x hx => by simp) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
  · obtain ⟨P, B⟩ := x
    have hB : B ∈ P.parts := (mem_sigma.1 hx).2
    simp only [mem_sigma, mem_filter, mem_powerset, mem_univ, and_true]
    exact ⟨P.le hB, P.nonempty_of_mem_parts hB⟩
  · obtain ⟨P, B⟩ := x
    have hB : B ∈ P.parts := (mem_sigma.1 hx).2
    refine Sigma.ext (Finpartition.ext ?_) HEq.rfl
    dsimp only
    rw [Finpartition.extend_parts, hrestrict hB, insert_erase hB]
  · obtain ⟨B, Q⟩ := x
    obtain ⟨hBs, hB⟩ := mem_filter.1 (mem_sigma.1 hx).1
    exact Sigma.ext rfl (heq_of_eq (Finpartition.restrict_extend Q hB.ne_empty
      disjoint_sdiff_self_left (sdiff_sup_cancel (mem_powerset.1 hBs))))
  · obtain ⟨P, B⟩ := x
    dsimp only
    rw [hrestrict (mem_sigma.1 hx).2]

end Finset
