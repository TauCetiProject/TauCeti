/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Finpartition
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finite partitions of a finite type are its equivalence relations

On a finite type `α`, a partition of `Finset.univ` and an equivalence relation on `α` carry the
same information: a partition relates two points lying in the same part, and Mathlib's
`Finpartition.ofSetoid` partitions `α` into the classes of an equivalence relation. The two
constructions are mutually inverse (`Finpartition.equivSetoid`), and the number of parts of a
partition is the number of classes of the corresponding relation
(`Finpartition.card_quotient_equivSetoid`). This transfers counts of finite partitions, such as
the Stirling numbers of the second kind, to counts of equivalence relations by their number of
classes.

## Main declarations

* `Finpartition.equivSetoid`: the partitions of `Finset.univ` correspond to the equivalence
  relations on `α`, the relation of a partition identifying the points with the same part.
* `Finpartition.card_quotient_equivSetoid`: the relation of a partition has as many classes as
  the partition has parts.
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The partitions of a finite type correspond to its equivalence relations: a partition relates
two points with the same part, and an equivalence relation is partitioned into its classes. -/
noncomputable def equivSetoid : Finpartition (univ : Finset α) ≃ Setoid α where
  toFun P := Setoid.ker P.part
  invFun r := by classical exact ofSetoid r
  left_inv P := by
    classical
    ext B
    simp only [ofSetoid, ofSetSetoid_parts, mem_image, mem_univ, true_and]
    -- The class of `a` for the relation of `P` is the part of `a`.
    have hclass (a : α) : ({b | Setoid.ker P.part a b} : Finset α) = P.part a := by
      ext b
      rw [mem_filter, Setoid.ker_def, P.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a),
        eq_comm]
      simp
    simp_rw [hclass, ← P.image_part, mem_image, mem_univ, true_and]
  right_inv r := by
    classical
    ext a b
    rw [Setoid.ker_def, ← (ofSetoid r).mem_part_iff_part_eq_part (mem_univ a) (mem_univ b),
      mem_part_ofSetoid_iff_rel]
    exact ⟨r.symm', r.symm'⟩

/-- The relation of a partition identifies two points exactly when they have the same part. -/
theorem equivSetoid_apply (P : Finpartition (univ : Finset α)) :
    equivSetoid P = Setoid.ker P.part :=
  (rfl)

/-- The partition attached to an equivalence relation is the partition into its classes. -/
@[simp]
theorem equivSetoid_symm_apply (r : Setoid α) [DecidableRel r.r] :
    equivSetoid.symm r = ofSetoid r := by
  simp only [equivSetoid, Equiv.coe_fn_symm_mk]
  congr

/-- Two points are related by the relation of a partition exactly when they have the same
part. -/
@[simp]
theorem equivSetoid_apply_iff {P : Finpartition (univ : Finset α)} {a b : α} :
    equivSetoid P a b ↔ P.part a = P.part b :=
  Iff.rfl

/-- The relation of a partition has as many classes as the partition has parts. -/
@[simp]
theorem card_quotient_equivSetoid (P : Finpartition (univ : Finset α)) :
    Nat.card (Quotient (equivSetoid P)) = #P.parts := by
  have hrange : Set.range P.part = P.parts := by
    rw [← P.image_part, coe_image, coe_univ, Set.image_univ]
  rw [equivSetoid_apply, Nat.card_congr (Setoid.quotientKerEquivRange P.part), hrange,
    coe_sort_coe, Nat.card_eq_finsetCard]

end Finpartition
