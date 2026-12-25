/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Order.Partition.Finpartition

/-!
# Finite partitions of a finite type and equivalence relations

On a finite type `α`, a partition of `univ` into finsets and an equivalence relation on `α` are
the same thing: a partition gives the relation of lying in the same part, `Setoid.ker P.part`,
and a relation gives the partition into its classes, `Setoid.blocks`. Under this correspondence
the parts are the classes, so a partition has as many parts as its relation has classes.

This lets counts of finite partitions, such as the Stirling numbers of the second kind, be read
as counts of equivalence relations, which is the form in which set partitions index equality
patterns of tuples.

## Main declarations

* `Setoid.blocks`: the partition of a finite type into the classes of an equivalence relation.
* `Finpartition.equivSetoid`: the equivalence `Finpartition (univ : Finset α) ≃ Setoid α`, whose
  inverse is `Setoid.blocks` (`Finpartition.equivSetoid_symm_apply`).
* `Finpartition.card_quotient_equivSetoid`: the relation of a partition has as many classes as
  the partition has parts.
* `Setoid.card_parts_blocks`: the partition into classes has as many parts as there are classes.
-/

public section

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

namespace Setoid

open Classical in
/-- The equivalence classes of a setoid as a finite partition of all labels.
The relation need not have a supplied decision procedure. -/
noncomputable def blocks (p : Setoid α) : Finpartition (Finset.univ : Finset α) :=
  Finpartition.ofSetoid p

/-- The blocks agree with the partition computed using any decision procedure for `p`. -/
theorem blocks_def (p : Setoid α) [DecidableRel p.r] :
    p.blocks = Finpartition.ofSetoid p := by
  rw [blocks]
  congr!

-- Simplify membership before a pullback moves the blocks by a permutation.
/-- The block through `a` consists of the labels related to `a`. -/
@[simp↓]
theorem mem_part_blocks (p : Setoid α) {a b : α} :
    b ∈ p.blocks.part a ↔ p a b := by
  classical
  rw [blocks_def, Finpartition.mem_part_ofSetoid_iff_rel]

/-- A partition into blocks determines the equivalence relation. -/
theorem blocks_injective : Function.Injective (blocks : Setoid α → _) := by
  intro p q h
  exact Setoid.ext fun a b => by rw [← mem_part_blocks, ← mem_part_blocks q, h]

-- Cancel both occurrences of blocks before simplifying either pullback.
/-- Two setoids are equal exactly when they have the same blocks. -/
@[simp↓]
theorem blocks_inj {p q : Setoid α} : p.blocks = q.blocks ↔ p = q :=
  blocks_injective.eq_iff

end Setoid

namespace Finpartition

/-- The finite partitions of a finite type `α` correspond to the equivalence relations on `α`: a
partition `P` goes to the relation `Setoid.ker P.part` of lying in the same part, and a relation
to the partition `Setoid.blocks` into its classes. -/
noncomputable def equivSetoid : Finpartition (univ : Finset α) ≃ Setoid α where
  toFun P := Setoid.ker P.part
  invFun := Setoid.blocks
  left_inv P := ext_of_part fun a _ => Finset.ext fun b => by
    rw [Setoid.mem_part_blocks, Setoid.ker_def, eq_comm,
      ← P.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)]
  right_inv r := Setoid.ext fun a b => by
    rw [Setoid.ker_def, eq_comm, ← r.blocks.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a),
      Setoid.mem_part_blocks]

/-- The equivalence relation of a partition is the relation of having the same part. -/
theorem equivSetoid_apply (P : Finpartition (univ : Finset α)) :
    equivSetoid P = Setoid.ker P.part := by
  simp only [equivSetoid, Equiv.coe_fn_mk]

/-- The partition attached to an equivalence relation is the partition into its classes. -/
@[simp]
theorem equivSetoid_symm_apply (r : Setoid α) : equivSetoid.symm r = r.blocks := by
  simp only [equivSetoid, Equiv.coe_fn_symm_mk]

/-- Two points are related by the equivalence relation of a partition exactly when one lies in
the part of the other. -/
@[simp]
theorem equivSetoid_rel {P : Finpartition (univ : Finset α)} {a b : α} :
    equivSetoid P a b ↔ b ∈ P.part a := by
  rw [equivSetoid_apply, Setoid.ker_def, eq_comm,
    ← P.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)]

/-- The equivalence relation of a partition of a finite type has as many classes as the partition
has parts. -/
@[simp]
theorem card_quotient_equivSetoid (P : Finpartition (univ : Finset α)) :
    Nat.card (Quotient (equivSetoid P)) = #P.parts := by
  have hrange : Set.range P.part = (P.parts : Set (Finset α)) :=
    Set.Subset.antisymm (Set.range_subset_iff.mpr fun a => P.part_mem.mpr (mem_univ a))
      P.part_surjOn.subset_range
  rw [equivSetoid_apply, Nat.card_congr (Setoid.quotientKerEquivRange P.part), hrange,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

end Finpartition

namespace Setoid

/-- The partition of a finite type into the classes of an equivalence relation has as many parts
as the relation has classes. -/
@[simp]
theorem card_parts_blocks (r : Setoid α) : #r.blocks.parts = Nat.card (Quotient r) := by
  rw [← Finpartition.equivSetoid_symm_apply, ← Finpartition.card_quotient_equivSetoid,
    Equiv.apply_symm_apply]

end Setoid
