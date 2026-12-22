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
and a relation gives the partition into its classes, Mathlib's `Finpartition.ofSetoid`. Under
this correspondence the parts are the classes, so a partition has as many parts as its relation
has classes.

This lets counts of finite partitions, such as the Stirling numbers of the second kind, be read
as counts of equivalence relations, which is the form in which set partitions index equality
patterns of tuples.

## Main declarations

* `Finpartition.equivSetoid`: the equivalence `Finpartition (univ : Finset α) ≃ Setoid α`.
* `Finpartition.equivSetoid_symm_eq_ofSetoid`: its inverse is `Finpartition.ofSetoid`.
* `Finpartition.card_quotient_equivSetoid`: the relation of a partition has as many classes as
  the partition has parts.
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite partitions of a finite type `α` correspond to the equivalence relations on `α`: a
partition `P` goes to the relation `Setoid.ker P.part` of lying in the same part, and a relation
to the partition `Finpartition.ofSetoid` into its classes. -/
noncomputable def equivSetoid : Finpartition (univ : Finset α) ≃ Setoid α where
  toFun P := Setoid.ker P.part
  invFun r := by classical exact ofSetoid r
  left_inv P := by
    classical
    refine ext_of_part fun a _ => Finset.ext fun b => ?_
    rw [mem_part_ofSetoid_iff_rel, Setoid.ker_def, eq_comm,
      ← P.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)]
  right_inv r := by
    classical
    ext a b
    -- The inverse map is a `classical` term, which leaves a beta-redex in the goal.
    beta_reduce
    rw [Setoid.ker_def, eq_comm, ← (ofSetoid r).mem_part_iff_part_eq_part (mem_univ b) (mem_univ a),
      mem_part_ofSetoid_iff_rel]

/-- The equivalence relation of a partition is the relation of having the same part. -/
theorem equivSetoid_apply (P : Finpartition (univ : Finset α)) :
    equivSetoid P = Setoid.ker P.part := by
  simp only [equivSetoid, Equiv.coe_fn_mk]

/-- Two points are related by the equivalence relation of a partition exactly when one lies in
the part of the other. -/
@[simp]
theorem equivSetoid_rel {P : Finpartition (univ : Finset α)} {a b : α} :
    equivSetoid P a b ↔ b ∈ P.part a := by
  rw [equivSetoid_apply, Setoid.ker_def, eq_comm,
    ← P.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)]

/-- The part of a point in the partition attached to an equivalence relation is its class. -/
@[simp]
theorem mem_part_equivSetoid_symm_iff {r : Setoid α} {a b : α} :
    b ∈ (equivSetoid.symm r).part a ↔ r a b := by
  classical
  simp only [equivSetoid, Equiv.coe_fn_symm_mk]
  exact mem_part_ofSetoid_iff_rel

/-- The partition attached to an equivalence relation is the partition into its classes. -/
theorem equivSetoid_symm_eq_ofSetoid (r : Setoid α) [DecidableRel r.r] :
    equivSetoid.symm r = ofSetoid r :=
  ext_of_part fun a _ => Finset.ext fun b => by
    rw [mem_part_equivSetoid_symm_iff, mem_part_ofSetoid_iff_rel]

/-- The equivalence relation of a partition of a finite type has as many classes as the partition
has parts. -/
@[simp]
theorem card_quotient_equivSetoid (P : Finpartition (univ : Finset α)) :
    Nat.card (Quotient (equivSetoid P)) = #P.parts := by
  have hrange : Set.range P.part = (P.parts : Set (Finset α)) := by
    refine Set.Subset.antisymm ?_ fun B hB => ?_
    · rintro _ ⟨a, rfl⟩
      exact P.part_mem.2 (mem_univ a)
    · obtain ⟨a, -, rfl⟩ := P.part_surjOn hB
      exact ⟨a, rfl⟩
  rw [equivSetoid_apply, Nat.card_congr (Setoid.quotientKerEquivRange P.part), hrange,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The partition attached to an equivalence relation on a finite type has as many parts as the
relation has classes. -/
@[simp]
theorem card_parts_equivSetoid_symm (r : Setoid α) :
    #(equivSetoid.symm r).parts = Nat.card (Quotient r) := by
  rw [← card_quotient_equivSetoid, Equiv.apply_symm_apply]

end Finpartition
