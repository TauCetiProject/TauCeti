/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import TauCeti.Order.Partition.Finpartition

/-!
# Finite partitions and equivalence relations

On a finite type `α`, a partition of `univ` into finsets and an equivalence relation on `α` are
the same thing: a partition gives the relation of lying in the same part, `Setoid.ker P.part`,
and a relation gives the partition into its classes, `Setoid.blocks`. Under this correspondence
the parts are the classes, so a partition has as many parts as its relation has classes.

This lets counts of finite partitions, such as the Stirling numbers of the second kind, be read
as counts of equivalence relations, which is the form in which set partitions index equality
patterns of tuples.

The correspondence preserves refinement, so it is an isomorphism of lattices. The partitions of a
finite set `s` of points of an arbitrary type correspond in the same way to the equivalence
relations on the subtype `s`.

## Main declarations

* `Setoid.blocks`: the partition of a finite type into the classes of an equivalence relation.
* `Finpartition.equivSetoid`: the order isomorphism `Finpartition (univ : Finset α) ≃o Setoid α`,
  whose inverse is `Setoid.blocks` (`Finpartition.equivSetoid_symm_apply`).
* `Finpartition.card_quotient_equivSetoid`: the relation of a partition has as many classes as
  the partition has parts.
* `Setoid.card_parts_blocks`: the partition into classes has as many parts as there are classes.
* `Finpartition.equivSetoidCoe`: the order isomorphism `Finpartition s ≃o Setoid s` for a finite set
  `s` of points of any type.
* `Finpartition.ofSetoid_eq_iff`: when the partition into the classes of a setoid is a given
  partition.

`Finpartition.ofSetoid_eq_iff` generalizes `permCyclePartition_eq_iff` of
`EnumerativeCombinatorics/ExponentialFormula/PermutationFormula.lean` in
<https://github.com/AxiomMath/EnumerativeCombinatorics> (Apache-2.0, C. Defant), commit
`21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, from the cycles of a permutation to any setoid.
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

section Part

variable {β : Type*} [DecidableEq β] {s : Finset β} {P Q : Finpartition s}

/-- The parts of a finite partition of `s` are the parts through the points of `s`. -/
theorem image_part (P : Finpartition s) : P.part '' s = P.parts :=
  P.part_surjOn.image_eq_of_mapsTo fun _ ha => P.part_mem.2 ha

/-- A finite partition of `s` refines another exactly when any two points of `s` in the same part of
the first lie in the same part of the second. -/
theorem le_iff_forall_part_eq_part :
    P ≤ Q ↔ ∀ a ∈ s, ∀ b ∈ s, P.part a = P.part b → Q.part a = Q.part b := by
  refine ⟨fun h a _ b _ => part_eq_part_of_le h,
    fun h => le_iff_forall_part_subset.2 fun a b hb => ?_⟩
  have ha : a ∈ s := P.part_nonempty.1 ⟨b, hb⟩
  exact Q.mem_part_of_part_eq_part ha
    (h a ha b (P.part_subset a hb) (P.part_eq_of_mem (P.part_mem.2 ha) hb).symm)

end Part

/-- The partition of a finite type into the classes of a setoid `r` is `P` exactly when, for every
point `x`, the points related to `x` are those of the part of `P` through `x`. -/
theorem ofSetoid_eq_iff {r : Setoid α} [DecidableRel r.r] {P : Finpartition (univ : Finset α)} :
    ofSetoid r = P ↔ ∀ x y, r x y ↔ y ∈ P.part x := by
  refine ⟨fun h x y => by rw [← h, mem_part_ofSetoid_iff_rel], fun h => ?_⟩
  exact ext_of_part fun x _ => Finset.ext fun y => mem_part_ofSetoid_iff_rel.trans (h x y)

/-- The finite partitions of a finite type `α`, ordered by refinement, correspond to the equivalence
relations on `α`: a partition `P` goes to the relation `Setoid.ker P.part` of lying in the same
part, and a relation to the partition `Setoid.blocks` into its classes. -/
noncomputable def equivSetoid : Finpartition (univ : Finset α) ≃o Setoid α where
  toFun P := Setoid.ker P.part
  invFun := Setoid.blocks
  left_inv P := ext_of_part fun a _ => Finset.ext fun b => by
    rw [Setoid.mem_part_blocks, Setoid.ker_def, eq_comm,
      ← P.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)]
  right_inv r := Setoid.ext fun a b => by
    rw [Setoid.ker_def, eq_comm, ← r.blocks.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a),
      Setoid.mem_part_blocks]
  map_rel_iff' {P Q} := by
    simp [Setoid.le_def, Setoid.ker_def, le_iff_forall_part_eq_part]

/-- The equivalence relation of a partition is the relation of having the same part. -/
theorem equivSetoid_apply (P : Finpartition (univ : Finset α)) :
    equivSetoid P = Setoid.ker P.part := by
  rfl

/-- The partition attached to an equivalence relation is the partition into its classes. -/
@[simp]
theorem equivSetoid_symm_apply (r : Setoid α) : equivSetoid.symm r = r.blocks := by
  rfl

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
  have hrange : Set.range P.part = (P.parts : Set (Finset α)) := by
    rw [← Set.image_univ, ← coe_univ, P.image_part]
  rw [equivSetoid_apply, Nat.card_congr (Setoid.quotientKerEquivRange P.part), hrange,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

end Finpartition

namespace Setoid

/-- The partition of a finite type into the classes of an equivalence relation has as many parts
as the relation has classes. -/
@[simp]
theorem card_parts_blocks (r : Setoid α) : #r.blocks.parts = Nat.card (Quotient r) := by
  rw [← Finpartition.equivSetoid_symm_apply, ← Finpartition.card_quotient_equivSetoid,
    OrderIso.apply_symm_apply]

end Setoid

/-! ### Partitions of a finite set of points -/

namespace Finpartition

variable {β : Type*} [DecidableEq β] {s : Finset β}

open Classical in
/-- The finite partitions of a finite set `s`, ordered by refinement, correspond to the equivalence
relations on the subtype `s`: a partition goes to the relation of lying in the same part, and a
relation to the partition of `s` into its classes. -/
noncomputable def equivSetoidCoe (s : Finset β) : Finpartition s ≃o Setoid s where
  toFun P := Setoid.ker fun a : s => P.part a
  invFun r := ofSetSetoid (r.map (Subtype.val : s → β)) s
  left_inv P := ext_of_part fun a ha => Finset.ext fun b => by
    have key := Setoid.ext_iff.1 (Setoid.comap_map_eq (Subtype.val : s → β)
      (Setoid.ker fun a : s => P.part a) Subtype.val_injective)
    rw [mem_part_ofSetSetoid_iff_rel]
    refine ⟨fun ⟨_, hb, h⟩ => P.mem_part_of_part_eq_part ha ((key ⟨a, ha⟩ ⟨b, hb⟩).1 h),
      fun hb => ?_⟩
    have hbs := P.part_subset a hb
    exact ⟨ha, hbs, (key ⟨a, ha⟩ ⟨b, hbs⟩).2 (P.part_eq_of_mem (P.part_mem.2 ha) hb).symm⟩
  right_inv r := by
    refine Eq.trans (Setoid.ext fun a b => ?_)
      (Setoid.comap_map_eq (Subtype.val : s → β) r Subtype.val_injective)
    rw [Setoid.ker_def, eq_comm, ← mem_part_iff_part_eq_part _ b.property a.property,
      mem_part_ofSetSetoid_iff_rel, Setoid.comap_rel]
    exact ⟨fun h => h.2.2, fun h => ⟨a.property, b.property, h⟩⟩
  map_rel_iff' {P Q} := by
    simp [Setoid.le_def, Setoid.ker_def, le_iff_forall_part_eq_part]

/-- The equivalence relation of a partition of `s` is the relation of having the same part. -/
theorem equivSetoidCoe_apply (P : Finpartition s) :
    equivSetoidCoe s P = Setoid.ker fun a : s => P.part a := by
  rfl

/-- Two points of `s` are related by the equivalence relation of a partition of `s` exactly when one
lies in the part of the other. -/
@[simp]
theorem equivSetoidCoe_rel {P : Finpartition s} {a b : s} :
    equivSetoidCoe s P a b ↔ b.val ∈ P.part a := by
  rw [equivSetoidCoe_apply, Setoid.ker_def, eq_comm,
    ← P.mem_part_iff_part_eq_part b.property a.property]

/-- In the partition of `s` attached to an equivalence relation `r` on `s`, the part through a point
of `s` consists of the points of `s` related to it. -/
@[simp]
theorem mem_part_equivSetoidCoe_symm {r : Setoid s} {a b : β} :
    b ∈ ((equivSetoidCoe s).symm r).part a ↔ ∃ (ha : a ∈ s) (hb : b ∈ s), r ⟨a, ha⟩ ⟨b, hb⟩ := by
  have key (ha : a ∈ s) (hb : b ∈ s) :
      b ∈ ((equivSetoidCoe s).symm r).part a ↔ r ⟨a, ha⟩ ⟨b, hb⟩ := by
    rw [← equivSetoidCoe_rel (a := ⟨a, ha⟩) (b := ⟨b, hb⟩), OrderIso.apply_symm_apply]
  refine ⟨fun h => ?_, fun ⟨ha, hb, h⟩ => (key ha hb).2 h⟩
  have ha := (part_nonempty _).1 ⟨b, h⟩
  have hb := part_subset _ a h
  exact ⟨ha, hb, (key ha hb).1 h⟩

/-- The equivalence relation of a partition of `s` has as many classes as the partition has
parts. -/
@[simp]
theorem card_quotient_equivSetoidCoe (P : Finpartition s) :
    Nat.card (Quotient (equivSetoidCoe s P)) = #P.parts := by
  have hrange : Set.range (fun a : s => P.part a) = (P.parts : Set (Finset β)) :=
    (Set.image_eq_range P.part s).symm.trans P.image_part
  rw [equivSetoidCoe_apply, Nat.card_congr (Setoid.quotientKerEquivRange _), hrange,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- The partition of `s` into the classes of an equivalence relation on `s` has as many parts as the
relation has classes. -/
@[simp]
theorem card_parts_equivSetoidCoe_symm (r : Setoid s) :
    #((equivSetoidCoe s).symm r).parts = Nat.card (Quotient r) := by
  rw [← card_quotient_equivSetoidCoe, OrderIso.apply_symm_apply]

end Finpartition
