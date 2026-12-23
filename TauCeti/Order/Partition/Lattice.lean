/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Finpartition

/-!
# The lattice of partitions of a finite set

Mathlib orders the partitions of a finite set `s` by refinement and equips them with their common
refinement `P ⊓ Q`, the partition `⊥` into singletons and the partition `⊤` into at most one part.
Since `s` has finitely many partitions, two of them also have a join: the common refinement of all
the partitions that both refine. Two points lie in the same part of `P ⊔ Q` exactly when a finite
sequence of points leads from one to the other in which any two consecutive points share a part of
`P` or a part of `Q`.

## Main declarations

* `Finpartition.instLattice`: the lattice of partitions of a finite set.
* `Finpartition.instBoundedOrder`: its least and greatest elements.
* `Finpartition.part_sup_eq_part_sup_iff`: when two points lie in the same part of `P ⊔ Q`.
* `Finpartition.mem_part_sup_iff`: the points of the part of `P ⊔ Q` through a given point.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Example 3.10.4.
-/

public section

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The partitions of a finite set form a lattice under refinement. The join of `P` and `Q` is the
common refinement of the finitely many partitions that both `P` and `Q` refine. -/
instance instLattice : Lattice (Finpartition s) where
  __ := (inferInstance : SemilatticeInf (Finpartition s))
  sup P Q := ({R | P ≤ R ∧ Q ≤ R} : Finset (Finpartition s)).inf id
  le_sup_left _ _ := Finset.le_inf fun _ hR => (Finset.mem_filter.1 hR).2.1
  le_sup_right _ _ := Finset.le_inf fun _ hR => (Finset.mem_filter.1 hR).2.2
  sup_le _ _ R hP hQ :=
    Finset.inf_le (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ R, hP, hQ⟩)

/-- The lattice of partitions of a finite set `s` is bounded, by the partition into singletons and
the partition with the single part `s` (with no part when `s` is empty). -/
instance instBoundedOrder : BoundedOrder (Finpartition s) where

/-- Two points lie in the same part of `P ⊔ Q` exactly when they are joined by a finite sequence of
points in which any two consecutive ones lie in the same part of `P` or in the same part of `Q`. -/
theorem part_sup_eq_part_sup_iff (P Q : Finpartition s) {a b : α} :
    (P ⊔ Q).part a = (P ⊔ Q).part b ↔
      Relation.ReflTransGen (fun x y => P.part x = P.part y ∨ Q.part x = Q.part y) a b := by
  classical
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases ha : a ∈ s
    · -- The classes of the relation on the right form a partition that both `P` and `Q` refine.
      have : Std.Symm fun x y => P.part x = P.part y ∨ Q.part x = Q.part y :=
        ⟨fun _ _ => Or.imp Eq.symm Eq.symm⟩
      let r : Setoid α :=
        { r := Relation.ReflTransGen fun x y => P.part x = P.part y ∨ Q.part x = Q.part y
          iseqv := ⟨fun _ => .refl, Std.Symm.symm _ _, .trans⟩ }
      have key (R : Finpartition s) (hR : ∀ x y, R.part x = R.part y → r x y) :
          R ≤ ofSetSetoid r s := le_iff_forall_part_subset.2 fun x y hy => by
        have hx : x ∈ s := R.part_nonempty.1 ⟨y, hy⟩
        exact (mem_part_ofSetSetoid_iff_rel s).2 ⟨hx, R.part_subset x hy,
          hR x y (R.part_eq_of_mem (R.part_mem.2 hx) hy).symm⟩
      have hle : P ⊔ Q ≤ ofSetSetoid r s :=
        sup_le (key P fun _ _ h => .single (.inl h)) (key Q fun _ _ h => .single (.inr h))
      exact ((mem_part_ofSetSetoid_iff_rel s).1
        (part_mono hle a ((P ⊔ Q).mem_part_of_part_eq_part ha h))).2.2
    · have hb : b ∉ s := (P ⊔ Q).part_eq_empty.1 (h ▸ (P ⊔ Q).part_eq_empty.2 ha)
      exact .single (.inl (by rw [P.part_eq_empty.2 ha, P.part_eq_empty.2 hb]))
  · induction h with
    | refl => rfl
    | tail _ h ih =>
      exact ih.trans (h.elim (part_eq_part_of_le le_sup_left) (part_eq_part_of_le le_sup_right))

/-- The part of `P ⊔ Q` through a point `a` of `s` consists of the points joined to `a` by a finite
sequence in which any two consecutive points lie in the same part of `P` or of `Q`. -/
theorem mem_part_sup_iff (P Q : Finpartition s) {a b : α} (ha : a ∈ s) :
    b ∈ (P ⊔ Q).part a ↔
      Relation.ReflTransGen (fun x y => P.part x = P.part y ∨ Q.part x = Q.part y) a b := by
  rw [← part_sup_eq_part_sup_iff]
  exact ⟨fun h => ((P ⊔ Q).part_eq_of_mem ((P ⊔ Q).part_mem.2 ha) h).symm,
    (P ⊔ Q).mem_part_of_part_eq_part ha⟩

end Finpartition
