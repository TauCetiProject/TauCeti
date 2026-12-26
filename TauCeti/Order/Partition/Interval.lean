/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Setoid

import TauCeti.Data.Setoid.Basic
import TauCeti.Data.Setoid.Comap

/-!
# Lower and upper intervals of the partition lattice

Let `P` be a partition of a finite set. The partitions refining `P` are the families of partitions
of the parts of `P`: restrict a refinement of `P` to each part of `P`, and juxtapose the members of
a family. The partitions that `P` refines are the partitions of the set of parts of `P`: a partition
`Q` with `P ≤ Q` groups the parts of `P` lying in one part of `Q`. Both correspondences preserve
refinement, so the lower interval below `P` is a product of partition lattices and the upper
interval above `P` is a partition lattice on as many points as `P` has parts.

The description of the lower interval holds for the finite partitions of an element of any
distributive lattice with a least element.

## Main declarations

* `Finpartition.iicOrderIso`: the order isomorphism
  `Set.Iic P ≃o ((b : P.parts) → Finpartition b.val)`.
* `Finpartition.iicSubtypeOrderIso`: the same isomorphism between the partitions satisfying a
  predicate that holds for a juxtaposition exactly when it holds for all its members.
* `Finpartition.iciOrderIso`: the order isomorphism
  `Set.Ici P ≃o Finpartition (univ : Finset P.parts)`.
* `Finpartition.mem_part_iciOrderIso_iff`: `Q` puts two parts of `P` together when one part of `Q`
  contains both.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Example 3.10.4.
-/

public section

open Finset

namespace Finpartition

section Iic

variable {α : Type*} [DistribLattice α] [OrderBot α] [DecidableEq α] {a : α}

/-- The finite partitions refining `P` correspond to the families of finite partitions of the parts
of `P`: a refinement of `P` goes to its restrictions to the parts of `P`, and a family goes to the
juxtaposition of its members. -/
def iicOrderIso (P : Finpartition a) : Set.Iic P ≃o ((b : P.parts) → Finpartition b.val) where
  toFun Q b := Q.val.restrict (P.le b.property)
  invFun R := ⟨P.bind fun b hb => R ⟨b, hb⟩, bind_le _ _⟩
  left_inv Q := Subtype.ext (bind_restrict Q.property)
  right_inv _ := funext fun b => restrict_bind b.property
  map_rel_iff' {Q Q'} := by
    refine ⟨fun h => ?_, fun h b => restrict_mono (P.le b.property) h⟩
    rw [← Subtype.coe_le_coe, ← bind_restrict Q.property, ← bind_restrict Q'.property]
    exact bind_mono fun b hb => h ⟨b, hb⟩

/-- A refinement of `P` corresponds to the family of its restrictions to the parts of `P`. -/
@[simp]
theorem iicOrderIso_apply (P : Finpartition a) (Q : Set.Iic P) (b : P.parts) :
    P.iicOrderIso Q b = Q.val.restrict (P.le b.property) :=
  (rfl)

/-- A family of finite partitions of the parts of `P` corresponds to its juxtaposition. -/
@[simp]
theorem coe_iicOrderIso_symm_apply (P : Finpartition a) (R : (b : P.parts) → Finpartition b.val) :
    (P.iicOrderIso.symm R).val = P.bind fun b hb => R ⟨b, hb⟩ :=
  (rfl)

/-- Let `p` be a predicate on finite partitions that holds for `P`, and that holds for a
juxtaposition of finite partitions of the parts of `P` exactly when it holds for all of them. Then
the refinements of `P` satisfying `p` correspond to the families of finite partitions of the parts
of `P` satisfying `p`, as in `Finpartition.iicOrderIso`. -/
def iicSubtypeOrderIso (P : Finpartition a) {p : ∀ ⦃b : α⦄, Finpartition b → Prop} (hP : p P)
    (h : ∀ R : ∀ b ∈ P.parts, Finpartition b, p (P.bind R) ↔ ∀ b hb, p (R b hb)) :
    Set.Iic (⟨P, hP⟩ : {Q : Finpartition a // p Q}) ≃o
      ((b : P.parts) → {R : Finpartition b.val // p R}) where
  toFun Q b := ⟨P.iicOrderIso ⟨Q.val.val, Q.property⟩ b, by
    rw [iicOrderIso_apply]
    exact (h fun b hb => Q.val.val.restrict (P.le hb)).1
      (by rw [bind_restrict Q.property]; exact Q.val.property) b b.property⟩
  invFun R := ⟨⟨(P.iicOrderIso.symm fun b => (R b).val).val, by
    rw [coe_iicOrderIso_symm_apply, h]
    exact fun b hb => (R ⟨b, hb⟩).property⟩, (P.iicOrderIso.symm fun b => (R b).val).property⟩
  left_inv Q := by
    have h := congrArg Subtype.val (P.iicOrderIso.symm_apply_apply ⟨Q.val.val, Q.property⟩)
    exact Subtype.ext (Subtype.ext h)
  right_inv R := funext fun b => Subtype.ext <|
    congrFun (P.iicOrderIso.apply_symm_apply fun b => (R b).val) b
  map_rel_iff' := P.iicOrderIso.le_iff_le

/-- A refinement of `P` satisfying `p` corresponds to the family of its restrictions to the parts
of `P`. -/
@[simp]
theorem coe_iicSubtypeOrderIso_apply (P : Finpartition a)
    {p : ∀ ⦃b : α⦄, Finpartition b → Prop} (hP : p P)
    (h : ∀ R : ∀ b ∈ P.parts, Finpartition b, p (P.bind R) ↔ ∀ b hb, p (R b hb))
    (Q : Set.Iic (⟨P, hP⟩ : {Q : Finpartition a // p Q})) (b : P.parts) :
    (P.iicSubtypeOrderIso hP h Q b : Finpartition b.val) = Q.val.val.restrict (P.le b.property) :=
  P.iicOrderIso_apply ⟨Q.val.val, Q.property⟩ b

/-- A family of finite partitions of the parts of `P` satisfying `p` corresponds to its
juxtaposition. -/
@[simp]
theorem coe_iicSubtypeOrderIso_symm_apply (P : Finpartition a)
    {p : ∀ ⦃b : α⦄, Finpartition b → Prop} (hP : p P)
    (h : ∀ R : ∀ b ∈ P.parts, Finpartition b, p (P.bind R) ↔ ∀ b hb, p (R b hb))
    (R : (b : P.parts) → {R : Finpartition b.val // p R}) :
    (((P.iicSubtypeOrderIso hP h).symm R).val : Finpartition a) =
      P.bind fun b hb => (R ⟨b, hb⟩).val :=
  P.coe_iicOrderIso_symm_apply fun b => (R b).val

/-- The restriction of a refinement `Q` of `P` to a part `b` of `P` consists of the parts of `Q`
below `b`. -/
theorem parts_iicOrderIso_apply [DecidableLE α] (P : Finpartition a) (Q : Set.Iic P)
    (b : P.parts) : (P.iicOrderIso Q b).parts = {c ∈ Q.val.parts | c ≤ b.val} := by
  rw [iicOrderIso_apply, parts_restrict_of_forall_le_or_disjoint (P.le b.property) fun _ hc =>
    le_or_disjoint_of_le Q.property hc b.property]

end Iic

section Ici

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Every part of a finite partition of `s` is the part through a point of `s`. -/
theorem partOf_subtype_surjective (P : Finpartition s) :
    Function.Surjective fun x : s => P.partOf x.property := fun B => by
  obtain ⟨x, hx, hB⟩ := P.part_surjOn B.property
  exact ⟨⟨x, hx⟩, Subtype.ext ((P.coe_partOf hx).trans hB)⟩

/-- For a partition `Q` that `P` refines, the parts of `P` through two points of `s` lie in the same
part of `Q` exactly when the two points do. -/
private theorem comap_ker_refinementParent {P Q : Finpartition s} (h : P ≤ Q) :
    (Setoid.ker (refinementParent h)).comap (fun a : s => P.partOf a.property) =
      equivSetoidCoe s Q := by
  ext a b
  rw [Setoid.comap_rel, Setoid.ker_def, equivSetoidCoe_apply, Setoid.ker_def, ← Subtype.coe_inj,
    ← part_eq_refinementParent h _ (P.mem_partOf a.property),
    ← part_eq_refinementParent h _ (P.mem_partOf b.property)]

/-- `P` refines the partition of `s` that relates two points when `r` relates their parts in
`P`. -/
private theorem le_equivSetoidCoe_symm_comap_partOf (P : Finpartition s) (r : Setoid P.parts) :
    P ≤ (equivSetoidCoe s).symm (r.comap fun a => P.partOf a.property) := by
  have h : (fun a : s => P.part a) = Subtype.val ∘ fun a : s => P.partOf a.property :=
    funext fun a => (P.coe_partOf a.property).symm
  rw [OrderIso.le_symm_apply, equivSetoidCoe_apply, h, Subtype.val_injective.ker_comp]
  exact Setoid.ker_le_comap _ r

/-- The partitions of `s` that `P` refines correspond to the partitions of the set of parts of `P`:
a partition `Q` with `P ≤ Q` goes to the partition grouping the parts of `P` that lie in the same
part of `Q`. -/
noncomputable def iciOrderIso (P : Finpartition s) :
    Set.Ici P ≃o Finpartition (univ : Finset P.parts) where
  toFun Q := equivSetoid.symm (Setoid.ker (refinementParent Q.property))
  invFun R := ⟨(equivSetoidCoe s).symm ((equivSetoid R).comap fun a => P.partOf a.property),
    le_equivSetoidCoe_symm_comap_partOf P (equivSetoid R)⟩
  left_inv Q := Subtype.ext <| by
    dsimp only
    rw [OrderIso.apply_symm_apply, comap_ker_refinementParent, OrderIso.symm_apply_apply]
  right_inv R := by
    dsimp only
    rw [OrderIso.symm_apply_eq]
    apply Setoid.comap_injective _ P.partOf_subtype_surjective
    rw [comap_ker_refinementParent, OrderIso.apply_symm_apply]
  map_rel_iff' {Q Q'} := by
    rw [Equiv.coe_fn_mk, OrderIso.le_iff_le,
      ← Setoid.comap_le_comap_iff_of_surjective P.partOf_subtype_surjective,
      comap_ker_refinementParent, comap_ker_refinementParent, OrderIso.le_iff_le,
      Subtype.coe_le_coe]

private theorem iciOrderIso_apply (P : Finpartition s) (Q : Set.Ici P) :
    P.iciOrderIso Q = equivSetoid.symm (Setoid.ker (refinementParent Q.property)) :=
  rfl

private theorem coe_iciOrderIso_symm_apply (P : Finpartition s)
    (R : Finpartition (univ : Finset P.parts)) :
    (P.iciOrderIso.symm R).val =
      (equivSetoidCoe s).symm ((equivSetoid R).comap fun a => P.partOf a.property) :=
  rfl

-- The next three lemmas simplify `iciOrderIso` before `Finset.univ_eq_attach` rewrites its type.
/-- The partition of the parts of `P` attached to a partition `Q` that `P` refines puts two parts of
`P` together exactly when one part of `Q` contains both. -/
@[simp↓]
theorem mem_part_iciOrderIso_iff {P : Finpartition s} {Q : Set.Ici P} {b c : P.parts} :
    c ∈ (P.iciOrderIso Q).part b ↔ ∃ d ∈ Q.val.parts, b.val ⊆ d ∧ c.val ⊆ d := by
  rw [← equivSetoid_rel, iciOrderIso_apply, OrderIso.apply_symm_apply, Setoid.ker_def,
    refinementParent_eq_iff]
  refine ⟨fun h => ⟨_, (refinementParent Q.property c).property, h, le_refinementParent _ c⟩,
    fun ⟨d, hd, hbd, hcd⟩ => ?_⟩
  rwa [(refinementParent_eq_iff Q.property (A := ⟨d, hd⟩)).2 hcd]

/-- The partition of `s` attached to a partition `R` of the parts of `P` puts two points of `s`
together exactly when `R` puts the parts of `P` through them together. -/
@[simp↓]
theorem mem_part_iciOrderIso_symm_iff {P : Finpartition s}
    {R : Finpartition (univ : Finset P.parts)} {a b : α} :
    b ∈ (P.iciOrderIso.symm R).val.part a ↔
      ∃ (ha : a ∈ s) (hb : b ∈ s), P.partOf hb ∈ R.part (P.partOf ha) := by
  rw [coe_iciOrderIso_symm_apply, mem_part_equivSetoidCoe_symm]
  simp only [Setoid.comap_rel, equivSetoid_rel]

/-- The partition of the parts of `P` attached to a partition `Q` that `P` refines has as many parts
as `Q`. -/
@[simp↓]
theorem card_parts_iciOrderIso (P : Finpartition s) (Q : Set.Ici P) :
    #(P.iciOrderIso Q).parts = #Q.val.parts := by
  rw [iciOrderIso_apply, equivSetoid_symm_apply, Setoid.card_parts_blocks,
    Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (refinementParent_surjective _)),
    Nat.card_eq_fintype_card, Fintype.card_coe]

end Ici

end Finpartition
