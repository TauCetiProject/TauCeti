/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FiniteGrp
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma

/-!
# Finite families of finite groups of bounded order

The bounded family is a subtype of `TauCeti.IsoClass`, using its existing class map and
isomorphism criterion. Multiplication tables are used only to prove that this subtype is finite.
`BoundedGroupIsoClass.mk` introduces any finite group of bounded order;
`BoundedGroupIsoClass.card_le` and `BoundedGroupIsoClass.eq_iff_nonempty_mulEquiv` describe
its representatives. `existsUnique_boundedGroupIsoClass_mulEquiv` gives unique coverage.
-/

public section

namespace TauCeti

/-- There are finitely many group structures on a finite type: multiplication determines
all fields of the group structure. -/
noncomputable instance finite_groupStructure (α : Type*) [Finite α] : Finite (Group α) :=
  Finite.of_injective (fun g : Group α ↦ @Mul.mul α g.toMul)
    (fun _ _ h ↦ Group.ext h)

/-- A multiplication table on a standard finite carrier of size at most `B`. -/
structure GroupTable (B : ℕ) where
  /-- The cardinality of the standard carrier, bounded by `B`. -/
  card : Fin (B + 1)
  /-- The group structure on the universe-lifted standard finite carrier. -/
  group : Group (ULift (Fin card))

/-- The standard carrier of a bounded group table. -/
abbrev GroupTable.Carrier {B : ℕ} (T : GroupTable B) := ULift (Fin T.card)

noncomputable instance groupTableGroup {B : ℕ} (T : GroupTable B) : Group T.Carrier := T.group
noncomputable instance {B : ℕ} (T : GroupTable B) : Fintype T.Carrier :=
  inferInstanceAs (Fintype (ULift (Fin T.card)))

noncomputable instance (B : ℕ) : Finite (GroupTable B) := by
  let e : GroupTable B ≃ Σ n : Fin (B + 1), Group (ULift (Fin n)) :=
    { toFun := fun T ↦ ⟨T.card, T.group⟩
      invFun := fun T ↦ ⟨T.1, T.2⟩
      left_inv := fun T ↦ by cases T; rfl
      right_inv := fun T ↦ by cases T; rfl }
  exact Finite.of_equiv _ e.symm

/-- A bounded table has bounded order. -/
theorem GroupTable.card_le {B : ℕ} (T : GroupTable B) : Nat.card T.Carrier ≤ B := by
  simpa [GroupTable.Carrier] using Nat.le_of_lt_succ T.card.isLt

/-- The isomorphism classes having a finite representative of order at most `B`.
The underlying class belongs to the existing `IsoClass`; no new quotient is introduced. -/
abbrev BoundedGroupIsoClass (B : ℕ) :=
  {c : IsoClass // ∃ H : FiniteGrp.{0}, IsoClass.mk H = c ∧ Nat.card H ≤ B}

namespace BoundedGroupIsoClass

/-- A chosen finite representative of a bounded isomorphism class. -/
noncomputable def representative {B : ℕ} (C : BoundedGroupIsoClass B) : FiniteGrp.{0} :=
  Classical.choose C.property

/-- The chosen representative has the underlying isomorphism class. -/
theorem mk_representative {B : ℕ} (C : BoundedGroupIsoClass B) :
    IsoClass.mk C.representative = C.val :=
  (Classical.choose_spec C.property).1

/-- The chosen carrier of a bounded finite-group isomorphism class. -/
abbrev Carrier {B : ℕ} (C : BoundedGroupIsoClass B) : Type := C.representative

noncomputable instance carrierGroup {B : ℕ} (C : BoundedGroupIsoClass B) : Group C.Carrier :=
  inferInstanceAs (Group C.representative)
noncomputable instance {B : ℕ} (C : BoundedGroupIsoClass B) : Finite C.Carrier :=
  inferInstanceAs (Finite C.representative)
noncomputable instance {B : ℕ} (C : BoundedGroupIsoClass B) : Fintype C.Carrier :=
  Fintype.ofFinite C.Carrier

/-- Every chosen carrier in the bounded family has order at most `B`. -/
theorem card_le {B : ℕ} (C : BoundedGroupIsoClass B) : Nat.card C.Carrier ≤ B :=
  (Classical.choose_spec C.property).2

/-- Introduce a finite group of order at most `B` into the bounded family. -/
noncomputable abbrev mk {B : ℕ} (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G ≤ B) : BoundedGroupIsoClass B := by
  refine ⟨IsoClass.mk G, ?_⟩
  obtain ⟨H, hH⟩ := IsoClass.exists_mk_eq (IsoClass.mk G)
  obtain ⟨e⟩ := IsoClass.mk_eq_mk_iff.mp hH
  refine ⟨H, hH, ?_⟩
  simpa only [Nat.card_congr e.toEquiv] using hG

/-- The introduction map preserves the existing isomorphism class. -/
theorem mk_val {B : ℕ} (G : Type*) [Group G] [Finite G] (hG : Nat.card G ≤ B) :
    (mk G hG).val = IsoClass.mk G := rfl

/-- Equality in the bounded family is exactly isomorphism of the chosen carriers. -/
theorem eq_iff_nonempty_mulEquiv {B : ℕ} {C D : BoundedGroupIsoClass B} :
    C = D ↔ Nonempty (C.Carrier ≃* D.Carrier) := by
  rw [← IsoClass.mk_eq_mk_iff]
  change C = D ↔ IsoClass.mk C.representative = IsoClass.mk D.representative
  rw [mk_representative, mk_representative]
  exact Subtype.ext_iff

/-- A finite group is isomorphic to the representative of its introduced class. -/
theorem nonempty_mulEquiv_mk {B : ℕ} (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G ≤ B) : Nonempty (G ≃* (mk G hG).Carrier) := by
  apply IsoClass.mk_eq_mk_iff.mp
  exact (mk_representative (mk G hG)).symm

/-- Distinct indices represent nonisomorphic finite groups. -/
theorem not_nonempty_mulEquiv_of_ne {B : ℕ} {C D : BoundedGroupIsoClass B}
    (hCD : C ≠ D) : ¬ Nonempty (C.Carrier ≃* D.Carrier) :=
  fun h ↦ hCD (eq_iff_nonempty_mulEquiv.mpr h)

end BoundedGroupIsoClass

noncomputable instance (B : ℕ) : Finite (BoundedGroupIsoClass B) := by
  let f : GroupTable B → BoundedGroupIsoClass B :=
    fun T ↦ BoundedGroupIsoClass.mk T.Carrier T.card_le
  apply Finite.of_surjective f
  intro C
  let G := C.Carrier
  let e : G ≃ ULift (Fin (Nat.card G)) :=
    (Finite.equivFin G).trans Equiv.ulift.symm
  let T : GroupTable B :=
    { card := ⟨Nat.card G, Nat.lt_succ_of_le C.card_le⟩
      group := e.symm.group }
  let _ : Group T.Carrier := T.group
  have hTG : @Nonempty (@MulEquiv T.Carrier G T.group.toMul inferInstance) := by
    change @Nonempty (@MulEquiv (ULift (Fin (Nat.card G))) G e.symm.mul inferInstance)
    exact ⟨e.symm.mulEquiv⟩
  refine ⟨T, Subtype.ext ?_⟩
  change IsoClass.mk T.Carrier = C.val
  exact (IsoClass.mk_eq_mk_iff.mpr hTG).trans C.mk_representative

/-- Every finite group of order at most `B` is isomorphic to a unique member of the bounded family.
The witness and uniqueness use the existing `IsoClass` API. -/
theorem existsUnique_boundedGroupIsoClass_mulEquiv (B : ℕ) (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G ≤ B) :
    ∃! C : BoundedGroupIsoClass B, Nonempty (G ≃* C.Carrier) := by
  let C := BoundedGroupIsoClass.mk G hG
  have hGC : Nonempty (G ≃* C.Carrier) := BoundedGroupIsoClass.nonempty_mulEquiv_mk G hG
  refine ⟨C, hGC, ?_⟩
  intro D hGD
  apply BoundedGroupIsoClass.eq_iff_nonempty_mulEquiv.mpr
  exact Nonempty.map2 (fun f g ↦ f.symm.trans g) hGD hGC

end TauCeti
