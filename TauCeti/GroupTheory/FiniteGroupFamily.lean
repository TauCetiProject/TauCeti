/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FiniteGrp
public import TauCeti.Algebra.Group.FiniteStructure
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma

/-!
# Finite families of finite groups of bounded order

The bounded family is a subtype of `TauCeti.IsoClass`, using its existing class map and
isomorphism criterion. Multiplication tables are used only to prove that this subtype is finite.
`BoundedGroupIsoClass.mk` introduces any finite group of bounded order;
`BoundedGroupIsoClass.card_le` and `BoundedGroupIsoClass.eq_iff_nonempty_mulEquiv` describe
its representatives. The `Finite (BoundedGroupIsoClass B)` instance proves that this family
is finite. `existsUnique_boundedGroupIsoClass_mulEquiv` gives unique coverage.
-/

public section

namespace TauCeti

/-- A multiplication table on a standard finite carrier of size at most `B`. -/
private structure GroupTable (B : ℕ) where
  /-- The cardinality of the standard carrier, bounded by `B`. -/
  card : Fin (B + 1)
  /-- The group structure on the universe-lifted standard finite carrier. -/
  group : Group (ULift (Fin card))

/-- The standard carrier of a bounded group table. -/
private abbrev GroupTable.Carrier {B : ℕ} (T : GroupTable B) := ULift (Fin T.card)

private noncomputable instance groupTableGroup {B : ℕ} (T : GroupTable B) : Group T.Carrier :=
  T.group
private noncomputable instance {B : ℕ} (T : GroupTable B) : Fintype T.Carrier :=
  inferInstanceAs (Fintype (ULift (Fin T.card)))

private noncomputable instance (B : ℕ) : Finite (GroupTable B) := by
  let e : GroupTable B ≃ Σ n : Fin (B + 1), Group (ULift (Fin n)) :=
    { toFun := fun T ↦ ⟨T.card, T.group⟩
      invFun := fun T ↦ ⟨T.1, T.2⟩
      left_inv := fun T ↦ by cases T; rfl
      right_inv := fun T ↦ by cases T; rfl }
  exact Finite.of_equiv _ e.symm

/-- A bounded table has bounded order. -/
private theorem GroupTable.card_le {B : ℕ} (T : GroupTable B) : Nat.card T.Carrier ≤ B := by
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
@[simp] theorem mk_representative {B : ℕ} (C : BoundedGroupIsoClass B) :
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
noncomputable def mk {B : ℕ} (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G ≤ B) : BoundedGroupIsoClass B := by
  refine ⟨IsoClass.mk G, ?_⟩
  obtain ⟨H, hH⟩ := IsoClass.exists_mk_eq (IsoClass.mk G)
  obtain ⟨e⟩ := IsoClass.mk_eq_mk_iff.mp hH
  refine ⟨H, hH, ?_⟩
  simpa only [Nat.card_congr e.toEquiv] using hG

/-- The introduction map preserves the existing isomorphism class. -/
@[simp] theorem val_mk {B : ℕ} (G : Type*) [Group G] [Finite G] (hG : Nat.card G ≤ B) :
    (mk G hG).val = IsoClass.mk G := by
  rfl

/-- Equality in the bounded family is exactly isomorphism of the chosen carriers. -/
theorem eq_iff_nonempty_mulEquiv {B : ℕ} {C D : BoundedGroupIsoClass B} :
    C = D ↔ Nonempty (C.Carrier ≃* D.Carrier) := by
  rw [Subtype.ext_iff, ← mk_representative C, ← mk_representative D]
  exact IsoClass.mk_eq_mk_iff

/-- A finite group is isomorphic to the representative of its introduced class. -/
theorem nonempty_mulEquiv_mk {B : ℕ} (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G ≤ B) : Nonempty (G ≃* (mk G hG).Carrier) := by
  apply IsoClass.mk_eq_mk_iff.mp
  exact (mk_representative (mk G hG)).symm

/-- Two introductions are equal exactly when the original finite groups are isomorphic.
The groups may lie in different universes, and each has its own bound witness. -/
@[simp] theorem mk_eq_mk_iff {B : ℕ} {G H : Type*} [Group G] [Finite G]
    [Group H] [Finite H] (hG : Nat.card G ≤ B) (hH : Nat.card H ≤ B) :
    mk G hG = mk H hH ↔ Nonempty (G ≃* H) := by
  rw [Subtype.ext_iff, val_mk, val_mk, IsoClass.mk_eq_mk_iff]

/-- Introducing the chosen carrier recovers its bounded isomorphism class. -/
@[simp] theorem mk_carrier {B : ℕ} (C : BoundedGroupIsoClass B) :
    mk C.Carrier C.card_le = C := by
  apply Subtype.ext
  rw [val_mk]
  exact C.mk_representative

/-- Every bounded class is introduced by a finite representative of bounded order. -/
theorem exists_mk_eq {B : ℕ} (C : BoundedGroupIsoClass B) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (hG : Nat.card G ≤ B), mk G hG = C :=
  ⟨C.Carrier, inferInstance, inferInstance, C.card_le, mk_carrier C⟩

/-- Distinct indices represent nonisomorphic finite groups. -/
theorem not_nonempty_mulEquiv_of_ne {B : ℕ} {C D : BoundedGroupIsoClass B}
    (hCD : C ≠ D) : ¬ Nonempty (C.Carrier ≃* D.Carrier) :=
  fun h ↦ hCD (eq_iff_nonempty_mulEquiv.mpr h)

end BoundedGroupIsoClass

/-- Transport a bounded finite group to a standard carrier. The inverse of `e` transfers
its group structure to that carrier, so the multiplication dictionary is fixed by this
construction rather than inferred from another representative. -/
private noncomputable def GroupTable.ofFinite {B : ℕ} (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G ≤ B) : GroupTable B :=
  let e : G ≃ ULift (Fin (Nat.card G)) :=
    (Finite.equivFin G).trans Equiv.ulift.symm
  { card := ⟨Nat.card G, Nat.lt_succ_of_le hG⟩
    group := e.symm.group }

/-- The standard table carries exactly the group structure transported along the inverse
of the finite-carrier equivalence; its `mulEquiv` returns to the original group. -/
private theorem GroupTable.nonempty_mulEquiv_ofFinite {B : ℕ} (G : Type*)
    [Group G] [Finite G] (hG : Nat.card G ≤ B) :
    @Nonempty (@MulEquiv (GroupTable.ofFinite G hG).Carrier G
      (GroupTable.ofFinite G hG).group.toMul inferInstance) := by
  let e : G ≃ ULift (Fin (Nat.card G)) :=
    (Finite.equivFin G).trans Equiv.ulift.symm
  -- Unfold only this private transport: both dictionaries come from e.symm.group.
  change @Nonempty (@MulEquiv (ULift (Fin (Nat.card G))) G e.symm.mul inferInstance)
  exact ⟨e.symm.mulEquiv⟩

/-- There are only finitely many isomorphism classes of groups of order at most `B`. -/
noncomputable instance (B : ℕ) : Finite (BoundedGroupIsoClass B) := by
  let f : GroupTable B → BoundedGroupIsoClass B :=
    fun T ↦ BoundedGroupIsoClass.mk T.Carrier T.card_le
  apply Finite.of_surjective f
  intro C
  let T := GroupTable.ofFinite C.Carrier C.card_le
  have hTG : @Nonempty (@MulEquiv T.Carrier C.Carrier T.group.toMul inferInstance) :=
    GroupTable.nonempty_mulEquiv_ofFinite C.Carrier C.card_le
  refine ⟨T, Subtype.ext ?_⟩
  exact (BoundedGroupIsoClass.val_mk T.Carrier T.card_le).trans
    ((IsoClass.mk_eq_mk_iff.mpr hTG).trans C.mk_representative)

/-- Every finite group of order at most `B` is isomorphic to a unique member of the bounded family.
-/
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
