/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Group.Ext
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Finite families of finite groups of bounded order

Finite groups of order at most a fixed bound have finitely many multiplication tables.  Quotienting
those tables by multiplicative equivalence gives a finite family of pairwise nonisomorphic groups
which covers every finite group of bounded order.
-/

public section

namespace TauCeti

private noncomputable instance finite_groupStructure (α : Type*) [Finite α] : Finite (Group α) :=
  Finite.of_injective
    (fun g : Group α ↦ g.toDivInvMonoid.toMonoid.toMulOne.toMul.mul)
    (fun _ _ h ↦ Group.ext h)

/-- A group multiplication table on a standard finite carrier of size at most `B`. -/
structure GroupTable (B : ℕ) where
  /-- The cardinality of the standard carrier, bounded by `B`. -/
  card : Fin (B + 1)
  /-- The group structure on the universe-lifted standard finite carrier. -/
  group : Group (ULift (Fin card))

/-- The standard carrier of a bounded group table.  The universe lift keeps the table's
multiplication distinct from the arithmetic structure on `Fin n`. -/
@[expose] def GroupTable.Carrier {B : ℕ} (T : GroupTable B) := ULift (Fin T.card)

noncomputable instance {B : ℕ} (T : GroupTable B) : Group T.Carrier :=
  T.group

noncomputable instance {B : ℕ} (T : GroupTable B) : Fintype T.Carrier :=
  inferInstanceAs (Fintype (ULift (Fin T.card)))

noncomputable instance (B : ℕ) : Finite (GroupTable B) := by
  let e : GroupTable B ≃ Σ n : Fin (B + 1), Group (ULift (Fin n)) :=
    { toFun := fun T ↦ ⟨T.card, T.group⟩
      invFun := fun T ↦ ⟨T.1, T.2⟩
      left_inv := fun T ↦ by cases T; rfl
      right_inv := fun T ↦ by cases T; rfl }
  exact Finite.of_equiv _ e.symm

/-- Two bounded group tables are equivalent when their represented groups are isomorphic. -/
def GroupTable.Isomorphic {B : ℕ} (A C : GroupTable B) : Prop :=
  Nonempty (A.Carrier ≃* C.Carrier)

private theorem groupTable_isomorphic_refl {B : ℕ} (A : GroupTable B) : A.Isomorphic A :=
  ⟨MulEquiv.refl _⟩

private theorem groupTable_isomorphic_symm {B : ℕ} {A C : GroupTable B}
    (h : A.Isomorphic C) : C.Isomorphic A :=
  h.map MulEquiv.symm

private theorem groupTable_isomorphic_trans {B : ℕ} {A C D : GroupTable B}
    (hAC : A.Isomorphic C) (hCD : C.Isomorphic D) : A.Isomorphic D :=
  Nonempty.map2 MulEquiv.trans hAC hCD

/-- Isomorphism of bounded group tables as an equivalence relation. -/
def groupTableSetoid (B : ℕ) : Setoid (GroupTable B) where
  r := GroupTable.Isomorphic
  iseqv := ⟨groupTable_isomorphic_refl, groupTable_isomorphic_symm,
    groupTable_isomorphic_trans⟩

/-- Isomorphism classes of group multiplication tables of order at most `B`.

The name distinguishes these bounded isomorphism classes from `TauCeti.FiniteGroupClass`,
the structure encoding a class of finite groups closed under the standard operations. -/
@[expose] def BoundedGroupIsoClass (B : ℕ) := Quotient (groupTableSetoid B)

noncomputable instance (B : ℕ) : Finite (BoundedGroupIsoClass B) :=
  Finite.of_surjective (fun T : GroupTable B ↦ Quotient.mk _ T) Quotient.mk_surjective

/-- The chosen standard carrier of a bounded finite-group isomorphism class. -/
@[expose] def BoundedGroupIsoClass.Carrier {B : ℕ} (C : BoundedGroupIsoClass B) : Type :=
  C.out.Carrier

noncomputable instance {B : ℕ} (C : BoundedGroupIsoClass B) : Group C.Carrier :=
  inferInstanceAs (Group C.out.Carrier)

noncomputable instance {B : ℕ} (C : BoundedGroupIsoClass B) : Fintype C.Carrier :=
  inferInstanceAs (Fintype C.out.Carrier)

/-- Distinct indices in the bounded family represent nonisomorphic groups. -/
theorem BoundedGroupIsoClass.not_nonempty_mulEquiv_of_ne {B : ℕ}
    {C D : BoundedGroupIsoClass B}
    (hCD : C ≠ D) : ¬ Nonempty (C.Carrier ≃* D.Carrier) := by
  intro h
  apply hCD
  rw [← C.out_eq, ← D.out_eq]
  exact Quotient.sound h

/-- Every finite group of order at most `B` is isomorphic to a unique member of the bounded finite
family. -/
theorem existsUnique_finiteGroupClass_mulEquiv (B : ℕ) (G : Type*) [Group G] [Finite G]
    (hG : Nat.card G ≤ B) :
    ∃! C : BoundedGroupIsoClass B, Nonempty (G ≃* C.Carrier) := by
  let e : G ≃ Fin (Nat.card G) := Finite.equivFin G
  let eu : G ≃ ULift (Fin (Nat.card G)) := e.trans Equiv.ulift.symm
  let transported : Group (ULift (Fin (Nat.card G))) := eu.symm.group
  let T : GroupTable B :=
    { card := ⟨Nat.card G, Nat.lt_succ_of_le hG⟩
      group := transported }
  let C : BoundedGroupIsoClass B := Quotient.mk _ T
  have hout : C.out.Isomorphic T := Quotient.exact (C.out_eq.trans rfl)
  have hGT : Nonempty (G ≃* T.Carrier) := by
    exact ⟨MulEquiv.symm eu.symm.mulEquiv⟩
  refine ⟨C, ?_, ?_⟩
  · exact Nonempty.map2 (fun f g ↦ f.trans g.symm) hGT hout
  · intro D hD
    by_contra hne
    apply (BoundedGroupIsoClass.not_nonempty_mulEquiv_of_ne (C := C) (D := D) (Ne.symm hne))
    exact Nonempty.map2 (fun f g ↦ f.symm.trans g)
      (Nonempty.map2 (fun f g ↦ f.trans g.symm) hGT hout) hD

end TauCeti
