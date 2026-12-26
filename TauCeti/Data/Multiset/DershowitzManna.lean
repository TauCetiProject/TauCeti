/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.Logic.Hydra
public import TauCeti.Logic.Relation

/-!
# The Dershowitz–Manna extension of an arbitrary relation

For a relation `r` on `α`, the multiset `M` lies below the multiset `N` in the Dershowitz–Manna
extension `Multiset.DershowitzManna r` when `M` arises from `N` by replacing a nonempty
submultiset `Z` by a multiset `Y` each of whose members lies below some member of `Z`
(Dershowitz and Manna, *Proving termination with multiset orderings*, Comm. ACM 22 (1979)).
Mathlib's `Multiset.IsDershowitzMannaLT` is the case of the strict order of a preorder
(`Multiset.isDershowitzMannaLT_iff_dershowitzManna`), and Mathlib proves it well-founded for a
well-founded preorder.

Here `r` is arbitrary, in particular not assumed transitive. This is the generality needed to
compare the arguments of two terms in the recursive (multiset) path order on first-order terms,
whose well-foundedness is proved by an accessibility argument that does not use transitivity.

## Main results

* `Multiset.DershowitzManna.transGen_cutExpand`: one Dershowitz–Manna step is a chain of steps of
  Mathlib's `Relation.CutExpand r`, each replacing a single member by members below it; for an
  irreflexive `r` the two relations have the same transitive closure
  (`Multiset.transGen_dershowitzManna_iff`).
* `Multiset.acc_dershowitzManna`: a multiset all of whose members are accessible for `r` is
  accessible for `Multiset.DershowitzManna r`.
* `WellFounded.dershowitzManna`: the Dershowitz–Manna extension of a well-founded relation is
  well-founded.

The proofs reduce to Mathlib's accessibility results for `Relation.CutExpand`
(`Acc.cutExpand`, `Relation.acc_of_singleton`), the multiset form of the hydra game, through the
general fact `Relation.reflTransGen_cutExpand_add` proved here, which replaces the members of a
multiset one at a time by members below them, and `Acc.not_rel_self` from
`TauCeti.Logic.Relation`, that an accessible element is not related to itself.

The decomposition of a Dershowitz–Manna step into single-member steps (induction on the replaced
submultiset, splitting off the members below its head with `Multiset.filter`), and the converse
for the transitive closures, adapt the proof of `Multiset.wellFounded_isDershowitzMannaLT` in
Mathlib's `Mathlib/Data/Multiset/DershowitzManna.lean` by Haitian Wang and Malvin Gattinger, which
is in turn inspired by the theorem `mOrd_wf` of the Coq library CoLoR.
-/

public section

open Relation

namespace Multiset

variable {α : Type*} {r s : α → α → Prop} {M N : Multiset α}

/-- The Dershowitz–Manna extension of a relation `r` on `α` to multisets over `α`: `M` lies below
`N` when `M = X + Y` and `N = X + Z` for multisets `X`, `Y`, `Z` with `Z ≠ 0` and every member of
`Y` below some member of `Z` in `r`. Nothing is assumed of `r`; for the strict order of a preorder
this is Mathlib's `Multiset.IsDershowitzMannaLT`. -/
def DershowitzManna (r : α → α → Prop) (M N : Multiset α) : Prop :=
  ∃ X Y Z, Z ≠ 0 ∧ M = X + Y ∧ N = X + Z ∧ ∀ y ∈ Y, ∃ z ∈ Z, r y z

theorem dershowitzManna_iff : DershowitzManna r M N ↔
    ∃ X Y Z, Z ≠ 0 ∧ M = X + Y ∧ N = X + Z ∧ ∀ y ∈ Y, ∃ z ∈ Z, r y z :=
  Iff.rfl

/-- If a Dershowitz–Manna step does not decrease cardinality, the replacement
multiset is nonempty as well. -/
theorem DershowitzManna.exists_add_of_card_le (h : DershowitzManna r M N)
    (hc : N.card ≤ M.card) :
    ∃ X Y Z, Y ≠ 0 ∧ M = X + Y ∧ N = X + Z ∧ ∀ y ∈ Y, ∃ z ∈ Z, r y z := by
  obtain ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩ := h
  simp only [card_add, Nat.add_le_add_iff_left] at hc
  exact ⟨X, Y, Z, card_pos.mp ((card_pos.mpr hZ).trans_le hc), rfl, rfl, hYZ⟩

/-- In a Dershowitz–Manna step, every member of the smaller multiset is a member of the larger
one or lies below one. -/
theorem DershowitzManna.exists_mem_eq_or_rel (h : DershowitzManna r M N) {y : α} (hy : y ∈ M) :
    ∃ x ∈ N, y = x ∨ r y x := by
  obtain ⟨X, Y, Z, -, rfl, rfl, hYZ⟩ := h
  rcases mem_add.1 hy with hX | hY
  · exact ⟨y, mem_add.2 (.inl hX), .inl rfl⟩
  · obtain ⟨z, hz, hyz⟩ := hYZ y hY
    exact ⟨z, mem_add.2 (.inr hz), .inr hyz⟩

/-- Mathlib's Dershowitz–Manna order of a preorder is the extension of its strict order. -/
theorem isDershowitzMannaLT_iff_dershowitzManna [Preorder α] :
    IsDershowitzMannaLT M N ↔ DershowitzManna (· < ·) M N := by
  simp [IsDershowitzMannaLT, DershowitzManna]

/-- The Dershowitz–Manna extension is monotone in the relation. -/
theorem DershowitzManna.mono (h : r ≤ s) (hMN : DershowitzManna r M N) :
    DershowitzManna s M N := by
  obtain ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩ := hMN
  exact ⟨X, Y, Z, hZ, rfl, rfl, fun y hy ↦ (hYZ y hy).imp fun z ↦ And.imp_right (h y z)⟩

/-- The first `CutExpand` step of a Dershowitz–Manna step from `X + a ::ₘ Z`: it replaces `a` by
the members of `Y` lying below `a`, and leaves the other members of `Y` to members of `Z`. -/
private theorem exists_cutExpand_add_cons (a : α) (X Y Z : Multiset α)
    (hY : ∀ y ∈ Y, ∃ z ∈ a ::ₘ Z, r y z) :
    ∃ Y₁ Y₂, Y = Y₁ + Y₂ ∧ (∀ y ∈ Y₂, ∃ z ∈ Z, r y z) ∧
      CutExpand r (X + Y₁ + Z) (X + a ::ₘ Z) := by
  classical
  refine ⟨Y.filter (r · a), Y.filter (¬ r · a), (filter_add_not (r · a) Y).symm, ?_, ?_⟩
  · intro y hy
    rw [mem_filter] at hy
    obtain ⟨z, hz, hyz⟩ := hY y hy.1
    rcases mem_cons.1 hz with rfl | hz
    · exact absurd hyz hy.2
    · exact ⟨z, hz, hyz⟩
  · have : CutExpand r (Y.filter (r · a)) {a} := cutExpand_singleton fun y hy ↦ (mem_filter.1 hy).2
    rw [← singleton_add]
    convert (cutExpand_add_left (X + Z)).2 this using 1 <;> ac_rfl

/-- If every member of `Y` lies below some member of `Z`, replacing the members of `Z` one at a
time by members of `Y` below them leads from `X + Z` to `X + Y`; with `Z = 0` this takes no
step. -/
theorem _root_.Relation.reflTransGen_cutExpand_add {X Y Z : Multiset α}
    (h : ∀ y ∈ Y, ∃ z ∈ Z, r y z) : ReflTransGen (CutExpand r) (X + Y) (X + Z) := by
  induction Z using Multiset.induction generalizing X Y with
  | empty =>
    obtain rfl : Y = 0 := eq_zero_of_forall_notMem fun y hy ↦ by simpa using h y hy
    exact .refl
  | cons a Z ih =>
    obtain ⟨Y₁, Y₂, rfl, hY₂, step⟩ := exists_cutExpand_add_cons a X Y Z h
    exact .tail (by simpa [add_assoc] using ih (X := X + Y₁) hY₂) step

/-- A Dershowitz–Manna step is a chain of `CutExpand` steps, each replacing one member of the
larger multiset by members below it. No hypothesis on `r` is needed. -/
theorem DershowitzManna.transGen_cutExpand (h : DershowitzManna r M N) :
    TransGen (CutExpand r) M N := by
  obtain ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩ := h
  obtain ⟨a, ha⟩ := exists_mem_of_ne_zero hZ
  obtain ⟨Z, rfl⟩ := exists_cons_of_mem ha
  obtain ⟨Y₁, Y₂, rfl, hY₂, step⟩ := exists_cutExpand_add_cons a X Y Z hYZ
  exact .tail' (by simpa [add_assoc] using reflTransGen_cutExpand_add (X := X + Y₁) hY₂) step

/-- For an irreflexive relation, a `CutExpand` step is a Dershowitz–Manna step, replacing a single
member. -/
theorem _root_.Relation.CutExpand.dershowitzManna [Std.Irrefl r] (h : CutExpand r M N) :
    DershowitzManna r M N := by
  classical
  obtain ⟨t, a, hr, ha, rfl⟩ := cutExpand_iff.1 h
  refine ⟨N.erase a, t, {a}, singleton_ne_zero a, rfl, ?_, by simpa using hr⟩
  rw [add_comm, singleton_add, cons_erase ha]

/-- For an irreflexive relation, the Dershowitz–Manna extension and `CutExpand` have the same
transitive closure. -/
theorem transGen_dershowitzManna_iff [Std.Irrefl r] :
    TransGen (DershowitzManna r) M N ↔ TransGen (CutExpand r) M N :=
  ⟨fun h ↦ h.trans_induction_on (fun h ↦ h.transGen_cutExpand) fun _ _ ↦ .trans,
    TransGen.mono (fun _ _ ↦ CutExpand.dershowitzManna) M N⟩

/-- A multiset all of whose members are accessible for `r` is accessible for the
Dershowitz–Manna extension of `r`. -/
theorem acc_dershowitzManna (h : ∀ x ∈ N, Acc r x) : Acc (DershowitzManna r) N := by
  -- Restricted to pairs with an accessible upper member, `r` becomes irreflexive, so Mathlib's
  -- accessibility results for `CutExpand` apply to it.
  let r' : α → α → Prop := fun a b ↦ r a b ∧ Acc r b
  have : Std.Irrefl r' := ⟨fun a ha ↦ ha.2.not_rel_self ha.1⟩
  have hN : Acc (TransGen (CutExpand r')) N :=
    (acc_of_singleton fun a ha ↦ (Subrelation.accessible (fun h ↦ h.1) (h a ha)).cutExpand).transGen
  induction hN with
  | intro N _ ih =>
  refine ⟨_, fun M hMN ↦ ih M ?_ ?_⟩
  · obtain ⟨X, Y, Z, hZ, rfl, rfl, hYZ⟩ := hMN
    refine DershowitzManna.transGen_cutExpand ⟨X, Y, Z, hZ, rfl, rfl, fun y hy ↦ ?_⟩
    obtain ⟨z, hz, hyz⟩ := hYZ y hy
    exact ⟨z, hz, hyz, h z (mem_add.2 (.inr hz))⟩
  · intro x hx
    obtain ⟨z, hz, rfl | hxz⟩ := hMN.exists_mem_eq_or_rel hx
    · exact h x hz
    · exact (h z hz).inv hxz

/-- The Dershowitz–Manna extension of a well-founded relation is well-founded. Mathlib's
`Multiset.wellFounded_isDershowitzMannaLT` is the case of the strict order of a preorder. -/
theorem _root_.WellFounded.dershowitzManna (hr : WellFounded r) :
    WellFounded (DershowitzManna r) :=
  ⟨fun _ ↦ acc_dershowitzManna fun x _ ↦ hr.apply x⟩

end Multiset
