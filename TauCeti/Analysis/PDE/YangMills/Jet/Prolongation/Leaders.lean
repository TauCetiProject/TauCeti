/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Prolongation.Labels
public import Mathlib.Logic.Equiv.Set

/-!
# Free and leading jet coordinates

In a temporal component the leader takes two derivatives in a chosen spatial
direction `p`, on top of purely spatial derivatives. In the other components
the two distinguished derivatives are in time. The split exhausts every jet
slot and is compatible with increasing the order.
-/

public section

noncomputable section

namespace TauCeti.YangMillsJet.Prolongation

open Finsupp

variable {σ α β V : Type*} {m n : ℕ}

/-- Append two derivatives in arbitrary directions. -/
@[expose] def shift (I : Multi σ m) (k l : σ) : Multi σ (m + 2) :=
  ⟨I.val + single k 1 + single l 1, by
    rw [map_add, map_add, degree_single, degree_single]
    exact Nat.add_le_add_right I.property 2⟩

@[simp] theorem degree_shift (I : Multi σ m) (k l : σ) :
    (shift I k l).val.degree = I.val.degree + 2 := by
  simp only [shift, map_add, degree_single]

/-- Appending the same two derivatives preserves distinct multi-indices. -/
theorem shift_injective (k l : σ) : Function.Injective (fun I : Multi σ m ↦ shift I k l) := by
  intro I J h
  exact Subtype.ext (add_right_cancel (add_right_cancel (congrArg Subtype.val h)))

theorem shift_same (I : Multi σ m) (k : σ) :
    (shift I k k).val = I.val + single k 2 := by
  simp only [shift, add_assoc, ← single_add]

/-- A double shift can be undone exactly when the corresponding count is at least two. -/
theorem exists_shift_same (K : Multi σ (m + 2)) (k : σ) :
    (∃ I : Multi σ m, shift I k k = K) ↔ 2 ≤ K.val k := by
  constructor
  · rintro ⟨I, rfl⟩
    simp [shift_same]
  intro h
  have he := tsub_add_cancel_of_le (single_le_iff.mpr h)
  have hd := K.property
  rw [← he, map_add, degree_single] at hd
  refine ⟨⟨K.val - single k 2, Nat.le_of_add_le_add_right hd⟩, Subtype.ext ?_⟩
  rw [shift_same]
  exact he

variable (p : σ)

/-- Field slot assigned to a row. The slots of a diagonal block are recovered jointly
by inverting that block. -/
def leader : Row σ α β m → Slot σ α β (m + 2)
  | .inl (a, I) => (.inl a, shift (spatial I) (some p) (some p))
  | .inr (b, I) => (.inr b, shift I none none)

theorem leader_inl (a : α) (I : Multi σ m) :
    leader p (.inl (a, I) : Row σ α β m) =
      (.inl a, shift (spatial I) (some p) (some p)) := (rfl)

theorem leader_inr (b : β) (I : Multi (Option σ) m) :
    leader p (.inr (b, I) : Row σ α β m) = (.inr b, shift I none none) := (rfl)

/-- Each chosen leading slot belongs to exactly one row. -/
theorem leader_injective :
    Function.Injective (leader (α := α) (β := β) (m := m) p) := by
  rintro (⟨a, I⟩ | ⟨b, I⟩) (⟨a', J⟩ | ⟨b', J⟩) <;>
    simp [leader, (shift_injective _ _).eq_iff, spatial_injective.eq_iff]

@[simp] theorem degree_leader (i : Row σ α β m) :
    (leader p i).2.val.degree = (label i).2.val.degree + 2 := by
  rcases i with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [leader]

@[simp] theorem leader_raiseRow (h : m ≤ n) (i : Row σ α β m) :
    leader p (raiseRow h i) = raiseSlot (Nat.add_le_add_right h 2) (leader p i) := by
  rcases i with ⟨_, _⟩ | ⟨_, _⟩
  · rw [raiseRow_inl, leader_inl, leader_inl, spatial_raise]
    rfl
  rw [raiseRow_inr, leader_inr, leader_inr]
  rfl

/-- Even two or more distinguished spatial indices cannot make a temporal
component a leader in the presence of any time derivative. -/
theorem mem_range_leader_inl (a : α) (K : Multi (Option σ) (m + 2)) :
    ((Sum.inl a, K) : Slot σ α β (m + 2)) ∈ Set.range (leader p) ↔
      K.val none = 0 ∧ 2 ≤ K.val (some p) := by
  constructor
  · rintro ⟨⟨a', I⟩ | ⟨b, I⟩, h⟩
    · have he : shift (spatial I) (some p) (some p) = K := congrArg Prod.snd h
      subst K
      simp [shift_same]
    simp [leader] at h
  rintro ⟨ht, hk⟩
  obtain ⟨J, rfl⟩ := (exists_shift_same K _).mpr hk
  obtain ⟨I, rfl⟩ := (mem_range_spatial J).mpr (by simpa [shift_same] using ht)
  exact ⟨.inl (a, I), rfl⟩

/-- An evolution component is a leader exactly from two time derivatives onward. -/
theorem mem_range_leader_inr (b : β) (K : Multi (Option σ) (m + 2)) :
    ((Sum.inr b, K) : Slot σ α β (m + 2)) ∈ Set.range (leader p) ↔
      2 ≤ K.val none := by
  rw [← exists_shift_same]
  constructor
  · rintro ⟨⟨a, I⟩ | ⟨b', I⟩, h⟩
    · simp [leader] at h
    exact ⟨I, congrArg Prod.snd h⟩
  rintro ⟨I, rfl⟩
  exact ⟨.inr (b, I), rfl⟩

/-- The complementary jet coordinates. -/
abbrev Free (p : σ) (α β : Type*) (m : ℕ) :=
  {s : Slot σ α β (m + 2) // s ∉ Set.range (leader p)}

/-- The decomposition into leading and free slots, without reordering the components. -/
def splitSlot : Row σ α β m ⊕ Free p α β m ≃ Slot σ α β (m + 2) := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective _ (leader_injective p)) (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range (leader p)))

@[simp] theorem splitSlot_inl (i : Row σ α β m) :
    splitSlot p (.inl i) = leader p i := by simp [splitSlot]

@[simp] theorem splitSlot_inr (s : Free p α β m) :
    splitSlot p (.inr s) = s.val := by simp [splitSlot]

/-- Assemble a jet from its free coordinates and the proposed values of the leaders. -/
def fill (y : Free p α β m → V) (z : Row σ α β m → V) (s : Slot σ α β (m + 2)) : V :=
  Sum.elim z y ((splitSlot p).symm s)

@[simp] theorem fill_leader (y : Free p α β m → V) (z : Row σ α β m → V) (i : Row σ α β m) :
    fill p y z (leader p i) = z i := by
  rw [fill, ← splitSlot_inl, Equiv.symm_apply_apply, Sum.elim_inl]

@[simp] theorem fill_free (y : Free p α β m → V) (z : Row σ α β m → V) (s : Free p α β m) :
    fill p y z s.val = y s := by
  rw [fill, ← splitSlot_inr, Equiv.symm_apply_apply, Sum.elim_inr]

@[simp] theorem fill_restrict (x : Slot σ α β (m + 2) → V) :
    fill p (fun s ↦ x s.val) (fun i ↦ x (leader p i)) = x := by
  funext s
  obtain ⟨i | t, rfl⟩ := (splitSlot p).surjective s
  · rw [splitSlot_inl, fill_leader]
  rw [splitSlot_inr, fill_free]

end TauCeti.YangMillsJet.Prolongation
