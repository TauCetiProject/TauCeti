/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Order.Lattice.Nat

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Hales–Jewett numbers

Using Mathlib's `Combinatorics.Line.exists_mono_in_high_dimension`, we show that
`IsHJBound` holds exactly in dimensions at least `hjNumber` for a nonempty alphabet
and finitely many colours.
-/

public section

namespace Combinatorics

/-- Transport a combinatorial line along an equivalence of its coordinate types. -/
def Line.reindex {α ι ι' : Type*} (l : Line α ι) (e : ι ≃ ι') : Line α ι' where
  idxFun := l.idxFun ∘ e.symm
  proper := l.proper.elim fun i hi =>
    ⟨e i, by simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hi⟩

/-- A point on a reindexed line is the corresponding point with its coordinates reindexed. -/
@[simp] theorem Line.reindex_apply {α ι ι' : Type*} (l : Line α ι) (e : ι ≃ ι') (x : α) :
    l.reindex e x = l x ∘ e.symm := (rfl)

/-- A dimension `n` is a Hales–Jewett bound if every colouring of words in `Fin n → Fin k`
with colours in `κ` has a monochromatic combinatorial line. -/
def IsHJBound (k : ℕ) (κ : Type*) (n : ℕ) : Prop :=
  ∀ C : (Fin n → Fin k) → κ, ∃ l : Line (Fin k) (Fin n), l.IsMono C

/-- The defining condition for a Hales–Jewett bound. -/
@[simp] theorem IsHJBound_iff {k n : ℕ} {κ : Type*} :
    IsHJBound k κ n ↔ ∀ C : (Fin n → Fin k) → κ, ∃ l : Line (Fin k) (Fin n), l.IsMono C :=
  Iff.rfl

/-- The infimum of dimensions satisfying `IsHJBound` for the given alphabet and colour type. -/
noncomputable def hjNumber (k : ℕ) (κ : Type*) : ℕ := sInf {n | IsHJBound k κ n}

/-- The Hales–Jewett number is the infimum of the dimensions satisfying the bound predicate. -/
@[simp] theorem hjNumber_def (k : ℕ) (κ : Type*) : hjNumber k κ = sInf {n | IsHJBound k κ n} := by
  rfl

variable {k n m : ℕ} {κ : Type*}

/-- Any Hales–Jewett bound is at least the Hales–Jewett number. -/
theorem IsHJBound.hjNumber_le (h : IsHJBound k κ n) : hjNumber k κ ≤ n :=
  Nat.sInf_le (s := {m | IsHJBound k κ m}) h

/-- For a nonempty alphabet, increasing the dimension preserves a Hales–Jewett bound. -/
theorem IsHJBound.of_le (h : IsHJBound k κ n) (hk : 1 ≤ k) (hnm : n ≤ m) : IsHJBound k κ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  refine IsHJBound_iff.mpr fun C => ?_
  let e : Fin n ⊕ Fin d ≃ Fin (n + d) := finSumFinEquiv
  let v : Fin d → Fin k := fun _ => ⟨0, hk⟩
  let C' : (Fin n → Fin k) → κ := fun w => C (Sum.elim w v ∘ e.symm)
  obtain ⟨l, c, hc⟩ := IsHJBound_iff.mp h C'
  refine ⟨(l.horizontal v).reindex e, c, fun x => ?_⟩
  simpa only [Line.reindex_apply, Line.horizontal_apply, C'] using hc x
/-- For finitely many colours, the Hales–Jewett theorem gives a bound in a dimension
indexed by `Fin n`. -/
theorem IsHJBound.exists (k : ℕ) (κ : Type*) [Finite κ] : ∃ n, IsHJBound k κ n := by
  obtain ⟨ι, hFin, hι⟩ := Line.exists_mono_in_high_dimension (Fin k) κ
  refine ⟨Fintype.card ι, IsHJBound_iff.mpr fun C => ?_⟩
  let e := Fintype.equivFin ι
  let C' : (ι → Fin k) → κ := fun w => C (w ∘ e.symm)
  obtain ⟨l, c, hc⟩ := hι C'
  refine ⟨l.reindex e, c, fun x => ?_⟩
  simpa only [Line.reindex_apply, C'] using hc x

theorem IsHJBound.hjNumber [Finite κ] : IsHJBound k κ (hjNumber k κ) := by
  have hnonempty : {m | IsHJBound k κ m}.Nonempty := IsHJBound.exists k κ
  exact Nat.sInf_mem hnonempty

/-- With finitely many colours and a nonempty alphabet, the Hales–Jewett bounds are exactly
the dimensions at least `hjNumber`. -/
theorem isHJBound_iff_hjNumber_le [Finite κ] (hk : 1 ≤ k) : IsHJBound k κ n ↔ hjNumber k κ ≤ n := by
  exact ⟨IsHJBound.hjNumber_le, (IsHJBound.hjNumber).of_le hk⟩
end Combinatorics
