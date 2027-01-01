/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Order.Lattice.Nat
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Hales–Jewett numbers

Using Mathlib's `Combinatorics.Line.exists_mono_in_high_dimension`, we show that
`IsHJBound` holds exactly in dimensions at least `hjNumber` for a nonempty alphabet
and finitely many colours. The coordinate reindexing operations specialize
`Combinatorics.Subspace.reindex` and `Combinatorics.Subspace.reindex_isMono` to lines;
`exists_isHJBound` is the line analogue of
`Combinatorics.Subspace.exists_mono_in_high_dimension_fin`. Along a line in `Fin n → Fin (k + 1)`,
the sum of the letters of a point grows by the number of coordinates where the line varies per
step (`Combinatorics.Line.sum_val_apply`); this turns lines into arithmetic progressions.

The numbers are monotone under injections into a finite type of colours
(`hjNumber_le_of_injective`) and, for finitely many colours, depend only on how many there are
(`hjNumber_congr`). For an alphabet with one letter and a nonempty type of colours the number is `1`
(`hjNumber_one`), and for two letters it is the number of colours (`hjNumber_two`).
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

/-- A reindexed line is monochromatic exactly when the original line is monochromatic
for the colouring pulled back along the coordinate equivalence. -/
@[simp] theorem Line.reindex_isMono {α ι ι' κ : Type*} (l : Line α ι) (e : ι ≃ ι')
    {C : (ι' → α) → κ} :
    (l.reindex e).IsMono C ↔ l.IsMono (fun w => C (w ∘ e.symm)) := by
  simp only [Line.IsMono, Line.reindex_apply]

open Finset in
/-- Along a combinatorial line in `Fin n → Fin (k + 1)`, the sum of the letters of the point `x`
is that of the point `0` plus `x` times the number of coordinates where the line varies, the `i`
with `l.idxFun i = none`. -/
theorem Line.sum_val_apply {k n : ℕ} (l : Line (Fin (k + 1)) (Fin n)) (x : Fin (k + 1)) :
    ∑ i, (l x i : ℕ) = ∑ i, (l 0 i : ℕ) + x * #{i | l.idxFun i = none} := by
  rw [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rcases h : l.idxFun i with _ | c
  · simp [h]
  · simp [h]

/-- The sum of the letters of a point of a combinatorial line in `Fin n → Fin (k + 1)` is at most
`n * k`. -/
theorem Line.sum_val_le {k n : ℕ} (l : Line (Fin (k + 1)) (Fin n)) (x : Fin (k + 1)) :
    ∑ i, (l x i : ℕ) ≤ n * k := by
  simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (l x i : ℕ)) k
    fun i _ ↦ Nat.lt_succ_iff.1 (l x i).isLt

open Finset in
/-- A combinatorial line varies in at least one coordinate. -/
theorem Line.card_idxFun_none_pos {α ι : Type*} [Fintype ι] (l : Line α ι) :
    0 < #{i | l.idxFun i = none} :=
  card_pos.2 ⟨_, mem_filter.2 ⟨mem_univ _, l.proper.choose_spec⟩⟩

/-- A dimension `n` is a Hales–Jewett bound if every colouring of words in `Fin n → Fin k`
with colours in `κ` has a monochromatic combinatorial line. -/
def IsHJBound (k : ℕ) (κ : Type*) (n : ℕ) : Prop :=
  ∀ C : (Fin n → Fin k) → κ, ∃ l : Line (Fin k) (Fin n), l.IsMono C

/-- The defining condition for a Hales–Jewett bound.
Use this for explicit rewrites: simplification should preserve `IsHJBound`. -/
theorem isHJBound_iff {k n : ℕ} {κ : Type*} :
    IsHJBound k κ n ↔ ∀ C : (Fin n → Fin k) → κ, ∃ l : Line (Fin k) (Fin n), l.IsMono C :=
  Iff.rfl

/-- The infimum of dimensions satisfying `IsHJBound` for the given alphabet and colour type.
It is the least bound when a bound exists (in particular, for finitely many colours),
and defaults to `0` otherwise. -/
noncomputable def hjNumber (k : ℕ) (κ : Type*) : ℕ := sInf {n | IsHJBound k κ n}

/-- The Hales–Jewett number is the infimum of the dimensions satisfying the bound predicate.
Use this for explicit rewrites: simplification should preserve `hjNumber`. -/
theorem hjNumber_eq_sInf (k : ℕ) (κ : Type*) : hjNumber k κ = sInf {n | IsHJBound k κ n} := by
  rfl

variable {k n m : ℕ} {κ : Type*}

/-- Any Hales–Jewett bound is at least the Hales–Jewett number. -/
theorem IsHJBound.hjNumber_le (h : IsHJBound k κ n) : hjNumber k κ ≤ n :=
  (hjNumber_eq_sInf k κ).trans_le (Nat.sInf_le h)

/-- For a nonempty alphabet, increasing the dimension preserves a Hales–Jewett bound. -/
theorem IsHJBound.mono (h : IsHJBound k κ n) (hk : 1 ≤ k) (hnm : n ≤ m) : IsHJBound k κ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  refine isHJBound_iff.mpr fun C => ?_
  let e : Fin n ⊕ Fin d ≃ Fin (n + d) := finSumFinEquiv
  let v : Fin d → Fin k := fun _ => ⟨0, hk⟩
  obtain ⟨l, c, hc⟩ := isHJBound_iff.mp h (fun w => C (Sum.elim w v ∘ e.symm))
  refine ⟨(l.horizontal v).reindex e, (Line.reindex_isMono _ e).mpr ⟨c, fun x => ?_⟩⟩
  simpa only [Line.horizontal_apply] using hc x

/-- For finitely many colours, the Hales–Jewett theorem gives a bound in a dimension
indexed by `Fin n`. -/
theorem exists_isHJBound (k : ℕ) (κ : Type*) [Finite κ] : ∃ n, IsHJBound k κ n := by
  obtain ⟨ι, hFin, hι⟩ := Line.exists_mono_in_high_dimension (Fin k) κ
  refine ⟨Fintype.card ι, isHJBound_iff.mpr fun C => ?_⟩
  let e := Fintype.equivFin ι
  obtain ⟨l, hl⟩ := hι (fun w => C (w ∘ e.symm))
  exact ⟨l.reindex e, (Line.reindex_isMono l e).mpr hl⟩

/-- With finitely many colours and a nonempty alphabet, the Hales–Jewett bounds are exactly
the dimensions at least `hjNumber`. -/
theorem isHJBound_iff_hjNumber_le [Finite κ] (hk : 1 ≤ k) : IsHJBound k κ n ↔ hjNumber k κ ≤ n := by
  rw [hjNumber_eq_sInf]
  have h : {m | IsHJBound k κ m} = Set.Ici (sInf {m | IsHJBound k κ m}) :=
    Nat.eq_Ici_of_nonempty_of_upward_closed (exists_isHJBound k κ)
      fun _ _ hnm hb => IsHJBound.mono hb hk hnm
  exact Set.ext_iff.mp h n

/-- For finitely many colours the Hales–Jewett number is a Hales–Jewett bound. -/
theorem isHJBound_hjNumber (k : ℕ) (κ : Type*) [Finite κ] : IsHJBound k κ (hjNumber k κ) := by
  rw [hjNumber_eq_sInf]
  exact Nat.sInf_mem (s := {n | IsHJBound k κ n}) (exists_isHJBound k κ)

/-! ### Changing the colours -/

/-- A Hales–Jewett bound for the colours `κ'` is one for any nonempty type of colours that injects
into `κ'`. -/
theorem IsHJBound.of_injective [Nonempty κ] {κ' : Type*} (h : IsHJBound k κ' n) {f : κ → κ'}
    (hf : Function.Injective f) : IsHJBound k κ n := by
  refine isHJBound_iff.2 fun C ↦ ?_
  obtain ⟨l, c, hc⟩ := isHJBound_iff.1 h (f ∘ C)
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨x⟩⟩
  · exact ⟨l, Classical.arbitrary κ, isEmptyElim⟩
  · exact ⟨l, C (l x), fun y ↦ hf ((hc y).trans (hc x).symm)⟩

/-- The Hales–Jewett number is monotone under injections into a finite type of colours. -/
theorem hjNumber_le_of_injective {κ' : Type*} [Finite κ'] {f : κ → κ'}
    (hf : Function.Injective f) : hjNumber k κ ≤ hjNumber k κ' := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · -- There is no colouring of the empty word, so `0` is a bound.
    exact (isHJBound_iff.2 fun C ↦ isEmptyElim (C Fin.elim0) : IsHJBound k κ 0).hjNumber_le.trans
      (Nat.zero_le _)
  · exact ((isHJBound_hjNumber k κ').of_injective hf).hjNumber_le

/-- For finitely many colours the Hales–Jewett number depends only on the number of colours. -/
theorem hjNumber_congr {κ' : Type*} [Finite κ] [Finite κ'] (h : Nat.card κ = Nat.card κ') :
    hjNumber k κ = hjNumber k κ' :=
  let ⟨e⟩ := Finite.card_eq.1 h
  le_antisymm (hjNumber_le_of_injective e.injective) (hjNumber_le_of_injective e.symm.injective)

/-! ### Alphabets with one and two letters -/

/-- In dimension `0` there are no combinatorial lines, so `0` is not a bound for nonempty `κ`. -/
@[simp]
theorem not_isHJBound_zero_right [Nonempty κ] : ¬ IsHJBound k κ 0 := fun h ↦
  let ⟨l, _⟩ := isHJBound_iff.1 h fun _ ↦ Classical.arbitrary κ
  l.proper.elim fun i _ ↦ i.elim0

/-- For an alphabet with one letter, `1` is a Hales–Jewett bound for every type of colours. -/
theorem isHJBound_one (κ : Type*) : IsHJBound 1 κ 1 := isHJBound_iff.2 fun C ↦
  ⟨Line.diagonal _ _, C fun _ ↦ 0, fun _ ↦ congrArg C (Subsingleton.elim _ _)⟩

/-- For an alphabet with one letter and nonempty `κ`, the Hales–Jewett number is `1`. -/
@[simp]
theorem hjNumber_one [Nonempty κ] : hjNumber 1 κ = 1 := by
  refine le_antisymm (isHJBound_one κ).hjNumber_le (Nat.one_le_iff_ne_zero.2 fun h ↦
    not_isHJBound_zero_right (k := 1) (κ := κ) ?_)
  rw [← h, hjNumber_eq_sInf]
  exact Nat.sInf_mem (s := {n | IsHJBound 1 κ n}) ⟨1, isHJBound_one κ⟩

/-- **Two letters.** A dimension `n` is a bound for the alphabet `Fin 2` exactly when `κ` is
finite with at most `n` elements. -/
theorem isHJBound_two_iff : IsHJBound 2 κ n ↔ Finite κ ∧ Nat.card κ ≤ n := by
  constructor
  · intro h
    -- Colouring a word by its number of `1`s separates the points of every line, so there is no
    -- injection of `Fin (n + 1)` into the colours.
    have hno (e : Fin (n + 1) ↪ κ) : False := by
      obtain ⟨l, c, hc⟩ := isHJBound_iff.1 h fun v ↦ e (Fin.ofNat (n + 1) (∑ i, (v i : ℕ)))
      have hle (x : Fin 2) : ∑ i, (l x i : ℕ) < n + 1 :=
        Nat.lt_succ_of_le ((l.sum_val_le x).trans_eq (Nat.mul_one n))
      have heq := congrArg Fin.val (e.injective ((hc 0).trans (hc 1).symm))
      simp only [Fin.val_ofNat, Nat.mod_eq_of_lt (hle _)] at heq
      have hpos := l.card_idxFun_none_pos
      have := l.sum_val_apply 1
      rw [Fin.val_one, one_mul] at this
      omega
    have hfin : Finite κ := not_infinite_iff_finite.1 fun _ ↦
      hno (Fin.valEmbedding.trans (Infinite.natEmbedding κ))
    refine ⟨hfin, not_lt.1 fun hlt ↦ ?_⟩
    exact hno ((Fin.castLEEmb hlt).trans (Finite.equivFin κ).symm.toEmbedding)
  · rintro ⟨_, hn⟩
    refine isHJBound_iff.2 fun C ↦ ?_
    -- Two of the `n + 1` words `1 ⋯ 1 0 ⋯ 0` have the same colour, and any two of them form a line.
    let w (j : Fin (n + 1)) (i : Fin n) : Fin 2 := if (i : ℕ) < j then 1 else 0
    let := Fintype.ofFinite κ
    obtain ⟨a, b, hab, hC⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun j ↦ C (w j)) (by
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le hn)
    wlog hlt : a < b generalizing a b
    · exact this b a hab.symm hC.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
    -- The line that varies exactly on the coordinates between `a` and `b`.
    let l : Line (Fin 2) (Fin n) :=
      { idxFun := fun i ↦ if (i : ℕ) < a then some 1 else if (i : ℕ) < b then none else some 0
        proper := ⟨⟨a, by omega⟩, by simp [Fin.lt_def.1 hlt]⟩ }
    have h0 : l 0 = w a := funext fun i ↦ by
      simp only [Line.apply_def, l, w]
      split_ifs <;> simp
    have h1 : l 1 = w b := funext fun i ↦ by
      have := Fin.lt_def.1 hlt
      simp only [Line.apply_def, l, w]
      split_ifs <;> first | omega | simp
    exact ⟨l, C (w b), Fin.forall_fin_two.2 ⟨(congrArg C h0).trans hC, congrArg C h1⟩⟩

/-- For an alphabet with two letters the Hales–Jewett number is the number of colours. For
infinitely many colours there is no bound, and both sides are `0`. -/
@[simp]
theorem hjNumber_two : hjNumber 2 κ = Nat.card κ := by
  rcases finite_or_infinite κ with hκ | hκ
  · exact le_antisymm (isHJBound_two_iff.2 ⟨hκ, le_rfl⟩).hjNumber_le
      (isHJBound_two_iff.1 (isHJBound_hjNumber 2 κ)).2
  · have h : {n | IsHJBound 2 κ n} = ∅ := Set.eq_empty_of_forall_notMem fun n hn ↦
      not_finite_iff_infinite.2 hκ (isHJBound_two_iff.1 hn).1
    rw [hjNumber_eq_sInf, h, Nat.sInf_empty, Nat.card_eq_zero_of_infinite]

end Combinatorics
