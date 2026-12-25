/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Young.SemistandardTableau
public import TauCeti.Combinatorics.Young.Diagram

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.BigOperators

/-!
# Order properties of semistandard Young tableaux

Mathlib's `SemistandardYoungTableau` records that entries increase weakly along each row and
strictly down each column, each within a single row or column. This file derives the order facts
that combine these conditions across several rows and columns: an entry is bounded by any entry
weakly below and to the right of it, and, since the entries start at `0` and increase strictly down
each column, the entry in row `i` is at least `i`. It also introduces the tableaux written in a
finite alphabet `{0, …, n - 1}`, which are finitely many.

The material is kept in its own module, upstream of the content and Kostka-number theory, so that
these basic order facts about tableaux do not oblige a consumer to import that theory.

## Main declarations

* `SemistandardYoungTableau.entry_le_of_le`: entries increase weakly to the right and downwards.
* `SemistandardYoungTableau.le_entry`: the entry in row `i` is at least `i`.
* `SemistandardYoungTableau.entry_add_sub_le_entry`: down a column the entries increase by at
  least the number of rows.
* `TauCeti.BoundedSSYT`: the semistandard Young tableaux of a given shape whose entries lie below
  a given bound, that is, those written in a finite alphabet.
* `TauCeti.finite_boundedSSYT`: the tableaux of a fixed shape written in a finite alphabet are
  finite; `TauCeti.BoundedSSYT.card_le_pow`: there are at most `n ^ #μ` of them.
* `TauCeti.BoundedSSYT.isEmpty_of_lt_colLen` and
  `TauCeti.BoundedSSYT.isEmpty_pi_of_not_forall_colLen_le`: a shape taller than its alphabet (or a
  family with one such shape) admits no tableau.
* `TauCeti.BoundedSSYT.highestWeight`: the canonical highest-weight tableau of shape `μ` in `n`
  letters.
-/

public section

namespace SemistandardYoungTableau

variable {μ : YoungDiagram}

/-- The entries of a semistandard Young tableau increase weakly to the right and downwards. -/
theorem entry_le_of_le (T : SemistandardYoungTableau μ) {i₁ i₂ j₁ j₂ : ℕ} (hi : i₁ ≤ i₂)
    (hj : j₁ ≤ j₂) (hc : ((i₂, j₂) : ℕ × ℕ) ∈ μ) : T i₁ j₁ ≤ T i₂ j₂ :=
  (T.row_weak_of_le hj (μ.up_left_mem hi le_rfl hc)).trans (T.col_weak hi hc)

/-- Column strictness, for a cell given by a bound on its column. -/
theorem col_strict_of_lt_rowLen (T : SemistandardYoungTableau μ) {r r' c : ℕ}
    (h : r' < r) (hc : c < μ.rowLen r) : T r' c < T r c :=
  T.col_strict h (YoungDiagram.mem_iff_lt_rowLen.mpr hc)

/-- The entries of a semistandard Young tableau increase strictly down a column, so the entry in
row `i` is at least `i`. -/
theorem le_entry (T : SemistandardYoungTableau μ) {i j : ℕ} (h : (i, j) ∈ μ) : i ≤ T i j := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    exact Nat.succ_le_of_lt <|
      (ih (μ.up_left_mem m.le_succ le_rfl h)).trans_lt (T.col_strict m.lt_succ_self h)

/-- The entries of a semistandard Young tableau increase strictly down a column, so from the row
`i` to the row `i' ≥ i` they increase by at least `i' - i`. -/
theorem entry_add_sub_le_entry (T : SemistandardYoungTableau μ) {i i' j : ℕ} (hi : i ≤ i')
    (h : (i', j) ∈ μ) : T i j + (i' - i) ≤ T i' j := by
  induction i', hi using Nat.le_induction with
  | base => simp
  | succ k hik ih =>
    have h₁ : T k j < T (k + 1) j := T.col_strict k.lt_succ_self h
    have h₂ := ih (μ.up_left_mem k.le_succ le_rfl h)
    omega

open Finset in
/-- If some cell in a column at least `j` holds the letter `a`, there is a lowest row `k`
holding such a cell, and no row below `k` holds one. -/
theorem exists_lowestRow_of_exists {T : SemistandardYoungTableau μ} {j a : ℕ}
    (hex : ∃ k c, c < μ.rowLen k ∧ j ≤ c ∧ T k c = a) :
    ∃ k c, c < μ.rowLen k ∧ j ≤ c ∧ T k c = a ∧
      ∀ r, k < r → #{c ∈ range (μ.rowLen r) | j ≤ c ∧ T r c = a} = 0 := by
  classical
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.findGreatest
      (fun k => ∃ c, c < μ.rowLen k ∧ j ≤ c ∧ T k c = a) (μ.colLen 0) := ⟨_, rfl⟩
  obtain ⟨k₀, c₀, hc₀, hjc₀, hT₀⟩ := hex
  have hk₀ : k₀ ≤ μ.colLen 0 :=
    (YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hc₀)).le
  have hspec := Nat.findGreatest_spec
    (P := fun k => ∃ c, c < μ.rowLen k ∧ j ≤ c ∧ T k c = a) hk₀ ⟨c₀, hc₀, hjc₀, hT₀⟩
  rw [← hk] at hspec
  obtain ⟨c, hc, hjc, hTc⟩ := hspec
  refine ⟨k, c, hc, hjc, hTc, fun r hr => ?_⟩
  refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c' hc' ⟨hjc', hTc'⟩ => ?_)
  have hc' := mem_range.mp hc'
  exact Nat.findGreatest_is_greatest
    (P := fun k => ∃ c, c < μ.rowLen k ∧ j ≤ c ∧ T k c = a) (hk ▸ hr)
    (YoungDiagram.lt_colLen_zero_of_mem (YoungDiagram.mem_iff_lt_rowLen.mpr hc')).le
    ⟨c', hc', hjc', hTc'⟩

end SemistandardYoungTableau

namespace TauCeti

/-- The semistandard Young tableaux of shape `μ` written in the alphabet `{0, …, n - 1}`, that
is, those all of whose entries are smaller than `n`.  Mathlib's `SemistandardYoungTableau μ`
allows arbitrary natural-number entries and is infinite for a nonempty `μ`, so bounding the
alphabet is what makes the tableaux of a fixed shape finitely many. -/
abbrev BoundedSSYT (n : ℕ) (μ : YoungDiagram) : Type :=
  {T : _root_.SemistandardYoungTableau μ // ∀ i c : ℕ, (i, c) ∈ μ → T i c < n}

namespace BoundedSSYT

variable {n : ℕ} {μ : YoungDiagram}

/-- The entries of a tableau written in the alphabet `{0, …, n - 1}` all use letters of that
alphabet. -/
theorem entry_lt (T : BoundedSSYT n μ) {i c : ℕ} (h : (i, c) ∈ μ) : T.val i c < n :=
  T.property i c h

/-- **A shape taller than its alphabet admits no tableau**: entries increase strictly down a
column, so a column of more than `n` cells cannot be filled from an `n`-letter alphabet. -/
theorem isEmpty_of_lt_colLen (h : n < μ.colLen 0) : IsEmpty (BoundedSSYT n μ) := by
  refine ⟨fun T => absurd (entry_lt T (YoungDiagram.mem_iff_lt_colLen.mpr h)) (not_lt.mpr ?_)⟩
  exact SemistandardYoungTableau.le_entry T.val (YoungDiagram.mem_iff_lt_colLen.mpr h)

/-- If `(μ τ).colLen 0 > N τ` for some index `τ`, then the product tableau type
`∀ τ, BoundedSSYT (N τ) (μ τ)` is empty. -/
theorem isEmpty_pi_of_not_forall_colLen_le {Φ : Type*} {N : Φ → ℕ} {μ : Φ → YoungDiagram}
    (h : ¬ ∀ τ, (μ τ).colLen 0 ≤ N τ) :
    IsEmpty (∀ τ, BoundedSSYT (N τ) (μ τ)) := by
  push Not at h
  obtain ⟨τ, hτ⟩ := h
  exact ⟨fun p ↦ (isEmpty_of_lt_colLen hτ).elim (p τ)⟩

/-- The empty shape has a unique tableau, the empty one. -/
instance (n : ℕ) : Unique (BoundedSSYT n (⊥ : YoungDiagram)) where
  default := ⟨_root_.SemistandardYoungTableau.highestWeight ⊥, fun _ _ hic => absurd hic (by simp)⟩
  uniq T := Subtype.ext <| _root_.SemistandardYoungTableau.ext fun _ _ => by
    rw [T.val.zeros (by simp), _root_.SemistandardYoungTableau.highestWeight_apply,
      ite_eq_right (by simp)]

/-- The canonical highest-weight tableau of shape `μ` in the alphabet `{0, …, n - 1}`, placing
letter `i` in every cell `(i, j) ∈ μ`. -/
def highestWeight (μ : YoungDiagram) (hn : μ.colLen 0 ≤ n) : BoundedSSYT n μ :=
  ⟨_root_.SemistandardYoungTableau.highestWeight μ, fun i j h ↦ by
    simpa [_root_.SemistandardYoungTableau.highestWeight_apply, h] using
      (YoungDiagram.mem_iff_lt_colLen.mp h).trans_le
        ((μ.colLen_anti 0 j (Nat.zero_le _)).trans hn)⟩

/-- The underlying tableau of `BoundedSSYT.highestWeight` is
`SemistandardYoungTableau.highestWeight`. -/
@[simp]
theorem val_highestWeight (μ : YoungDiagram) (hn : μ.colLen 0 ≤ n) :
    (highestWeight (n := n) μ hn).val = _root_.SemistandardYoungTableau.highestWeight μ :=
  (rfl)

end BoundedSSYT

/-- A bounded semistandard tableau is determined by its entries in the cells of its shape. -/
theorem BoundedSSYT.injective_entries (n : ℕ) (μ : YoungDiagram) :
    Function.Injective fun (T : BoundedSSYT n μ) (x : μ.cells) ↦ (⟨T.val x.val.1 x.val.2,
      T.property _ _ ((YoungDiagram.mem_cells _).mp x.property)⟩ : Fin n) := by
  rintro ⟨T, hT⟩ ⟨T', hT'⟩ h
  refine Subtype.ext (_root_.SemistandardYoungTableau.ext fun i c => ?_)
  by_cases hc : (i, c) ∈ μ
  · exact congrArg Fin.val (congrFun h ⟨(i, c), (YoungDiagram.mem_cells _).mpr hc⟩)
  · rw [T.zeros hc, T'.zeros hc]

/-- **Bounded semistandard tableaux of a fixed shape are finitely many**: such a tableau is
determined by its restriction to the finitely many cells of `μ`, where it takes one of `n` values.
Mathlib's `SemistandardYoungTableau μ` allows unbounded entries and is infinite for a nonempty
`μ`, so the bound is what makes the count finite.  No relation between `n` and the number of rows
of `μ` is needed: for a shape taller than `n` the type is empty, columns being strict. -/
instance finite_boundedSSYT (n : ℕ) (μ : YoungDiagram) : Finite (BoundedSSYT n μ) :=
  Finite.of_injective _ (BoundedSSYT.injective_entries n μ)

noncomputable instance (n : ℕ) (μ : YoungDiagram) : Fintype (BoundedSSYT n μ) := .ofFinite _

/-- There are at most `n ^ #μ` bounded semistandard tableaux of shape `μ` with entries below `n`:
a tableau is determined by its entries in the cells of `μ`. -/
theorem BoundedSSYT.card_le_pow (n : ℕ) (μ : YoungDiagram) :
    Fintype.card (BoundedSSYT n μ) ≤ n ^ μ.card := by
  simpa [YoungDiagram.card] using
    Fintype.card_le_of_injective _ (BoundedSSYT.injective_entries n μ)

end TauCeti
