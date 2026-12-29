/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Sym.Card
public import Mathlib.Order.Sym2
public import Mathlib.Topology.Instances.Matrix

/-!
# Upper-triangular entries of a square matrix

A symmetric `p × p` matrix is determined by its `p * (p + 1) / 2` entries on and above the
diagonal. This file fixes the index type of these positions and the maps between square matrices
and their upper-triangular entries, over any type of entries.

## Main declarations

* `TauCeti.upperTriangle` — the index type of upper-triangular positions.
* `TauCeti.card_upperTriangle` — there are `p * (p + 1) / 2` such positions;
  `TauCeti.mul_add_one_div_two_eq_of_equiv_upperTriangle` reads the count off an enumeration, and
  `TauCeti.exists_nonempty_equiv_upperTriangle` gives one for `p ≠ 0`.
* `Matrix.upperEntries` — the entries of a square matrix on or above the diagonal.
* `Matrix.ofUpperEntries` — the symmetric matrix with prescribed entries on and above the
  diagonal; it inverts `Matrix.upperEntries` on symmetric matrices
  (`Matrix.ofUpperEntries_upperEntries`, `Matrix.upperEntries_ofUpperEntries`).
* `Matrix.continuous_upperEntries`, `Matrix.continuous_ofUpperEntries` — both maps are
  continuous.
-/

@[expose] public section

namespace TauCeti

/-- The index type for the on-or-above-diagonal positions of a `p × p` matrix. A symmetric
matrix is determined by these entries (`Matrix.upperEntries`, `Matrix.ofUpperEntries`). -/
abbrev upperTriangle (p : ℕ) := {ij : Fin p × Fin p // ij.1 ≤ ij.2}

/-- There are `p * (p + 1) / 2` on-or-above-diagonal positions in a `p × p` matrix. -/
theorem card_upperTriangle (p : ℕ) : Fintype.card (upperTriangle p) = p * (p + 1) / 2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin p)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

/-- If `m` indices enumerate the on-or-above-diagonal positions of a `p × p` matrix, then
`m = p * (p + 1) / 2`. -/
theorem mul_add_one_div_two_eq_of_equiv_upperTriangle {p m : ℕ} (e : Fin m ≃ upperTriangle p) :
    p * (p + 1) / 2 = m := by
  rw [← card_upperTriangle, ← Fintype.card_congr e, Fintype.card_fin]

/-- For `p ≠ 0` the on-or-above-diagonal positions of a `p × p` matrix can be listed as
`Fin (m + 1)` for some `m`. -/
theorem exists_nonempty_equiv_upperTriangle {p : ℕ} (hp : p ≠ 0) :
    ∃ m, Nonempty (Fin (m + 1) ≃ upperTriangle p) := by
  have i : Fin p := ⟨0, Nat.pos_of_ne_zero hp⟩
  have : Nonempty (upperTriangle p) := ⟨⟨(i, i), le_rfl⟩⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero (α := upperTriangle p))
  exact ⟨m, ⟨(Fintype.equivFinOfCardEq hm).symm⟩⟩

end TauCeti

namespace Matrix

open TauCeti

variable {R : Type*} {p : ℕ}

/-- The entries on and above the diagonal of a `p × p` matrix, indexed by
`TauCeti.upperTriangle p`. -/
def upperEntries (A : Matrix (Fin p) (Fin p) R) : upperTriangle p → R :=
  fun ij ↦ A ij.val.1 ij.val.2

/-- The symmetric `p × p` matrix with prescribed entries on and above the diagonal: the entry at
`(i, j)` is the coordinate at `(min i j, max i j)`. -/
def ofUpperEntries (u : upperTriangle p → R) : Matrix (Fin p) (Fin p) R :=
  of fun i j ↦ if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), (not_le.1 h).le⟩

@[simp]
theorem upperEntries_apply (A : Matrix (Fin p) (Fin p) R) (ij : upperTriangle p) :
    upperEntries A ij = A ij.val.1 ij.val.2 :=
  (rfl)

theorem ofUpperEntries_apply (u : upperTriangle p → R) (i j : Fin p) :
    ofUpperEntries u i j =
      if h : i ≤ j then u ⟨(i, j), h⟩ else u ⟨(j, i), (not_le.1 h).le⟩ :=
  (rfl)

/-- On and above the diagonal, `ofUpperEntries u` has the prescribed entries. -/
theorem ofUpperEntries_apply_of_le (u : upperTriangle p → R) {i j : Fin p} (h : i ≤ j) :
    ofUpperEntries u i j = u ⟨(i, j), h⟩ := by
  rw [ofUpperEntries_apply, dite_eq_left h]

/-- On and below the diagonal, `ofUpperEntries u` has the prescribed entries reflected across the
diagonal. -/
theorem ofUpperEntries_apply_of_ge (u : upperTriangle p → R) {i j : Fin p} (h : j ≤ i) :
    ofUpperEntries u i j = u ⟨(j, i), h⟩ := by
  rcases h.lt_or_eq with h | rfl
  · rw [ofUpperEntries_apply, dite_eq_right (not_le.2 h)]
  · exact ofUpperEntries_apply_of_le u le_rfl

/-- The matrix `ofUpperEntries u` is symmetric. -/
@[simp]
theorem transpose_ofUpperEntries (u : upperTriangle p → R) :
    (ofUpperEntries u)ᵀ = ofUpperEntries u := by
  ext i j
  rcases le_total i j with h | h
  · rw [transpose_apply, ofUpperEntries_apply_of_ge u h, ofUpperEntries_apply_of_le u h]
  · rw [transpose_apply, ofUpperEntries_apply_of_le u h, ofUpperEntries_apply_of_ge u h]

/-- Reading off the upper-triangular entries of `ofUpperEntries u` recovers `u`. -/
@[simp]
theorem upperEntries_ofUpperEntries (u : upperTriangle p → R) :
    upperEntries (ofUpperEntries u) = u := by
  ext ij
  rw [upperEntries_apply, ofUpperEntries_apply_of_le u ij.property]

/-- A symmetric matrix is recovered from its upper-triangular entries. -/
theorem ofUpperEntries_upperEntries {A : Matrix (Fin p) (Fin p) R} (hA : Aᵀ = A) :
    ofUpperEntries (upperEntries A) = A := by
  ext i j
  rcases le_total i j with h | h
  · rw [ofUpperEntries_apply_of_le _ h, upperEntries_apply]
  · rw [ofUpperEntries_apply_of_ge _ h, upperEntries_apply, ← transpose_apply A i j, hA]

theorem continuous_upperEntries [TopologicalSpace R] :
    Continuous (upperEntries (R := R) (p := p)) :=
  continuous_pi fun ij ↦ (continuous_apply ij.val.2).comp (continuous_apply ij.val.1)

theorem continuous_ofUpperEntries [TopologicalSpace R] :
    Continuous (ofUpperEntries (R := R) (p := p)) :=
  continuous_matrix fun i j ↦ by
    rw [funext fun u ↦ ofUpperEntries_apply u i j]
    split_ifs <;> exact continuous_apply _

end Matrix
