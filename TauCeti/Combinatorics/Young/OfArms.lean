/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.Combinatorics.Young.Frobenius.Sets

/-!
# The symmetric Young diagram with given diagonal arms

A symmetric Young diagram is determined by the arm lengths of its diagonal cells, a finite set
`T` of naturals: its Frobenius coordinates are `(T | T)`. The symmetric diagram
`YoungDiagram.ofArms T` with Frobenius coordinates `(T | T)` is the case `A = B = T` of the
equivalence `YoungDiagram.frobeniusSetsEquiv` between Young diagrams and pairs `(A, B)` of finite
sets of naturals with `#A = #B`. It has the cell `(i, j)` exactly when
`min i j < #{t ∈ T | |i - j| ≤ t}`, and its diagonal hook with arm `t` has `2t + 1` cells.

## Main definitions

* `YoungDiagram.ofArms T`: the symmetric Young diagram with Frobenius coordinates `(T | T)`.

## Main results

* `YoungDiagram.frobeniusArms_ofArms`, `YoungDiagram.frobeniusLegs_ofArms`: the Frobenius
  coordinates of `ofArms T` in set form are `(T, T)`.
* `YoungDiagram.mem_ofArms`, `YoungDiagram.transpose_ofArms`: the cells of `ofArms T`, and its
  symmetry.
* `YoungDiagram.ofArms_injective`, `YoungDiagram.exists_ofArms_eq`: `T ↦ ofArms T` is a bijection
  onto the symmetric Young diagrams.
* `YoungDiagram.card_ofArms`: `ofArms T` has `∑_{t ∈ T} (2t + 1)` cells.
* `YoungDiagram.frobeniusCoordinates_ofArms`, `YoungDiagram.durfeeSize_ofArms`: the Frobenius
  coordinates of `ofArms T` are `(t, t)` for `t ∈ T` in decreasing order, and its Durfee size is
  `#T`.
* `YoungDiagram.ofArms_toFinset_map_fst_frobeniusCoordinates`: a symmetric diagram is `ofArms` of
  the set of its arm coordinates.

The results are adapted from B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
file `COMB/Partitions/SelfConjugate.lean`.
-/

public section

open Finset

namespace YoungDiagram

/-! ### The symmetric diagram with given arms -/

/-- The symmetric Young diagram with Frobenius coordinates `(T | T)`: its diagonal hooks have arm
and leg lengths the elements of `T`. It is the case `A = B = T` of `frobeniusSetsEquiv`. -/
def ofArms (T : Finset ℕ) : YoungDiagram :=
  frobeniusSetsEquiv.symm ⟨(T, T), rfl⟩

/-- The Frobenius arms of `ofArms T` are the elements of `T`. -/
@[simp]
theorem frobeniusArms_ofArms (T : Finset ℕ) : frobeniusArms (ofArms T) = T :=
  frobeniusArms_frobeniusSetsEquiv_symm _

/-- The Frobenius legs of `ofArms T` are the elements of `T`. -/
@[simp]
theorem frobeniusLegs_ofArms (T : Finset ℕ) : frobeniusLegs (ofArms T) = T :=
  frobeniusLegs_frobeniusSetsEquiv_symm _

/-- A cell `(i, j)` lies in the symmetric diagram with Frobenius coordinates `(T | T)` exactly
when `min i j` is less than the number of elements of `T` that are at least `|i - j|`. -/
theorem mem_ofArms {T : Finset ℕ} {c : ℕ × ℕ} :
    c ∈ ofArms T ↔ min c.1 c.2 < #{t ∈ T | max c.1 c.2 - min c.1 c.2 ≤ t} := by
  obtain ⟨i, j⟩ := c
  rcases le_total i j with h | h
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [mk_add_mem_iff_lt_card_filter_frobeniusArms, frobeniusArms_ofArms,
      min_eq_left (Nat.le_add_right i e), max_eq_right (Nat.le_add_right i e),
      Nat.add_sub_cancel_left]
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_mk_mem_iff_lt_card_filter_frobeniusLegs, frobeniusLegs_ofArms,
      min_eq_right (Nat.le_add_right j e), max_eq_left (Nat.le_add_right j e),
      Nat.add_sub_cancel_left]

/-- The diagram `ofArms T` is symmetric. -/
@[simp]
theorem transpose_ofArms (T : Finset ℕ) : (ofArms T).transpose = ofArms T :=
  frobeniusArms_frobeniusLegs_injective <| by
    simp only [frobeniusArms_transpose, frobeniusLegs_transpose, frobeniusArms_ofArms,
      frobeniusLegs_ofArms]

/-- The map `T ↦ ofArms T` is injective. -/
theorem ofArms_injective : Function.Injective ofArms := fun T T' h ↦ by
  rw [← frobeniusArms_ofArms T, h, frobeniusArms_ofArms]

/-- The symmetric diagram with no diagonal arms is empty. -/
@[simp]
theorem ofArms_empty : ofArms ∅ = ⊥ :=
  SetLike.ext fun c ↦ by
    simp [mem_ofArms, notMem_bot]

/-- Two symmetric diagrams `ofArms T` and `ofArms T'` are equal exactly when `T = T'`. -/
@[simp]
theorem ofArms_inj {T T' : Finset ℕ} : ofArms T = ofArms T' ↔ T = T' :=
  ofArms_injective.eq_iff

/-! ### Every symmetric diagram is `ofArms T` -/

/-- A symmetric Young diagram is the symmetric diagram whose diagonal arms are its arm
coordinates. -/
theorem ofArms_toFinset_map_fst_frobeniusCoordinates {μ : YoungDiagram} (hμ : μ.transpose = μ) :
    ofArms (μ.frobeniusCoordinates.map Prod.fst).toFinset = μ := by
  rw [toFinset_map_fst_frobeniusCoordinates]
  refine frobeniusArms_frobeniusLegs_injective ?_
  -- The legs of a symmetric diagram are its arms.
  dsimp only
  rw [frobeniusArms_ofArms, frobeniusLegs_ofArms, ← frobeniusArms_transpose, hμ]

/-- Every symmetric Young diagram is `ofArms T` for some finite set `T` of naturals. -/
theorem exists_ofArms_eq (μ : YoungDiagram) (hμ : μ.transpose = μ) : ∃ T, ofArms T = μ :=
  ⟨_, ofArms_toFinset_map_fst_frobeniusCoordinates hμ⟩

/-! ### The Frobenius coordinates of `ofArms T` -/

/-- The arm coordinates of `ofArms T` are the elements of `T`. Not `@[simp]`: the simp lemma
`frobeniusCoordinates_ofArms` already rewrites its left-hand side. -/
theorem toFinset_map_fst_frobeniusCoordinates_ofArms (T : Finset ℕ) :
    ((ofArms T).frobeniusCoordinates.map Prod.fst).toFinset = T := by
  rw [toFinset_map_fst_frobeniusCoordinates, frobeniusArms_ofArms]

/-- The Durfee size of `ofArms T` is the number of elements of `T`. -/
@[simp]
theorem durfeeSize_ofArms (T : Finset ℕ) : (ofArms T).durfeeSize = #T := by
  rw [← card_frobeniusArms, frobeniusArms_ofArms]

/-- In the symmetric diagram `ofArms T`, the leg of a diagonal cell is as long as its arm. -/
private theorem legLength_ofArms_diag (T : Finset ℕ) (k : ℕ) :
    legLength (ofArms T) (k, k) = armLength (ofArms T) (k, k) := by
  have h := legLength_transpose (μ := ofArms T) (c := (k, k))
  rwa [transpose_ofArms, Prod.swap_prod_mk] at h

/-- The Frobenius coordinates of `ofArms T` are the pairs `(t, t)` for `t ∈ T`, in decreasing
order. -/
@[simp]
theorem frobeniusCoordinates_ofArms (T : Finset ℕ) :
    (ofArms T).frobeniusCoordinates = (T.sort (· ≥ ·)).map fun t ↦ (t, t) := by
  have hfst : (ofArms T).frobeniusCoordinates.map Prod.fst = T.sort (· ≥ ·) :=
    (sortedGT_map_fst_frobeniusCoordinates _).eq_of_mem_iff (sortedGT_sort T) fun t ↦ by
      rw [← List.mem_toFinset, toFinset_map_fst_frobeniusCoordinates_ofArms, mem_sort]
  rw [← hfst, List.map_map]
  conv_lhs => rw [← List.map_id (ofArms T).frobeniusCoordinates]
  refine List.map_congr_left fun p hp ↦ ?_
  obtain ⟨k, -, rfl⟩ := (mem_frobeniusCoordinates _).mp hp
  simp [legLength_ofArms_diag]

/-- The number of cells of `ofArms T` is `∑_{t ∈ T} (2t + 1)`. -/
@[simp]
theorem card_ofArms (T : Finset ℕ) : (ofArms T).card = ∑ t ∈ T, (2 * t + 1) := by
  rw [card_eq_sum_frobeniusArms_add_sum_frobeniusLegs, frobeniusArms_ofArms, frobeniusLegs_ofArms,
    sum_add_distrib, ← mul_sum, card_eq_sum_ones, two_mul]

end YoungDiagram
