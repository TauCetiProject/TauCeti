/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Determinant
public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData

/-!
# Gram matrices of the lower theta chain

Before the terminal stage, the lower space is the orthogonal sum of a definite block of rank
`n_j` and a string of length `m - 1 - j`. In the string, reversed pairs are hyperbolic, and
an unpaired middle vector has norm `-N`, with `N` the level prime. The terminal space is
standard definite. The matrices have integer entries; the determinant test describes
where the displayed integral basis is already unimodular and where its middle line needs
to be treated separately in the construction of the adelic lattice.

The lower-space Gram convention is that of `New.Data.spaceY_gram_eq` and
`New.Data.isStd_spaceY_of_le` in `New/UpperBound/Objects/Rows.lean` of
[lsernau/grh-lean][short-proof]. The rank of `Y_j` relative to the terminal upper rank `n_m`
follows `New.Data.card_Y_le` (`Rows.lean`) and `New.Data.card_Y_m` (`Columns.lean`) there.

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Objects/Rows.lean
-/

public section

open Matrix
open scoped NNReal

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : ℝ≥0} {x : ℕ} (D : AdmissibleData P vacuumBound x)

local notation "m" => (2 ^ D.e : ℕ)
local notation "r" => (3 ^ D.e' : ℕ)
local notation "t" => (5 * r)

/-- The rank of the definite block of the lower space. Before the terminal stage this
is the upper rank; from the terminal stage on, the whole lower space is definite. -/
def lowerChainDefiniteRank (j : ℕ) : ℕ :=
  if j < m then D.upperChainRank j else r + j * t

/-- Before the terminal stage, the definite block has the upper-space rank. -/
theorem lowerChainDefiniteRank_of_lt {j : ℕ} (hj : j < m) :
    D.lowerChainDefiniteRank j = D.upperChainRank j := by
  simp [lowerChainDefiniteRank, hj]

/-- At the initial stage `0`, the definite block has the source rank `r + 1 - m`. -/
@[simp]
theorem lowerChainDefiniteRank_zero : D.lowerChainDefiniteRank 0 = r + 1 - m := by
  simpa using D.lowerChainDefiniteRank_of_lt (pow_pos two_pos D.e)

/-- From the terminal stage on, the definite block has the full lower rank. -/
theorem lowerChainDefiniteRank_of_le {j : ℕ} (hj : m ≤ j) :
    D.lowerChainDefiniteRank j = r + j * t := by
  simp [lowerChainDefiniteRank, not_lt.mpr hj]

/-- The length of the string in the lower space at stage `j`. Natural subtraction makes
the string empty from the penultimate stage onward. -/
def lowerChainStringLength (j : ℕ) : ℕ := m - 1 - j

/-- The string has one fewer coordinate after each step, until it is empty. -/
theorem lowerChainStringLength_def (j : ℕ) : D.lowerChainStringLength j = m - 1 - j := (rfl)

/-- The lower-chain string is empty from the penultimate stage onward. -/
theorem lowerChainStringLength_eq_zero_iff {j : ℕ} :
    D.lowerChainStringLength j = 0 ↔ m - 1 ≤ j :=
  Nat.sub_eq_zero_iff_le

/-- Before the terminal stage, the string has even length exactly at odd stages. -/
theorem even_lowerChainStringLength_iff {j : ℕ} (hj : j < m) :
    Even (D.lowerChainStringLength j) ↔ Odd j := by
  have hm : Even m := even_two.pow_of_ne_zero D.e_pos.ne'
  have hm' : Odd (m - 1) := Nat.Even.sub_odd (by omega) hm odd_one
  rw [lowerChainStringLength_def, Nat.even_sub' (by omega : j ≤ m - 1), iff_true_left hm']

/-- At the initial stage `0`, the string has odd length `m - 1`. -/
theorem odd_lowerChainStringLength_zero : Odd (D.lowerChainStringLength 0) := by
  rw [← Nat.not_even_iff_odd, D.even_lowerChainStringLength_iff (pow_pos two_pos D.e)]
  simp

/-- The definite block of the lower space is nonempty: its rank is positive. -/
theorem lowerChainDefiniteRank_pos (j : ℕ) : 0 < D.lowerChainDefiniteRank j := by
  by_cases hj : j < m
  · rw [D.lowerChainDefiniteRank_of_lt hj]
    exact D.upperChainRank_pos j
  · rw [D.lowerChainDefiniteRank_of_le (not_lt.mp hj)]
    positivity

/-- The index type of the lower space at stage `j`: the definite block and the string. -/
abbrev LowerChainIndex (j : ℕ) : Type :=
  Fin (D.lowerChainDefiniteRank j) ⊕ Fin (D.lowerChainStringLength j)

/-- The Gram matrix of the lower space in definite-block and string coordinates. In the
string the middle norm is the negative of the level prime. -/
def lowerChainGram (R : Type*) [AddGroupWithOne R] (j : ℕ) :
    Matrix (D.LowerChainIndex j) (D.LowerChainIndex j) R :=
  gradedGram _ _ (D.N : R)

/-- The index type `LowerChainIndex j` of the lower space has the full lower-space rank at every
stage. -/
theorem card_lowerChainIndex (j : ℕ) :
    Fintype.card (D.LowerChainIndex j) =
      r + j * t := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  by_cases hj : j < m
  · have hm := D.chainLength_le_rank
    rw [D.lowerChainDefiniteRank_of_lt hj, upperChainRank_def, lowerChainStringLength_def,
      Nat.mul_succ]
    omega
  · rw [D.lowerChainDefiniteRank_of_le (Nat.le_of_not_gt hj),
      D.lowerChainStringLength_eq_zero_iff.mpr (by omega), add_zero]

/-- At every stage `j ≤ m` the rank `r + j t` of the lower space `Y_j` is at most the rank
`n_m = D.upperChainRank m` of the terminal upper space `X_m = I_{n_m}`. -/
theorem card_lowerChainIndex_le {j : ℕ} (hj : j ≤ m) :
    Fintype.card (D.LowerChainIndex j) ≤ D.upperChainRank m := by
  have hm := D.chainLength_le_rank
  have hjt : j * t ≤ m * t := by gcongr
  rw [D.card_lowerChainIndex j, upperChainRank_def, Nat.mul_succ]
  omega

/-- The terminal lower space `Y_m` has rank one less than the terminal upper space
`X_m = I_{n_m}`: its rank `r + m t` and the extra last basis vector of `X_m` make up the full
rank `n_m = D.upperChainRank m`. -/
theorem card_lowerChainIndex_last_add_one :
    Fintype.card (D.LowerChainIndex m) + 1 = D.upperChainRank m := by
  have hm := D.chainLength_le_rank
  rw [D.card_lowerChainIndex m, upperChainRank_def, Nat.mul_succ]
  omega

/-- The lower chain uses the graded Gram matrix with middle parameter `N`. -/
theorem lowerChainGram_def (R : Type*) [AddGroupWithOne R] (j : ℕ) :
    D.lowerChainGram R j = gradedGram (Fin (D.lowerChainDefiniteRank j))
      (D.lowerChainStringLength j) (D.N : R) := (rfl)

/-- The Gram matrix of the lower chain is obtained by changing coefficients from the
same integer matrix. -/
@[simp] theorem lowerChainGram_map {R S : Type*} [NonAssocRing R] [NonAssocRing S]
    (f : R →+* S) (j : ℕ) :
    (D.lowerChainGram R j).map f = D.lowerChainGram S j := by
  simp [lowerChainGram_def]

/-- The Gram matrix is the identity from the penultimate stage onward. -/
theorem lowerChainGram_eq_one_of_le (R : Type*) [AddGroupWithOne R] {j : ℕ} (hj : m - 1 ≤ j) :
    D.lowerChainGram R j = 1 := by
  rw [lowerChainGram_def]
  unfold LowerChainIndex
  rw [D.lowerChainStringLength_eq_zero_iff.mpr hj, gradedGram_zero]

/-- The lower-chain Gram matrix is Hermitian, in particular over the CM host with its
conjugation. -/
@[simp] theorem isHermitian_lowerChainGram (R : Type*) [NonAssocRing R] [StarRing R] (j : ℕ) :
    (D.lowerChainGram R j).IsHermitian := by
  rw [lowerChainGram_def]
  exact isHermitian_gradedGram (by simp)

/-- The Gram determinant is a unit at every stage after inverting the level prime. More
precisely, the only stages at which a nonunit level prime obstructs unimodularity are the
even stages strictly before the end. -/
theorem isUnit_det_lowerChainGram_iff (R : Type*) [CommRing R] (j : ℕ) :
    IsUnit (D.lowerChainGram R j).det ↔ m ≤ j ∨ Odd j ∨ IsUnit (D.N : R) := by
  by_cases hj : j < m
  · rw [lowerChainGram_def, isUnit_det_gradedGram_iff, D.even_lowerChainStringLength_iff hj]
    simp [not_le.mpr hj]
  · have hm := Nat.le_of_not_gt hj
    simp [D.lowerChainGram_eq_one_of_le R ((Nat.sub_le _ _).trans hm), hm]

/-- The lower-space Gram matrix over the cyclotomic host is nonsingular. -/
@[simp high] theorem isUnit_det_lowerChainGram_hostField (j : ℕ) :
    IsUnit (D.lowerChainGram (P.hostField (22 * D.e)) j).det :=
  (D.isUnit_det_lowerChainGram_iff _ j).2 <|
    Or.inr <| Or.inr <| (Nat.cast_ne_zero.mpr D.prime_N.ne_zero).isUnit

end TauCeti.OneSidedBound.AdmissibleData
