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
[lsernau/grh-lean][short-proof].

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
  if j < m then r + 1 - m + j * (t + 1) else r + j * t

/-- Before the last stage, the definite block is the upper space of that stage. -/
theorem lowerChainDefiniteRank_of_lt {j : ℕ} (hj : j < m) :
    D.lowerChainDefiniteRank j = r + 1 - m + j * (t + 1) := by
  simp [lowerChainDefiniteRank, hj]

/-- From the terminal stage on, the definite block has the full lower rank. -/
theorem lowerChainDefiniteRank_of_le {j : ℕ} (hj : m ≤ j) :
    D.lowerChainDefiniteRank j = r + j * t := by
  simp [lowerChainDefiniteRank, not_lt.mpr hj]

/-- The length of the string in the lower space at stage `j`. Natural subtraction makes
the string empty at the terminal stage and thereafter. -/
def lowerChainStringLength (j : ℕ) : ℕ := m - 1 - j

/-- The string has one fewer coordinate after each step, until it is empty. -/
theorem lowerChainStringLength_def (j : ℕ) : D.lowerChainStringLength j = m - 1 - j := (rfl)

/-- The Gram matrix of the lower space in definite-block and string coordinates. In the
string the middle norm is the negative of the level prime. -/
def lowerChainGram (R : Type*) [AddGroupWithOne R] (j : ℕ) :
    Matrix (Fin (D.lowerChainDefiniteRank j) ⊕ Fin (D.lowerChainStringLength j))
      (Fin (D.lowerChainDefiniteRank j) ⊕ Fin (D.lowerChainStringLength j)) R :=
  gradedGram _ _ (D.N : R)

/-- The lower chain uses the graded Gram matrix with middle parameter `N`. -/
theorem lowerChainGram_def (R : Type*) [AddGroupWithOne R] (j : ℕ) :
    D.lowerChainGram R j = gradedGram (Fin (D.lowerChainDefiniteRank j))
      (D.lowerChainStringLength j) (D.N : R) := (rfl)

/-- The Gram matrix of the lower chain is obtained by changing coefficients from the
same integer matrix. -/
@[simp] theorem lowerChainGram_map {R S : Type*} [Ring R] [Ring S] (f : R →+* S) (j : ℕ) :
    (D.lowerChainGram R j).map f = D.lowerChainGram S j := by
  simp [lowerChainGram_def]

/-- The form is standard definite as soon as the string has become empty, including at
the penultimate stage. -/
theorem lowerChainGram_eq_one_of_le (R : Type*) [AddGroupWithOne R] {j : ℕ} (hj : m - 1 ≤ j) :
    D.lowerChainGram R j = 1 := by
  have hl : D.lowerChainStringLength j = 0 := by
    rw [lowerChainStringLength_def]
    exact Nat.sub_eq_zero_of_le hj
  have helim (i : Fin (D.lowerChainStringLength j)) : False :=
    Nat.not_lt_zero i.val (hl ▸ i.isLt)
  ext (a | a) (b | b)
  · simp [lowerChainGram_def, Matrix.one_apply]
  · exact (helim b).elim
  · exact (helim a).elim
  · exact (helim a).elim

/-- In particular this gives a Hermitian matrix over the CM host with its conjugation. -/
theorem isHermitian_lowerChainGram (R : Type*) [Ring R] [StarRing R] (j : ℕ) :
    (D.lowerChainGram R j).IsHermitian := by
  rw [lowerChainGram_def]
  exact isHermitian_gradedGram (by simp)

/-- The Gram determinant is a unit at every stage after inverting the level prime. More
precisely, the only stages at which a nonunit level prime obstructs unimodularity are the
even stages strictly before the end. -/
theorem isUnit_det_lowerChainGram_iff (R : Type*) [CommRing R] (j : ℕ) :
    IsUnit (D.lowerChainGram R j).det ↔ m ≤ j ∨ Odd j ∨ IsUnit (D.N : R) := by
  rw [lowerChainGram_def, isUnit_det_gradedGram_iff, lowerChainStringLength_def]
  by_cases hj : m ≤ j
  · have hz : m - 1 - j = 0 := by omega
    simp [hj, hz]
  · have hm : Even m := (by decide : Even (2 : ℕ)).pow_of_ne_zero D.e_pos.ne'
    simp only [Nat.even_iff] at hm ⊢
    rw [Nat.odd_iff]
    have hparity : (m - 1 - j) % 2 = 0 ↔ j % 2 = 1 := by omega
    simp [hparity, hj]

/-- The lower-space Gram matrix over the cyclotomic host is nonsingular. -/
theorem isUnit_det_lowerChainGram_hostField (j : ℕ) :
    IsUnit (D.lowerChainGram (P.hostField (22 * D.e)) j).det :=
  (D.isUnit_det_lowerChainGram_iff _ j).2 <|
    Or.inr <| Or.inr <| (Nat.cast_ne_zero.mpr D.prime_N.ne_zero).isUnit

end TauCeti.OneSidedBound.AdmissibleData
