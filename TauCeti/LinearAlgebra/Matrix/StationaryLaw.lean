/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.Arborescence
public import TauCeti.LinearAlgebra.Matrix.Communication

import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Combinatorics.WeightedDigraph.MatrixTree
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# The stationary law of an irreducible Q-matrix

Let `Q` be a Q-matrix (`Matrix.IsQMatrix`) on a finite set of states, the rate matrix of a
continuous-time Markov chain, and suppose that it is an irreducible generator
(`Matrix.IsIrreducibleGenerator`): every state leads to every state through positive rates.
A row vector `π` with `π ᵥ* Q = 0` is a stationary vector of the chain; a stationary vector
with nonnegative entries summing to one is a stationary law. This file shows that when the set of
states is nonempty there is exactly one stationary law, and that all its entries are strictly
positive. No aperiodicity condition enters: the statement concerns the rates only.

More precisely, the stationary vectors of an irreducible Q-matrix form a line, spanned by any
nonzero one (`Matrix.IsQMatrix.exists_eq_smul_of_vecMul_eq_zero`), and that line contains a
vector with strictly positive entries. Hence a stationary vector whose entries sum to one, of any
sign a priori, is the stationary law, and so it is strictly positive.

Existence comes from the arborescence sums of the rates, which give a strictly positive stationary
vector (`TauCeti.arborescenceSum_vecMul_of_sum_eq_zero`). Uniqueness is the Perron–Frobenius
theorem applied to the transpose of the uniformized matrix `1 + r⁻¹ • Q`, for a rate `r > 0`
at least every total jump rate: that matrix is irreducible
(`Matrix.IsQMatrix.isIrreducible_one_add_inv_smul_iff`), and `π ᵥ* Q = 0` says exactly that `π`
is fixed by it (`Matrix.vecMul_uniformized_eq_self_iff`). All statements hold over any linearly
ordered field.

Together, existence and uniqueness give the Markov chain tree theorem for Q-matrices: the
stationary law is the vector of arborescence sums of the rates divided by their total. An
arborescence uses no diagonal entry, so only the off-diagonal rates enter this formula.

## Main results

* `Matrix.IsMetzler.arborescenceSum_pos`: the arborescence sums of an irreducible generator with
  nonnegative off-diagonal entries, such as an irreducible Q-matrix, are strictly positive.
* `Matrix.IsQMatrix.exists_stationary`: an irreducible Q-matrix on a nonempty set of states has a
  stationary vector with strictly positive entries summing to one.
* `Matrix.IsQMatrix.exists_eq_smul_of_vecMul_eq_zero`: every stationary vector of an irreducible
  Q-matrix is a multiple of any nonzero one.
* `Matrix.IsQMatrix.eq_of_vecMul_eq_zero`: two stationary vectors whose entries sum to one are
  equal.
* `Matrix.IsQMatrix.pos_of_vecMul_eq_zero`: a stationary vector whose entries sum to one has
  strictly positive entries.
* `Matrix.IsQMatrix.existsUnique_stationary`: an irreducible Q-matrix on a nonempty set of states
  has exactly one stationary law.
* `Matrix.IsQMatrix.eq_arborescenceSum_div_of_vecMul_eq_zero`: a stationary vector whose entries
  sum to one is the vector of arborescence sums divided by their total.
* `Matrix.IsQMatrix.stationary_iff_eq_arborescenceSum_div`: the Markov chain tree theorem for an
  irreducible Q-matrix, the formula for its stationary law.

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, Section 1.1, p. 3, for the
  existence and uniqueness of the equilibrium distribution of an irreducible process on a finite
  state space.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, American
  Mathematical Society, 2017, Section 20.1, for the uniformized matrix `1 + r⁻¹ • Q` and its
  stationary vectors.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press,
  2016, §4.4 and Exercise 4.12 (the Markov chain tree theorem for stochastic matrices).
-/

public section

open Finset

namespace Matrix

variable {n R : Type*} [Fintype n]

section IsMetzler

variable [CommSemiring R] [PartialOrder R] [IsStrictOrderedRing R] {Q : Matrix n n R}

/-- The arborescence sums of an irreducible generator with nonnegative off-diagonal entries are
strictly positive: every state reaches the root through positive off-diagonal rates. -/
theorem IsMetzler.arborescenceSum_pos [DecidableEq n] (hQ : Q.IsMetzler)
    (hirr : Q.IsIrreducibleGenerator) (i : n) : 0 < TauCeti.arborescenceSum Q i :=
  TauCeti.arborescenceSum_pos_of_reflTransGen (fun _ _ h ↦ hQ.apply_nonneg h)
    fun j ↦ leadsTo_iff_reflTransGen_pos.mp (isIrreducibleGenerator_iff.mp hirr j i)

end IsMetzler

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] {Q : Matrix n n R}

/-- A rate at least every total jump rate of a Q-matrix makes its uniformized matrix irreducible
and the stationary vectors of `Q` its fixed vectors; this packages the transposed form used with
the Perron–Frobenius theorem. -/
private theorem IsQMatrix.exists_isIrreducible_transpose (hQ : Q.IsQMatrix)
    (hirr : Q.IsIrreducibleGenerator) :
    ∃ K : Matrix n n R, Kᵀ.IsIrreducible ∧
      ∀ v : n → R, v ᵥ* Q = 0 → Kᵀ *ᵥ v = (1 : R) • v := by
  classical
  -- Any `r > 0` at least every `-Q i i` will do; take one more than their sum.
  set r : R := 1 + ∑ i, -Q i i
  have hneg (i : n) : 0 ≤ -Q i i := neg_nonneg.mpr (hQ.apply_self_nonpos i)
  have hr : 0 < r := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ ↦ hneg i)
  have hdiag (i : n) : -Q i i ≤ r :=
    (single_le_sum (fun j _ ↦ hneg j) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨Q.uniformized r, ?_, fun v hv ↦ ?_⟩
  · rw [uniformized_def]
    exact ((hQ.isIrreducible_one_add_inv_smul_iff hr hdiag).mpr hirr).transpose
  · rw [mulVec_transpose, one_smul]
    exact (vecMul_uniformized_eq_self_iff hr.ne').mpr hv

/-- The arborescence sums of an irreducible Q-matrix, divided by their total, form a stationary
vector with strictly positive entries summing to one. -/
private theorem IsQMatrix.stationary_arborescenceSum_div [DecidableEq n] [Nonempty n]
    (hQ : Q.IsQMatrix) (hirr : Q.IsIrreducibleGenerator) :
    (∀ i, 0 < TauCeti.arborescenceSum Q i / ∑ j, TauCeti.arborescenceSum Q j) ∧
      ∑ i, TauCeti.arborescenceSum Q i / ∑ j, TauCeti.arborescenceSum Q j = 1 ∧
      (fun i ↦ TauCeti.arborescenceSum Q i / ∑ j, TauCeti.arborescenceSum Q j) ᵥ* Q = 0 := by
  set a : n → R := TauCeti.arborescenceSum Q
  have hpos := hQ.isMetzler.arborescenceSum_pos hirr
  have hsum : 0 < ∑ i, a i := sum_pos (fun i _ ↦ hpos i) univ_nonempty
  refine ⟨fun i ↦ div_pos (hpos i) hsum, ?_, ?_⟩
  · rw [← sum_div, div_self hsum.ne']
  · -- The weights of `TauCeti.arborescenceSum_vecMul_of_sum_eq_zero` are the entries of `Q`, and
    -- `Matrix.of` is the identity on them.
    have ha0 : a ᵥ* Q = 0 := TauCeti.arborescenceSum_vecMul_of_sum_eq_zero hQ.sum_apply_eq_zero
    have ha : (fun i ↦ a i / ∑ j, a j) = (∑ j, a j)⁻¹ • a :=
      funext fun i ↦ by rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [ha, smul_vecMul, ha0, smul_zero]

/-- **Existence of a stationary law.** An irreducible Q-matrix on a nonempty set of states has a
stationary vector `π`, `π ᵥ* Q = 0`, whose entries are strictly positive and sum to one. -/
theorem IsQMatrix.exists_stationary [Nonempty n] (hQ : Q.IsQMatrix)
    (hirr : Q.IsIrreducibleGenerator) :
    ∃ π : n → R, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* Q = 0 := by
  classical
  -- The vector of arborescence sums of the rates, normalized, is such a vector.
  exact ⟨_, hQ.stationary_arborescenceSum_div hirr⟩

/-- The stationary vectors of an irreducible Q-matrix form a line: every vector `w` with
`w ᵥ* Q = 0` is a multiple of any nonzero vector `v` with `v ᵥ* Q = 0`. -/
theorem IsQMatrix.exists_eq_smul_of_vecMul_eq_zero (hQ : Q.IsQMatrix)
    (hirr : Q.IsIrreducibleGenerator) {v w : n → R} (hv0 : v ≠ 0) (hv : v ᵥ* Q = 0)
    (hw : w ᵥ* Q = 0) : ∃ c : R, w = c • v := by
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hv0
  have : Nonempty n := ⟨i₀⟩
  obtain ⟨π, hπ, -, hπQ⟩ := hQ.exists_stationary hirr
  obtain ⟨K, hK, hfix⟩ := hQ.exists_isIrreducible_transpose hirr
  -- Both `v` and `w` are multiples of the positive stationary vector `π`, and `v` a nonzero one.
  obtain ⟨a, rfl⟩ := hK.exists_eq_smul_of_mulVec_eq_smul hπ (hfix π hπQ) (hfix _ hv)
  obtain ⟨b, rfl⟩ := hK.exists_eq_smul_of_mulVec_eq_smul hπ (hfix π hπQ) (hfix _ hw)
  have ha : a ≠ 0 := by rintro rfl; exact hv0 (zero_smul R π)
  exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ b ha]⟩

/-- **Uniqueness of the stationary law.** For an irreducible Q-matrix, two stationary vectors
whose entries sum to one are equal; no sign condition is needed. -/
theorem IsQMatrix.eq_of_vecMul_eq_zero (hQ : Q.IsQMatrix) (hirr : Q.IsIrreducibleGenerator)
    {π ν : n → R} (hπ : ∑ i, π i = 1) (hπQ : π ᵥ* Q = 0) (hν : ∑ i, ν i = 1)
    (hνQ : ν ᵥ* Q = 0) : π = ν := by
  have hπ0 : π ≠ 0 := by rintro rfl; simp at hπ
  obtain ⟨c, rfl⟩ := hQ.exists_eq_smul_of_vecMul_eq_zero hirr hπ0 hπQ hνQ
  have hc : c = 1 := by simpa [← mul_sum, hπ] using hν
  rw [hc, one_smul]

/-- **Positivity of the stationary law.** For an irreducible Q-matrix, a stationary vector whose
entries sum to one has strictly positive entries. -/
theorem IsQMatrix.pos_of_vecMul_eq_zero (hQ : Q.IsQMatrix) (hirr : Q.IsIrreducibleGenerator)
    {π : n → R} (hπ : ∑ i, π i = 1) (hπQ : π ᵥ* Q = 0) (i : n) : 0 < π i := by
  have : Nonempty n := ⟨i⟩
  obtain ⟨ν, hν, hνsum, hνQ⟩ := hQ.exists_stationary hirr
  rw [hQ.eq_of_vecMul_eq_zero hirr hπ hπQ hνsum hνQ]
  exact hν i

/-- **The stationary law of an irreducible Q-matrix.** An irreducible Q-matrix on a nonempty set
of states has exactly one stationary law: one vector `π` with nonnegative entries summing to one
and `π ᵥ* Q = 0`. Its entries are strictly positive (`Matrix.IsQMatrix.pos_of_vecMul_eq_zero`). -/
theorem IsQMatrix.existsUnique_stationary [Nonempty n] (hQ : Q.IsQMatrix)
    (hirr : Q.IsIrreducibleGenerator) :
    ∃! π : n → R, (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* Q = 0 := by
  obtain ⟨π, hπ, hsum, hπQ⟩ := hQ.exists_stationary hirr
  exact ⟨π, ⟨fun i ↦ (hπ i).le, hsum, hπQ⟩,
    fun ν ⟨_, hνsum, hνQ⟩ ↦ hQ.eq_of_vecMul_eq_zero hirr hνsum hνQ hsum hπQ⟩

/-- For an irreducible Q-matrix, a stationary vector whose entries sum to one, of any sign a
priori, is the vector of arborescence sums of `Q` divided by their total. -/
theorem IsQMatrix.eq_arborescenceSum_div_of_vecMul_eq_zero [DecidableEq n] (hQ : Q.IsQMatrix)
    (hirr : Q.IsIrreducibleGenerator) {π : n → R} (hπ : ∑ i, π i = 1) (hπQ : π ᵥ* Q = 0)
    (i : n) : π i = TauCeti.arborescenceSum Q i / ∑ j, TauCeti.arborescenceSum Q j := by
  have : Nonempty n := ⟨i⟩
  obtain ⟨-, hsum, hQ0⟩ := hQ.stationary_arborescenceSum_div hirr
  exact congr_fun (hQ.eq_of_vecMul_eq_zero hirr hπ hπQ hsum hQ0) i

/-- **The Markov chain tree theorem for a Q-matrix.** A vector is a stationary law of an
irreducible Q-matrix on a nonempty set of states, that is, it has nonnegative entries summing to
one and `π ᵥ* Q = 0`, exactly when its entries are the arborescence sums of `Q` divided by their
total. -/
theorem IsQMatrix.stationary_iff_eq_arborescenceSum_div [DecidableEq n] [Nonempty n]
    (hQ : Q.IsQMatrix) (hirr : Q.IsIrreducibleGenerator) (π : n → R) :
    ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* Q = 0) ↔
      ∀ i, π i = TauCeti.arborescenceSum Q i / ∑ j, TauCeti.arborescenceSum Q j := by
  refine ⟨fun ⟨_, hsum, hπQ⟩ ↦ hQ.eq_arborescenceSum_div_of_vecMul_eq_zero hirr hsum hπQ,
    fun h ↦ ?_⟩
  obtain rfl := funext h
  obtain ⟨hpos, hsum, hQ0⟩ := hQ.stationary_arborescenceSum_div hirr
  exact ⟨fun i ↦ (hpos i).le, hsum, hQ0⟩

section Examples

/-! ### Examples

The two-state Q-matrix `[[-1, 1], [2, -2]]` is irreducible, and its arborescence sums are `2`
and `1`, so its stationary law is `(2/3, 1/3)`. Irreducibility is needed for uniqueness: for the
zero matrix on two states, which is a Q-matrix but not an irreducible generator, every probability
vector is stationary. -/

example (π : Fin 2 → ℚ) :
    ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* !![-1, 1; 2, -2] = 0) ↔ π = ![2 / 3, 1 / 3] := by
  have hQ : (!![-1, 1; 2, -2] : Matrix (Fin 2) (Fin 2) ℚ).IsQMatrix :=
    ⟨isMetzler_iff.mpr (by simp [Fin.forall_fin_two]), by simp [Fin.forall_fin_two]⟩
  have hirr : (!![-1, 1; 2, -2] : Matrix (Fin 2) (Fin 2) ℚ).IsIrreducibleGenerator := by
    rw [isIrreducibleGenerator_iff]
    have h01 : (!![-1, 1; 2, -2] : Matrix (Fin 2) (Fin 2) ℚ).LeadsTo 0 1 := leadsTo_of_pos (by simp)
    have h10 : (!![-1, 1; 2, -2] : Matrix (Fin 2) (Fin 2) ℚ).LeadsTo 1 0 := leadsTo_of_pos (by simp)
    simp only [Fin.forall_fin_two]
    exact ⟨⟨LeadsTo.refl _ _, h01⟩, h10, LeadsTo.refl _ _⟩
  have h0 : TauCeti.arborescenceSum (!![-1, 1; 2, -2] : Matrix (Fin 2) (Fin 2) ℚ) 0 = 2 :=
    (TauCeti.arborescenceSum_fin_two_zero _).trans (by simp)
  have h1 : TauCeti.arborescenceSum (!![-1, 1; 2, -2] : Matrix (Fin 2) (Fin 2) ℚ) 1 = 1 :=
    (TauCeti.arborescenceSum_fin_two_one _).trans (by simp)
  rw [hQ.stationary_iff_eq_arborescenceSum_div hirr, Fin.forall_fin_two, Fin.sum_univ_two, h0,
    h1, funext_iff, Fin.forall_fin_two]
  norm_num

example : ∃ π ν : Fin 2 → ℚ, π ≠ ν ∧
    ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* (0 : Matrix (Fin 2) (Fin 2) ℚ) = 0) ∧
    ((∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1 ∧ ν ᵥ* (0 : Matrix (Fin 2) (Fin 2) ℚ) = 0) :=
  ⟨![1, 0], ![0, 1], by simp [funext_iff],
    ⟨by simp [Fin.forall_fin_two], by simp, by simp⟩,
    ⟨by simp [Fin.forall_fin_two], by simp, by simp⟩⟩

end Examples

end Matrix
