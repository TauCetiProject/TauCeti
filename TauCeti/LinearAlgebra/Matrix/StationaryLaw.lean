/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Communication

import Mathlib.LinearAlgebra.Matrix.Notation
import TauCeti.Combinatorics.WeightedDigraph.MarkovChainTree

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
vector (`TauCeti.arborescenceSum_vecMul_of_sum_eq_zero`). Uniqueness passes to the uniformized
matrix `Matrix.uniformized Q r = 1 + r⁻¹ • Q`, for a rate `r > 0` at least every total jump rate:
that matrix is stochastic (`Matrix.uniformized_mem_rowStochastic_iff`) and irreducible
(`Matrix.IsQMatrix.isIrreducible_one_add_inv_smul_iff`), and `π ᵥ* Q = 0` says exactly that `π`
is fixed by it. The Markov chain tree theorem
(`TauCeti.eq_arborescenceSum_div_of_vecMul_eq`) and the Perron–Frobenius theorem then apply. All
statements hold over any linearly ordered field.

## Main results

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

## References

* F. P. Kelly, *Reversibility and Stochastic Networks*, Wiley, 1979, Section 1.1, p. 3, for the
  existence and uniqueness of the equilibrium distribution of an irreducible process on a finite
  state space.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, second edition, American
  Mathematical Society, 2017, Section 20.1, for the uniformized matrix `1 + r⁻¹ • Q` and its
  stationary vectors.
-/

public section

open Finset

namespace Matrix

variable {n R : Type*} [Fintype n] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {Q : Matrix n n R}

/-- A rate at least every total jump rate of a Q-matrix makes its uniformized matrix stochastic
and irreducible, and the stationary vectors of `Q` its fixed vectors. -/
private theorem IsQMatrix.exists_uniformized [DecidableEq n] (hQ : Q.IsQMatrix)
    (hirr : Q.IsIrreducibleGenerator) :
    ∃ P : Matrix n n R, P ∈ rowStochastic R n ∧ P.IsIrreducible ∧
      ∀ v : n → R, v ᵥ* Q = 0 → v ᵥ* P = v := by
  -- Any `r > 0` at least every `-Q i i` will do; take one more than their sum.
  set r : R := 1 + ∑ i, -Q i i
  have hneg (i : n) : 0 ≤ -Q i i := neg_nonneg.mpr (hQ.apply_self_nonpos i)
  have hr : 0 < r := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ ↦ hneg i)
  have hdiag (i : n) : -Q i i ≤ r :=
    (single_le_sum (fun j _ ↦ hneg j) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  refine ⟨Q.uniformized r, (uniformized_mem_rowStochastic_iff hr).mpr ⟨hQ, hdiag⟩,
    uniformized_def Q r ▸ (hQ.isIrreducible_one_add_inv_smul_iff hr hdiag).mpr hirr,
    fun v hv ↦ ?_⟩
  rw [uniformized_def, vecMul_add, vecMul_one, vecMul_smul, hv, smul_zero, add_zero]

/-- **Existence of a stationary law.** An irreducible Q-matrix on a nonempty set of states has a
stationary vector `π`, `π ᵥ* Q = 0`, whose entries are strictly positive and sum to one. -/
theorem IsQMatrix.exists_stationary [Nonempty n] (hQ : Q.IsQMatrix)
    (hirr : Q.IsIrreducibleGenerator) :
    ∃ π : n → R, (∀ i, 0 < π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* Q = 0 := by
  classical
  -- The vector of arborescence sums of the rates is stationary and strictly positive.
  set a : n → R := TauCeti.arborescenceSum Q
  have ha (i : n) : 0 < a i :=
    TauCeti.arborescenceSum_pos_of_reflTransGen (fun _ _ h ↦ hQ.isMetzler.apply_nonneg h)
      fun j ↦ leadsTo_iff_reflTransGen_pos.mp (isIrreducibleGenerator_iff.mp hirr j i)
  have hsum : 0 < ∑ i, a i := sum_pos (fun i _ ↦ ha i) univ_nonempty
  refine ⟨(∑ i, a i)⁻¹ • a, fun i ↦ mul_pos (inv_pos.mpr hsum) (ha i), ?_, ?_⟩
  · simp [← mul_sum, hsum.ne']
  · -- The weights of `TauCeti.arborescenceSum_vecMul_of_sum_eq_zero` are the entries of `Q`, and
    -- `Matrix.of` is the identity on them.
    have ha0 : a ᵥ* Q = 0 := TauCeti.arborescenceSum_vecMul_of_sum_eq_zero hQ.sum_apply_eq_zero
    rw [smul_vecMul, ha0, smul_zero]

/-- The stationary vectors of an irreducible Q-matrix form a line: every vector `w` with
`w ᵥ* Q = 0` is a multiple of any nonzero vector `v` with `v ᵥ* Q = 0`. -/
theorem IsQMatrix.exists_eq_smul_of_vecMul_eq_zero (hQ : Q.IsQMatrix)
    (hirr : Q.IsIrreducibleGenerator) {v w : n → R} (hv0 : v ≠ 0) (hv : v ᵥ* Q = 0)
    (hw : w ᵥ* Q = 0) : ∃ c : R, w = c • v := by
  classical
  obtain ⟨i₀, -⟩ := Function.ne_iff.mp hv0
  have : Nonempty n := ⟨i₀⟩
  obtain ⟨π, hπ, -, hπQ⟩ := hQ.exists_stationary hirr
  obtain ⟨P, -, hP, hfix⟩ := hQ.exists_uniformized hirr
  have hfix' (u : n → R) (hu : u ᵥ* Q = 0) : Pᵀ *ᵥ u = (1 : R) • u := by
    rw [mulVec_transpose, one_smul, hfix u hu]
  -- Both `v` and `w` are multiples of the positive stationary vector `π`, and `v` a nonzero one.
  obtain ⟨a, rfl⟩ := hP.transpose.exists_eq_smul_of_mulVec_eq_smul hπ (hfix' π hπQ) (hfix' _ hv)
  obtain ⟨b, rfl⟩ := hP.transpose.exists_eq_smul_of_mulVec_eq_smul hπ (hfix' π hπQ) (hfix' _ hw)
  have ha : a ≠ 0 := by rintro rfl; exact hv0 (zero_smul R π)
  exact ⟨b / a, by rw [smul_smul, div_mul_cancel₀ b ha]⟩

/-- **Uniqueness of the stationary law.** For an irreducible Q-matrix, two stationary vectors
whose entries sum to one are equal; no sign condition is needed. -/
theorem IsQMatrix.eq_of_vecMul_eq_zero (hQ : Q.IsQMatrix) (hirr : Q.IsIrreducibleGenerator)
    {π ν : n → R} (hπ : ∑ i, π i = 1) (hπQ : π ᵥ* Q = 0) (hν : ∑ i, ν i = 1)
    (hνQ : ν ᵥ* Q = 0) : π = ν := by
  classical
  obtain ⟨P, hP, hPirr, hfix⟩ := hQ.exists_uniformized hirr
  -- Both are the normalized arborescence sums of the uniformized matrix.
  exact funext fun i ↦
    (TauCeti.eq_arborescenceSum_div_of_vecMul_eq hP hPirr hπ (hfix π hπQ) i).trans
      (TauCeti.eq_arborescenceSum_div_of_vecMul_eq hP hPirr hν (hfix ν hνQ) i).symm

/-- **Positivity of the stationary law.** For an irreducible Q-matrix, a stationary vector whose
entries sum to one has strictly positive entries. -/
theorem IsQMatrix.pos_of_vecMul_eq_zero (hQ : Q.IsQMatrix) (hirr : Q.IsIrreducibleGenerator)
    {π : n → R} (hπ : ∑ i, π i = 1) (hπQ : π ᵥ* Q = 0) (i : n) : 0 < π i := by
  classical
  obtain ⟨P, hP, hPirr, hfix⟩ := hQ.exists_uniformized hirr
  rw [TauCeti.eq_arborescenceSum_div_of_vecMul_eq hP hPirr hπ (hfix π hπQ) i]
  exact div_pos (hPirr.arborescenceSum_pos i)
    (sum_pos (fun j _ ↦ hPirr.arborescenceSum_pos j) ⟨i, mem_univ i⟩)

/-- **The stationary law of an irreducible Q-matrix.** An irreducible Q-matrix on a nonempty set
of states has exactly one stationary law: one vector `π` with nonnegative entries summing to one
and `π ᵥ* Q = 0`. Its entries are strictly positive (`Matrix.IsQMatrix.pos_of_vecMul_eq_zero`). -/
theorem IsQMatrix.existsUnique_stationary [Nonempty n] (hQ : Q.IsQMatrix)
    (hirr : Q.IsIrreducibleGenerator) :
    ∃! π : n → R, (∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* Q = 0 := by
  obtain ⟨π, hπ, hsum, hπQ⟩ := hQ.exists_stationary hirr
  exact ⟨π, ⟨fun i ↦ (hπ i).le, hsum, hπQ⟩,
    fun ν ⟨_, hνsum, hνQ⟩ ↦ hQ.eq_of_vecMul_eq_zero hirr hνsum hνQ hsum hπQ⟩

section Examples

/-! ### Examples

The two-state Q-matrix `[[-1, 1], [2, -2]]` is irreducible, and its stationary law is
`(2/3, 1/3)`. Irreducibility is needed for uniqueness: for the zero matrix on two states, which is
a Q-matrix but not an irreducible generator, every probability vector is stationary. -/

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
  have hstat : (∀ i, (0 : ℚ) ≤ ![2 / 3, 1 / 3] i) ∧ ∑ i, ![(2 : ℚ) / 3, 1 / 3] i = 1 ∧
      ![(2 : ℚ) / 3, 1 / 3] ᵥ* !![-1, 1; 2, -2] = 0 := by
    refine ⟨by norm_num [Fin.forall_fin_two], by norm_num, ?_⟩
    ext i
    fin_cases i <;> norm_num [vecMul, dotProduct]
  exact ⟨fun h ↦ (hQ.existsUnique_stationary hirr).unique h hstat, fun h ↦ h ▸ hstat⟩

example : ∃ π ν : Fin 2 → ℚ, π ≠ ν ∧
    ((∀ i, 0 ≤ π i) ∧ ∑ i, π i = 1 ∧ π ᵥ* (0 : Matrix (Fin 2) (Fin 2) ℚ) = 0) ∧
    ((∀ i, 0 ≤ ν i) ∧ ∑ i, ν i = 1 ∧ ν ᵥ* (0 : Matrix (Fin 2) (Fin 2) ℚ) = 0) :=
  ⟨![1, 0], ![0, 1], by simp [funext_iff],
    ⟨by simp [Fin.forall_fin_two], by simp, by simp⟩,
    ⟨by simp [Fin.forall_fin_two], by simp, by simp⟩⟩

end Examples

end Matrix
