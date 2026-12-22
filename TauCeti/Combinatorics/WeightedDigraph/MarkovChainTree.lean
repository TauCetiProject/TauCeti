/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.WeightedDigraph.MatrixTree
public import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible

/-!
# The Markov chain tree theorem

For an irreducible stochastic matrix on a nonempty finite state space, the stationary
probability vector is obtained by normalizing the weighted sums of arborescences converging
to each state. Each sum is strictly positive: choose parent arcs along shortest paths to the
root in the graph of positive entries. The directed matrix-tree theorem makes this vector
stationary, and Perron–Frobenius uniqueness determines every normalized stationary vector.

The results hold over any linearly ordered field. In particular, they give the stationary
law of a finite irreducible real Markov chain without any aperiodicity assumption.

## Main results

* `Matrix.IsIrreducible.arborescenceSum_pos`: each arborescence sum is positive.
* `TauCeti.eq_arborescenceSum_div_of_vecMul_eq`: uniqueness without a sign condition, i.e.
  every invariant vector with entries summing to `1` is the normalized vector of arborescence
  sums.
* `TauCeti.stationary_iff_eq_arborescenceSum_div`: the Markov chain tree formula for the
  unique stationary probability vector.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press,
  2016, §4.1 (rooted tree weights), §4.4 and Exercise 4.12 (the Markov chain tree theorem).
-/

public section

open Finset Matrix

namespace Matrix.IsIrreducible

variable {V K : Type*} [Fintype V] [DecidableEq V]
  [CommRing K] [LinearOrder K] [IsStrictOrderedRing K] {P : Matrix V V K}

/-- For irreducible weights, the weighted sum of arborescences converging to any root is
strictly positive. -/
theorem arborescenceSum_pos (hP : P.IsIrreducible) (r : V) :
    0 < TauCeti.arborescenceSum P r := by
  apply TauCeti.arborescenceSum_pos_of_reflTransGen (fun u v _ ↦ hP.nonneg u v)
  exact fun v ↦ ((isIrreducible_iff_forall_transGen hP.nonneg).1 hP v r).to_reflTransGen

end Matrix.IsIrreducible

namespace TauCeti

variable {V K : Type*} [Fintype V] [DecidableEq V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] {P : Matrix V V K}

/-- Uniqueness in the Markov chain tree theorem, without a sign condition: for an irreducible
stochastic matrix `P`, a vector `π` whose entries sum to `1` and with `π P = π` is the vector of
arborescence sums of `P` divided by their total. -/
theorem eq_arborescenceSum_div_of_vecMul_eq (hP : P ∈ rowStochastic K V)
    (hirr : P.IsIrreducible) {π : V → K} (hsum : ∑ v, π v = 1) (hπ : π ᵥ* P = π) (v : V) :
    π v = arborescenceSum P v / ∑ u, arborescenceSum P u := by
  -- Both `π` and the vector of arborescence sums are fixed by `Pᵀ`, and the latter is positive.
  obtain ⟨c, hc⟩ := hirr.transpose.exists_eq_smul_of_mulVec_eq_smul (r := 1)
    hirr.arborescenceSum_pos
    (by rw [mulVec_transpose, one_smul, arborescenceSum_vecMul_of_mem_rowStochastic hP])
    (by rw [mulVec_transpose, one_smul, hπ])
  have hc' : c * ∑ u, arborescenceSum P u = 1 := by
    simpa [hc, mul_sum] using hsum
  rw [hc, Pi.smul_apply, smul_eq_mul, eq_div_iff (right_ne_zero_of_mul_eq_one hc')]
  linear_combination arborescenceSum P v * hc'

/-- **The Markov chain tree theorem.** A vector is a stationary probability vector for an
irreducible stochastic matrix exactly when its entries are the arborescence sums divided by
their total. -/
theorem stationary_iff_eq_arborescenceSum_div [Nonempty V] (hP : P ∈ rowStochastic K V)
    (hirr : P.IsIrreducible) (π : V → K) :
    ((∀ v, 0 ≤ π v) ∧ ∑ v, π v = 1 ∧ π ᵥ* P = π) ↔
      ∀ v, π v = arborescenceSum P v / ∑ u, arborescenceSum P u := by
  refine ⟨fun ⟨_, hsum, hπ⟩ ↦ eq_arborescenceSum_div_of_vecMul_eq hP hirr hsum hπ, fun h ↦ ?_⟩
  have hpos := hirr.arborescenceSum_pos
  have htotal : 0 < ∑ u, arborescenceSum P u := sum_pos (fun v _ ↦ hpos v) univ_nonempty
  have hfun : π = (∑ u, arborescenceSum P u)⁻¹ • arborescenceSum P :=
    funext fun v ↦ by rw [h v, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hfun]
  refine ⟨fun v ↦ mul_nonneg (inv_nonneg.2 htotal.le) (hpos v).le, ?_, ?_⟩
  · simp [Pi.smul_apply, smul_eq_mul, ← mul_sum, htotal.ne']
  · rw [smul_vecMul, arborescenceSum_vecMul_of_mem_rowStochastic hP]

end TauCeti

-- The two-state chain `!![2/3, 1/3; 1/2, 1/2]` has arborescence sums `1/2` and `1/3`, so its
-- unique stationary law is `(3/5, 2/5)`.
example (π : Fin 2 → ℚ) :
    ((∀ v, 0 ≤ π v) ∧ ∑ v, π v = 1 ∧ π ᵥ* !![2/3, 1/3; 1/2, 1/2] = π) ↔ π = ![3/5, 2/5] := by
  have hnonneg (i j : Fin 2) : 0 ≤ (!![2/3, 1/3; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℚ) i j := by
    fin_cases i <;> fin_cases j <;> norm_num
  have hirr : (!![2/3, 1/3; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℚ).IsIrreducible :=
    (isIrreducible_iff_forall_transGen hnonneg).2 fun i j ↦ .single <| by
      fin_cases i <;> fin_cases j <;> norm_num
  have hP : (!![2/3, 1/3; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℚ) ∈ rowStochastic ℚ (Fin 2) :=
    mem_rowStochastic_iff_sum.2
      ⟨hnonneg, fun i ↦ by fin_cases i <;> norm_num [Fin.sum_univ_two]⟩
  have h0 : TauCeti.arborescenceSum (!![2/3, 1/3; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℚ) 0 = 1/2 :=
    (TauCeti.arborescenceSum_fin_two_zero _).trans (by simp)
  have h1 : TauCeti.arborescenceSum (!![2/3, 1/3; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℚ) 1 = 1/3 :=
    (TauCeti.arborescenceSum_fin_two_one _).trans (by simp)
  rw [TauCeti.stationary_iff_eq_arborescenceSum_div hP hirr, Fin.forall_fin_two,
    Fin.sum_univ_two, h0, h1, funext_iff, Fin.forall_fin_two]
  norm_num
