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

Let `P` be an irreducible row-stochastic matrix on a nonempty finite state space `V`, with
entries in a linearly ordered field such as `ℝ` or `ℚ`. The Markov chain tree theorem says that
the stationary law of `P` is proportional to the arborescence sums of `P`: the only vector `π`
with nonnegative entries summing to `1` and `π P = π` is

  `π v = arborescenceSum P v / ∑ u, arborescenceSum P u`,

where `arborescenceSum P v` is the sum, over the spanning arborescences converging to `v`, of the
products of the transition probabilities along their arcs. In particular the stationary law has
positive entries.

The algebraic half, that the row vector of arborescence sums is invariant under `P`, is the
adjugate form of the directed matrix-tree theorem
(`TauCeti.arborescenceSum_vecMul_of_mem_rowStochastic`). Irreducibility makes every arborescence
sum positive, since every state reaches every other one along transitions of positive
probability, and the Perron–Frobenius theorem for the irreducible matrix `Pᵀ` then shows that
every invariant row vector is a multiple of the vector of arborescence sums.

## Main results

* `Matrix.IsIrreducible.arborescenceSum_pos`: every arborescence sum of an irreducible matrix is
  positive.
* `Matrix.IsIrreducible.eq_arborescenceSum_div_of_vecMul_eq`: for an irreducible stochastic
  matrix, a vector of any signs with entries summing to `1` and invariant under `P` is the
  normalized vector of arborescence sums.
* `Matrix.IsIrreducible.stationary_iff_eq_arborescenceSum_div`: **the Markov chain tree
  theorem**, a vector is a stationary probability vector exactly when it is the normalized
  vector of arborescence sums.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §4.1, p. 97, §4.4, p. 117, and Exercise 4.12, p. 118.
* V. Anantharam and P. Tsoucas, *A proof of the Markov chain tree theorem*, Statist. Probab.
  Lett. 8 (1989), 189–192.
-/

public section

open Finset TauCeti

namespace Matrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every arborescence sum of an irreducible matrix is positive: every vertex reaches every other
one along entries of positive weight, so some arborescence converging to any given root has
positive weight. -/
theorem IsIrreducible.arborescenceSum_pos {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] {A : Matrix V V K} (hA : A.IsIrreducible) (r : V) :
    0 < arborescenceSum A r :=
  (arborescenceSum_pos_iff fun u v _ ↦ hA.nonneg u v).2 fun v ↦
    ((isIrreducible_iff_forall_transGen hA.nonneg).1 hA v r).to_reflTransGen

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {P : Matrix V V K}

/-- Uniqueness in the Markov chain tree theorem, without a sign condition: for an irreducible
row-stochastic matrix `P`, a vector `π` whose entries sum to `1` and with `π P = π` is the vector
of arborescence sums of `P`, divided by their total. -/
theorem IsIrreducible.eq_arborescenceSum_div_of_vecMul_eq (hirr : P.IsIrreducible)
    (hP : P ∈ rowStochastic K V) {π : V → K} (hsum : ∑ v, π v = 1) (hπ : π ᵥ* P = π) (v : V) :
    π v = arborescenceSum P v / ∑ u, arborescenceSum P u := by
  -- Both `π` and the vector of arborescence sums are fixed by `Pᵀ`, and the latter is positive.
  obtain ⟨c, hc⟩ := hirr.transpose.exists_eq_smul_of_mulVec_eq_smul (r := 1)
    hirr.arborescenceSum_pos
    (by rw [mulVec_transpose, one_smul, arborescenceSum_vecMul_of_mem_rowStochastic hP])
    (by rw [mulVec_transpose, one_smul, hπ])
  have hc' : c * ∑ u, arborescenceSum P u = 1 := by
    simp [← hsum, hc, mul_sum]
  rw [hc, Pi.smul_apply, smul_eq_mul, eq_div_iff (right_ne_zero_of_mul_eq_one hc')]
  linear_combination arborescenceSum P v * hc'

/-- **The Markov chain tree theorem.** For an irreducible row-stochastic matrix `P` on a nonempty
finite state space, a vector `π` has nonnegative entries summing to `1` and satisfies `π P = π`
exactly when each `π v` is the arborescence sum of `P` at `v` divided by the total of the
arborescence sums. -/
theorem IsIrreducible.stationary_iff_eq_arborescenceSum_div [Nonempty V]
    (hirr : P.IsIrreducible) (hP : P ∈ rowStochastic K V) (π : V → K) :
    ((∀ v, 0 ≤ π v) ∧ ∑ v, π v = 1 ∧ π ᵥ* P = π) ↔
      ∀ v, π v = arborescenceSum P v / ∑ u, arborescenceSum P u := by
  refine ⟨fun ⟨_, hsum, hπ⟩ ↦ hirr.eq_arborescenceSum_div_of_vecMul_eq hP hsum hπ, fun h ↦ ?_⟩
  have hS : 0 < ∑ u, arborescenceSum P u :=
    sum_pos (fun u _ ↦ hirr.arborescenceSum_pos u) univ_nonempty
  have hπ : π = (∑ u, arborescenceSum P u)⁻¹ • arborescenceSum P :=
    funext fun v ↦ by rw [h v, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  refine ⟨fun v ↦ h v ▸ div_nonneg (hirr.arborescenceSum_pos v).le hS.le, ?_, ?_⟩
  · rw [hπ]
    simp [← mul_sum, hS.ne']
  · rw [hπ, smul_vecMul, arborescenceSum_vecMul_of_mem_rowStochastic hP]

end Matrix

-- The two-state chain `!![2/3, 1/3; 1/2, 1/2]` has arborescence sums `1/2` and `1/3`, so its
-- unique stationary law is `(3/5, 2/5)`.
open Matrix in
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
  have h0 : arborescenceSum (!![2/3, 1/3; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℚ) 0 = 1/2 :=
    (arborescenceSum_fin_two_zero _).trans (by simp)
  have h1 : arborescenceSum (!![2/3, 1/3; 1/2, 1/2] : Matrix (Fin 2) (Fin 2) ℚ) 1 = 1/3 :=
    (arborescenceSum_fin_two_one _).trans (by simp)
  rw [hirr.stationary_iff_eq_arborescenceSum_div hP, Fin.forall_fin_two, Fin.sum_univ_two, h0, h1,
    funext_iff, Fin.forall_fin_two]
  norm_num
