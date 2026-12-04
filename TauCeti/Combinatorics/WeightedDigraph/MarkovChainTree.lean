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

variable {V K : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] {P : Matrix V V K}

/-- **The Markov chain tree theorem.** A vector is a stationary probability vector for an
irreducible stochastic matrix exactly when its entries are the arborescence sums divided by
their total. -/
theorem stationary_iff_eq_arborescenceSum_div (hP : P ∈ rowStochastic K V)
    (hirr : P.IsIrreducible) (π : V → K) :
    ((∀ v, 0 ≤ π v) ∧ ∑ v, π v = 1 ∧ π ᵥ* P = π) ↔
      ∀ v, π v = arborescenceSum P v / ∑ u, arborescenceSum P u := by
  have hpos := hirr.arborescenceSum_pos
  have htotal : 0 < ∑ u, arborescenceSum P u := sum_pos (fun v _ ↦ hpos v) univ_nonempty
  have hstat := arborescenceSum_vecMul_of_mem_rowStochastic hP
  constructor
  · rintro ⟨_, hsum, hπ⟩
    obtain ⟨c, hc⟩ := hirr.transpose.exists_eq_smul_of_mulVec_eq_smul (r := 1) (w := π) hpos
      (by simpa only [mulVec_transpose, one_smul] using hstat)
      (by simpa only [mulVec_transpose, one_smul] using hπ)
    have hcval : c = 1 / ∑ u, arborescenceSum P u := by
      apply (eq_div_iff htotal.ne').2
      simpa only [hc, Pi.smul_apply, smul_eq_mul, ← mul_sum] using hsum
    intro v
    simp [hc, hcval, div_eq_mul_inv, mul_comm]
  · intro hπ
    have hfun : π = (∑ u, arborescenceSum P u)⁻¹ • arborescenceSum P := by
      ext v
      simp [hπ v, div_eq_mul_inv, mul_comm]
    rw [hfun]
    refine ⟨fun v ↦ mul_nonneg (inv_nonneg.2 htotal.le) (hpos v).le, ?_, ?_⟩
    · simp [Pi.smul_apply, smul_eq_mul, ← mul_sum, htotal.ne']
    · rw [smul_vecMul, hstat]

end TauCeti
