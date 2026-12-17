/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.AlgebraicConnectivity
import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

/-!
# The algebraic connectivity of the path

The algebraic connectivity of the path `Pₙ` with `n ≥ 2` is at least `2 (1 - cos (π / n))`, the
smallest positive Laplacian eigenvalue of `Pₙ`. Through the variational characterisation of the
algebraic connectivity this gives the discrete Wirtinger inequality.

## Main results

* `SimpleGraph.two_mul_one_sub_cos_le_algebraicConnectivity_pathGraph`: for `n ≥ 2`,
  `2 (1 - cos (π / n)) ≤ a(Pₙ)`.
* `TauCeti.two_mul_one_sub_cos_mul_sum_sq_le_sum_sq_sub`: the discrete Wirtinger
  inequality: `2 (1 - cos (π / (m + 1))) ∑ x² ≤ ∑ (xₖ₊₁ - xₖ)²` for `m + 1` real numbers with
  sum `0`.

## References

* M. Fiedler, *Algebraic connectivity of graphs*, Czechoslovak Math. J. 23 (1973), 298–305.
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012), §1.4.4.
-/

public section

open Finset Matrix Real

namespace SimpleGraph

/-- The algebraic connectivity of the path is at least `2 (1 - cos (π / n))`. -/
theorem two_mul_one_sub_cos_le_algebraicConnectivity_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    2 * (1 - cos (π / n)) ≤ (pathGraph n).algebraicConnectivity := by
  have hcard : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have hpos := ((pathGraph n).algebraicConnectivity_pos_iff_connected hcard).2
    (connected_pathGraph.2 (by omega))
  have hmem : (pathGraph n).algebraicConnectivity ∈ (pathGraph n).lapSpectrum := by
    rw [lapSpectrum_eq_map_lapEigenvalues, algebraicConnectivity_of_two_le _ hcard]
    exact Multiset.mem_map_of_mem _ (mem_univ_val _)
  rw [lapSpectrum_pathGraph] at hmem
  obtain ⟨j, hj, hja⟩ := Multiset.mem_map.1 hmem
  rw [Multiset.mem_range] at hj
  rw [← hja] at hpos ⊢
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hj0 : 1 ≤ j := by
    by_contra! h
    simp [Nat.lt_one_iff.1 h] at hpos
  have hcos : cos (π * j / n) ≤ cos (π / n) := by
    apply cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · rw [div_le_iff₀ hn0]
      gcongr
    · gcongr
      exact le_mul_of_one_le_right pi_pos.le (by exact_mod_cast hj0)
  linarith

end SimpleGraph

/-- **The discrete Wirtinger inequality.** For `m + 1` real numbers `x₀, …, xₘ` with sum `0`,
`2 (1 - cos (π / (m + 1))) ∑ xₖ² ≤ ∑ (xₖ₊₁ - xₖ)²`. -/
theorem TauCeti.two_mul_one_sub_cos_mul_sum_sq_le_sum_sq_sub {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : ∑ k, x k = 0) :
    2 * (1 - cos (π / (m + 1))) * ∑ k, x k ^ 2 ≤
      ∑ k : Fin m, (x k.succ - x k.castSucc) ^ 2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp_all
  have hsq : ∑ k, x k ^ 2 = x ⬝ᵥ x := by simp only [dotProduct, sq]
  have hxx : 0 ≤ x ⬝ᵥ x := by simpa using dotProduct_star_self_nonneg x
  rw [hsq, ← SimpleGraph.dotProduct_mulVec_lapMatrix_pathGraph]
  refine le_trans ?_
    ((SimpleGraph.pathGraph (m + 1)).algebraicConnectivity_mul_dotProduct_self_le hx)
  gcongr
  exact_mod_cast SimpleGraph.two_mul_one_sub_cos_le_algebraicConnectivity_pathGraph
    (n := m + 1) (by omega)
