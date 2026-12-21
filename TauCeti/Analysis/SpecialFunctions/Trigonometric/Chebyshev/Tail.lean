/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ValleePoussin
import TauCeti.Topology.Algebra.InfiniteSum.NatInt

/-!
# Rivlin's weighted Chebyshev tail bound

At a point where the Chebyshev projections converge, the error of the de la Vallée Poussin
mean consists of two parts. The modes strictly between `n` and `2n` contribute with weights
`(k - n) / n`, and the remaining tail contributes in full. We use the natural order of summation
so that no absolute convergence is required.

* `TauCeti.hasSum_chebyshev_tail` identifies the sum from mode `2n` onwards for a vector-valued
  function, allowing an arbitrary limit of the projections.
* `TauCeti.abs_weighted_chebyshev_tail_le` bounds the combined contribution by four times
  the best uniform polynomial approximation error in degree `n`.

## Reference

T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990, Theorem 3.6, (3.36), p. 172.
-/

public section

open Filter Finset Polynomial
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : ℝ} {n : ℕ}

/-- Subtracting the mean from the first `2n` modes leaves a linearly weighted sum. -/
private theorem sum_sub_valleePoussinMean (f : ℝ → E) (n : ℕ) (x : ℝ) :
    (∑ k ∈ range (2 * n), (Chebyshev.T ℝ k).eval x • chebyshevCoeff f k) -
      valleePoussinMean f n x =
    ∑ k ∈ Ico (n + 1) (2 * n),
      (((k : ℝ) - n) / n) • ((Chebyshev.T ℝ k).eval x • chebyshevCoeff f k) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rw [valleePoussinMean_eq_sum, ← sum_sub_distrib,
    ← sum_range_add_sum_Ico _ (show n + 1 ≤ 2 * n by omega)]
  have hlow (k : ℕ) (hk : k ∈ range (n + 1)) : k ≤ n := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [sum_eq_zero (s := range (n + 1)) (fun k hk ↦ by simp [hlow k hk]), zero_add]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : ¬ k ≤ n := Nat.not_le.mpr (mem_Ico.mp hk).1
  have hw : ((k : ℝ) - n) / n = 1 - (2 * (n : ℝ) - k) / n := by
    field_simp
    ring
  rw [ite_eq_right hkn, hw, sub_smul, one_smul]

/-- If the projections at `x` tend to `y`, the tail starting at `2n` sums in natural order to
the discrepancy between `y` and the mean, less the weighted intermediate modes. -/
theorem hasSum_chebyshev_tail {f : ℝ → E} {y : E}
    (h : Tendsto (fun m ↦ chebyshevProj f m x) atTop (𝓝 y)) (n : ℕ) :
    HasSum (fun j : ℕ ↦ (Chebyshev.T ℝ ↑(2 * n + j)).eval x • chebyshevCoeff f (2 * n + j))
      (y - valleePoussinMean f n x - ∑ k ∈ Ico (n + 1) (2 * n),
        (((k : ℝ) - n) / n) • ((Chebyshev.T ℝ k).eval x • chebyshevCoeff f k))
      (.conditional ℕ) := by
  rw [← sum_sub_valleePoussinMean, sub_sub_sub_cancel_right, hasSum_conditional_nat_iff]
  have hs : Tendsto (fun m ↦ ∑ k ∈ range m, (Chebyshev.T ℝ k).eval x • chebyshevCoeff f k)
      atTop (𝓝 y) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [chebyshevProj_def] using h
  have ht := (hs.comp (tendsto_add_atTop_nat (2 * n))).sub_const
    (∑ k ∈ range (2 * n), (Chebyshev.T ℝ k).eval x • chebyshevCoeff f k)
  simpa only [Function.comp_def, add_comm _ (2 * n), sum_range_add, add_sub_cancel_left] using ht

/-- Rivlin's bound (3.36) for the weighted tail. Convergence to the function is needed only
at the point of evaluation. -/
theorem abs_weighted_chebyshev_tail_le {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hn : 0 < n) (hx : x ∈ Set.Icc (-1) 1)
    (h : Tendsto (fun m ↦ chebyshevProj f m x) atTop (𝓝 (f x))) :
    |(∑ k ∈ Ico (n + 1) (2 * n),
        (((k : ℝ) - n) / n) * ((Chebyshev.T ℝ k).eval x * chebyshevCoeff f k)) +
      ∑'[.conditional ℕ] j : ℕ,
        (Chebyshev.T ℝ ↑(2 * n + j)).eval x * chebyshevCoeff f (2 * n + j)| ≤
      4 * bestApproxError (-1) 1 n ⟨(Set.Icc (-1 : ℝ) 1).domRestrict f, hf.domRestrict⟩ := by
  have ht := (hasSum_chebyshev_tail h n).tsum_eq
  simp only [smul_eq_mul] at ht
  rw [ht, add_sub_cancel]
  exact abs_sub_valleePoussinMean_le hf hn hx

end TauCeti
