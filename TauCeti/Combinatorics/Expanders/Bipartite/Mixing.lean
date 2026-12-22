/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Expanders.Bipartite.Basic
import Mathlib.Algebra.Order.Chebyshev
import TauCeti.Analysis.Real.Sqrt

/-!
# The bipartite expander mixing lemma

For a bijective `D`-regular bipartite multigraph `R : V × P → U × P` with `n` left vertices and
second singular value `σ₂`, and for sets `S` of left and `T` of right vertices, the number
`e(S, T)` of edges with left end in `S` and right end in `T` satisfies

  `|e(S, T) - D |S| |T| / n| ≤ σ₂ √(|S| |T|)`.

So a graph with small `σ₂` distributes its edges between any two sets of vertices almost as a
random graph of the same density would. This edge count is what the distance bounds for Tanner
codes on expanders rest on.

## Main results

* `TauCeti.card_edges_eq_sum`: `e(S, T)` is the sum over `T` of the number of ports whose edge
  ends in `S`.
* `TauCeti.abs_card_edges_sub_le`: the bipartite expander mixing lemma.
* `TauCeti.card_edges_le_add_secondSingularValue_mul`: the edge-count bound
  `e(S, T) ≤ D |S| |T| / n + σ₂ (|S| + |T|) / 2`.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, draft of April 2, 2025, Theorem 29.1.3
  and Corollary 29.1.4.
* Y. Zhao, *Graph Theory and Additive Combinatorics*, Cambridge University Press, 2023,
  Theorem 3.2.9 and the proof of Theorem 3.2.4.
-/

public section

open Finset Matrix

namespace TauCeti

variable {U V P : Type*} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] [Fintype P]

omit [Fintype U] in
/-- The number `e(S, T)` of edges with left end in `S` and right end in `T` is the sum over the
right vertices `v ∈ T` of the number of ports of `v` whose edge has left end in `S`. -/
theorem card_edges_eq_sum (R : V × P → U × P) (S : Finset U) (T : Finset V) :
    #{p : V × P | (R p).1 ∈ S ∧ p.1 ∈ T} = ∑ v ∈ T, #{j : P | (R (v, j)).1 ∈ S} := by
  calc #{p : V × P | (R p).1 ∈ S ∧ p.1 ∈ T}
      = ∑ v, ∑ j, if (R (v, j)).1 ∈ S ∧ v ∈ T then 1 else 0 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
    _ = ∑ v, if v ∈ T then #{j : P | (R (v, j)).1 ∈ S} else 0 := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.card_filter]
        by_cases hv : v ∈ T <;> simp [hv]
    _ = ∑ v ∈ T, #{j : P | (R (v, j)).1 ∈ S} := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- The indicator of `S` minus its mean `|S| / n` has squared norm `|S| - |S|² / n ≤ |S|`. -/
private theorem sum_indicator_sub_sq_le (S : Finset U) :
    ∑ u : U, ((if u ∈ S then (1 : ℝ) else 0) - #S / Fintype.card U) ^ 2 ≤ (#S : ℝ) := by
  rcases isEmpty_or_nonempty U with hU | hU
  · simp
  have hS : ∑ u : U, (if u ∈ S then (1 : ℝ) else 0) = #S := by simp
  have hS2 : ∑ u : U, (if u ∈ S then (1 : ℝ) else 0) ^ 2 = #S := by
    simp [ite_pow]
  have : ∑ u : U, ((if u ∈ S then (1 : ℝ) else 0) - #S / Fintype.card U) ^ 2 =
      #S - (#S : ℝ) ^ 2 / Fintype.card U := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, hS2, ← Finset.sum_mul,
      ← Finset.mul_sum, hS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn : (Fintype.card U : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [this]
  have : 0 ≤ (#S : ℝ) ^ 2 / Fintype.card U := by positivity
  linarith

/-- **The bipartite expander mixing lemma.** For a bijective `R` with `D` ports, `n` left
vertices and second singular value `σ₂`, the number `e(S, T)` of edges with left end in `S` and
right end in `T` satisfies `|e(S, T) - D |S| |T| / n| ≤ σ₂ √(|S| |T|)`. -/
theorem abs_card_edges_sub_le {R : V × P → U × P} (hR : Function.Bijective R) (S : Finset U)
    (T : Finset V) :
    |(#{p : V × P | (R p).1 ∈ S ∧ p.1 ∈ T} : ℝ) - Fintype.card P * #S * #T / Fintype.card U| ≤
      secondSingularValue R * √(#S * #T) := by
  -- Write `e(S, T)` as the sum over `T` of `Bᵀ 𝟙_S`, and split `𝟙_S` into its mean `|S| / n` times
  -- the all-ones vector `𝟙` and a part `x` of coordinate sum zero with `‖x‖² ≤ |S|`. As every
  -- column of `B` sums to `D`, the mean contributes exactly `D |S| |T| / n`, and the rest is
  -- `∑_{v ∈ T} (Bᵀ x) v`, bounded through `‖Bᵀ x‖ ≤ σ₂ ‖x‖` and Cauchy–Schwarz.
  set n : ℝ := (Fintype.card U : ℝ)
  set c : ℝ := #S / n
  -- `x = 𝟙_S - (|S| / n) 𝟙` has coordinate sum zero.
  let x : EuclideanSpace ℝ U := WithLp.toLp 2 fun u ↦ (if u ∈ S then 1 else 0) - c
  have hx : ∑ u, x u = 0 := by
    rcases isEmpty_or_nonempty U with hU | hU
    · simp
    have hn : n ≠ 0 := by positivity
    simp [x, Finset.sum_sub_distrib, c, n, field]
  have hxn : ‖x‖ ^ 2 ≤ #S := by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact sum_indicator_sub_sq_le S
  -- `Bᵀ x` at a right vertex `v` counts the ports of `v` with left end in `S`, minus `D c`.
  set z := toEuclideanLin (biadjMatrix R)ᵀ x
  have hz (v : V) : z v = #{j : P | (R (v, j)).1 ∈ S} - Fintype.card P * c := by
    have : z v = ∑ j, ((if (R (v, j)).1 ∈ S then 1 else 0) - c) := by
      simp [z, x, toLpLin_apply, mulVec_transpose, vecMul_biadjMatrix_apply]
    rw [this, Finset.sum_sub_distrib, Finset.natCast_card_filter]
    simp
  have hsum : ∑ v ∈ T, z v =
      (#{p : V × P | (R p).1 ∈ S ∧ p.1 ∈ T} : ℝ) - Fintype.card P * #S * #T / n := by
    simp only [hz, Finset.sum_sub_distrib, card_edges_eq_sum, Nat.cast_sum, Finset.sum_const,
      nsmul_eq_mul, c]
    ring
  -- Cauchy–Schwarz over `T` and the spectral bound on `‖Bᵀ x‖`.
  have hσ := secondSingularValue_nonneg R
  have hzx := norm_toEuclideanLin_transpose_biadjMatrix_apply_le_secondSingularValue_mul hR hx
  have hsq : (∑ v ∈ T, z v) ^ 2 ≤ secondSingularValue R ^ 2 * ((#S : ℝ) * #T) := by
    calc (∑ v ∈ T, z v) ^ 2 ≤ (#T : ℝ) * ∑ v ∈ T, z v ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (#T : ℝ) * ‖z‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        gcongr
        exact subset_univ T
      _ ≤ (#T : ℝ) * (secondSingularValue R ^ 2 * #S) := by
        gcongr
        calc ‖z‖ ^ 2 ≤ (secondSingularValue R * ‖x‖) ^ 2 := by gcongr
          _ = secondSingularValue R ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ _
          _ ≤ secondSingularValue R ^ 2 * #S := by gcongr
      _ = secondSingularValue R ^ 2 * (#S * #T) := by ring
  rw [← hsum, ← Real.sqrt_sq hσ, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.abs_le_sqrt hsq

/-- **The edge-count bound.** For a bijective `R` with `D` ports, `n` left vertices and second
singular value `σ₂`, the number `e(S, T)` of edges with left end in `S` and right end in `T`
satisfies `e(S, T) ≤ D |S| |T| / n + σ₂ (|S| + |T|) / 2`. For `S ∪ T` nonempty, multiply by
`2 / (|S| + |T|)` to get a bound on the average degree of the subgraph spanned by `S ∪ T`. -/
theorem card_edges_le_add_secondSingularValue_mul {R : V × P → U × P} (hR : Function.Bijective R)
    (S : Finset U) (T : Finset V) :
    (#{p : V × P | (R p).1 ∈ S ∧ p.1 ∈ T} : ℝ) ≤
      Fintype.card P * #S * #T / Fintype.card U + secondSingularValue R * (#S + #T) / 2 := by
  have h := (le_abs_self _).trans (abs_card_edges_sub_le hR S T)
  have hsqrt : √((#S : ℝ) * #T) ≤ (#S + #T) / 2 := Real.sqrt_mul_le_half_add (by positivity)
  have := mul_le_mul_of_nonneg_left hsqrt (secondSingularValue_nonneg R)
  linarith

end TauCeti
