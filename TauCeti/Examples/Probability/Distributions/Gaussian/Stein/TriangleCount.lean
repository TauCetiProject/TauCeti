/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Combinatorics.SimpleGraph.Clique.Triangle.Count
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Real.Sqrt.DecimalBounds
import TauCeti.Data.Finset.Powerset
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.TriangleCount
import TauCeti.Probability.Distributions.Gaussian.Stein.TriangleCount

/-!
# Checks for the normal approximation of the triangle count

Let `T` be the number of triangles of the binomial random graph `G(n, p)`. This file tests the
ingredients and the value of the bound of `TauCeti.Probability.wassersteinEDist_triangleCount_le`
on the distance of the standardized count from the standard normal law.

* **The neighbourhoods.** A three-element set of vertices shares an edge with exactly `3 n - 8`
  three-element sets, itself included. For `n = 3` it is the only one, and for `n = 4` any two of
  the four sets share an edge.
* **The variance.** `T` has variance `5/8` for `n = 4` and `p = 1/2`.
* **The moments.** A centred indicator of an event of probability `q` has third absolute moment
  `q (1 - q) ((1 - q)² + q²)` and fourth moment `q (1 - q) ((1 - q)³ + q³)`; for `q = 1/2` the
  former is `1/8`.
* **The value of the bound.** For `n = 6` and `p = 1/2` the bound is about `32.6`, so it is not
  informative there; it is of order `1 / n` for fixed `p`.
-/

public section

open MeasureTheory ProbabilityTheory Real unitInterval Finset SimpleGraph TauCeti.Probability

namespace TauCeti.Examples.SteinTriangleCount

variable {V : Type*} [Fintype V] (p : I)

/-! ### The neighbourhoods -/

/-- **The size of a neighbourhood.** Two three-element sets of vertices share an edge when they
have at least two common elements. Each of them shares an edge with exactly `3 n - 8` of them,
itself included. -/
theorem card_filter_two_le_card_inter [DecidableEq V] {s : Finset V} (hs : #s = 3) :
    #{u ∈ (univ : Finset V).powersetCard 3 | 2 ≤ #(u ∩ s)} = 3 * Fintype.card V - 8 := by
  have hn : 3 ≤ Fintype.card V := hs ▸ card_le_univ s
  -- a three-element set has two or three elements in common with `s`
  have hsplit : {u ∈ (univ : Finset V).powersetCard 3 | 2 ≤ #(u ∩ s)} =
      {u ∈ (univ : Finset V).powersetCard 3 | #(u ∩ s) = 2} ∪
        {u ∈ (univ : Finset V).powersetCard 3 | #(u ∩ s) = 3} := by
    rw [← filter_or]
    refine filter_congr fun u _ ↦ ?_
    have : #(u ∩ s) ≤ 3 := hs ▸ card_le_card inter_subset_right
    omega
  rw [hsplit, card_union_of_disjoint (disjoint_filter.2 fun u _ h ↦ by omega),
    card_filter_powersetCard_card_inter _ _ (by norm_num),
    card_filter_powersetCard_card_inter _ _ le_rfl, univ_inter, hs, ← compl_eq_univ_sdiff,
    card_compl, hs]
  simp only [Nat.choose_self, Nat.sub_self, Nat.choose_zero_right]
  norm_num
  omega

/-- On four vertices any two three-element sets share an edge: the neighbourhood of each consists
of all four of them. -/
example [DecidableEq V] (hV : Fintype.card V = 4) {s : Finset V} (hs : #s = 3) :
    {u ∈ (univ : Finset V).powersetCard 3 | 2 ≤ #(u ∩ s)} = (univ : Finset V).powersetCard 3 := by
  refine eq_of_subset_of_card_le (filter_subset _ _) ?_
  rw [card_filter_two_le_card_inter hs, card_powersetCard, card_univ, hV]
  decide

/-! ### The variance and the moments -/

/-- The triangle count of `G(4, 1/2)` has variance `5/8`. -/
example (hV : Fintype.card V = 4) (hp : (p : ℝ) = 1 / 2) :
    Var[fun G ↦ (G.triangleCount : ℝ); G(V, p)] = 5 / 8 := by
  rw [variance_triangleCount, hV, hp]
  norm_num [Nat.choose]

/-- A centred indicator of an event of probability `q` has third absolute moment
`q (1 - q) ((1 - q)² + q²)`. -/
theorem integral_abs_sub_pow_three_bernoulliMeasure (q : I) :
    ∫ x, |x - (q : ℝ)| ^ 3 ∂bernoulliMeasure (1 : ℝ) 0 q =
      q * (1 - q) * ((1 - q : ℝ) ^ 2 + (q : ℝ) ^ 2) := by
  rw [integral_bernoulliMeasure, zero_sub, abs_neg, abs_of_nonneg (unitInterval.nonneg q),
    abs_of_nonneg (one_sub_nonneg q), smul_eq_mul, smul_eq_mul]
  ring

/-- A centred indicator of an event of probability `q` has fourth moment
`q (1 - q) ((1 - q)³ + q³)`. -/
theorem integral_sub_pow_four_bernoulliMeasure (q : I) :
    ∫ x, (x - (q : ℝ)) ^ 4 ∂bernoulliMeasure (1 : ℝ) 0 q =
      q * (1 - q) * ((1 - q : ℝ) ^ 3 + (q : ℝ) ^ 3) := by
  rw [integral_bernoulliMeasure, smul_eq_mul, smul_eq_mul]
  ring

/-- A centred indicator of an event of probability `1/2` has third absolute moment `1/8`. -/
example {q : I} (hq : (q : ℝ) = 1 / 2) :
    ∫ x, |x - (q : ℝ)| ^ 3 ∂bernoulliMeasure (1 : ℝ) 0 q = 1 / 8 := by
  rw [integral_abs_sub_pow_three_bernoulliMeasure, hq]
  norm_num

/-! ### The value of the bound -/

/-- The bound of `TauCeti.Probability.wassersteinEDist_triangleCount_le` for `n` vertices, with
the standard deviation `s` written out. -/
noncomputable def triangleCountBound (n : ℕ) (p : ℝ) : ℝ :=
  let s : ℝ := √(n.choose 3 * p ^ 3 * (1 - p ^ 3 + 3 * (n - 3) * p ^ 2 * (1 - p)))
  (3 * n - 8) ^ 2 / s ^ 3 *
      (n.choose 3 * p ^ 3 * (1 - p ^ 3) * ((1 - p ^ 3) ^ 2 + (p ^ 3) ^ 2)) +
    4 * (3 * n - 8) ^ (3 / 2 : ℝ) / (√π * s ^ 2) *
      √(n.choose 3 * p ^ 3 * (1 - p ^ 3) * ((1 - p ^ 3) ^ 3 + (p ^ 3) ^ 3))

/-- For `0 < p < 1` and `n ≥ 3` vertices, the standardized triangle count is within
`triangleCountBound n p` of the standard normal law. -/
theorem wassersteinEDist_le_triangleCountBound (hn : 3 ≤ Fintype.card V) (hp₀ : 0 < (p : ℝ))
    (hp₁ : (p : ℝ) < 1) :
    wassersteinEDist 1 (G(V, p).map fun G ↦
        ((G.triangleCount : ℝ) - (Fintype.card V).choose 3 * (p : ℝ) ^ 3) /
          √Var[fun G ↦ (G.triangleCount : ℝ); G(V, p)]) (gaussianReal 0 1) ≤
      ENNReal.ofReal (triangleCountBound (Fintype.card V) p) := by
  have hpos := variance_triangleCount_pos (V := V) p hn hp₀ hp₁
  have h := wassersteinEDist_triangleCount_le p (sqrt_pos.2 hpos)
    ((sq_sqrt hpos.le).trans (variance_triangleCount p))
  rw [variance_triangleCount] at h ⊢
  exact h

/-- At `n = 6`, `p = 1/2` the bound is about `32.6`. -/
theorem triangleCountBound_six_mem_Ioo : triangleCountBound 6 (1 / 2) ∈ Set.Ioo 32.5 32.6 := by
  have h10 : (10 : ℝ) ^ (3 / 2 : ℝ) = 10 * √10 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add (by norm_num), rpow_one,
      ← sqrt_eq_rpow]
  have heq : triangleCountBound 6 (1 / 2) =
      4375 / (128 * √5) + 8 * √10 / √π * √(1505 / 1024) := by
    have h5 : √5 ^ 2 = (5 : ℝ) := sq_sqrt (by norm_num)
    simp only [triangleCountBound, show Nat.choose 6 3 = 20 by decide]
    norm_num
    rw [h10, pow_succ √5 2, h5]
    ring
  have h5₁ := sqrt_five_gt_d7
  have h5₂ := sqrt_five_lt_d6
  have h10₁ : 3.1622 < √10 := lt_sqrt_of_sq_lt (by norm_num)
  have h10₂ : √10 < 3.1623 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have hπ₁ : 1.7724 < √π := lt_sqrt_of_sq_lt (lt_trans (by norm_num) pi_gt_d4)
  have hπ₂ : √π < 1.7725 := (sqrt_lt' (by norm_num)).2 (pi_lt_d4.trans (by norm_num))
  have ht₁ : 1.2123 < √(1505 / 1024) := lt_sqrt_of_sq_lt (by norm_num)
  have ht₂ : √(1505 / 1024) < 1.2124 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [heq]
  constructor
  · calc (32.5 : ℝ) < 4375 / (128 * 2.236068) + 8 * 3.1622 / 1.7725 * 1.2123 := by norm_num
      _ < _ := by gcongr
  · calc 4375 / (128 * √5) + 8 * √10 / √π * √(1505 / 1024) <
          4375 / (128 * 2.2360679) + 8 * 3.1623 / 1.7724 * 1.2124 := by gcongr
      _ < 32.6 := by norm_num

end TauCeti.Examples.SteinTriangleCount
