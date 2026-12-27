/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.TriangleCount
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clique

/-!
# Checks for the Poisson approximation of the triangle count

The bound of `TauCeti.Probability.tvDist_triangleCount_le` is evaluated in three cases, and
compared with the exact total variation distance in the first two.

* On three vertices the triangle count of `G(V, p)` is a single Bernoulli variable with mean
  `q = p³`. The bound is then `2 (1 - e^(-q)) q`, which is the exact distance from the Poisson law
  with mean `q`. So the factor `2` in the bound cannot be lowered.
* For `p = 1` the graph is complete, and the count is the constant `N = C(n, 3)`. The distance is
  `2 (1 - e^(-N) N^N / N!)`; for `n = 4` it is `1.6093`, and the bound is `1.9634`.
* For `n = 6` and `p = 1/10` the mean is `1/50`, and the bound is less than `0.00325`.
-/

public section

open MeasureTheory ProbabilityTheory unitInterval Finset SimpleGraph TauCeti.Probability

namespace TauCeti.Examples.PoissonTriangleCount

variable {V : Type*} [Fintype V] (p : I)

/-- On three vertices the triangle count of `G(V, p)` is a Bernoulli variable with success
probability `p³`. -/
theorem map_triangleCount_of_card_eq_three (hV : Fintype.card V = 3) :
    G(V, p).map triangleCount = bernoulliMeasure (1 : ℕ) 0 (p ^ 3) := by
  have hcount : (triangleCount : SimpleGraph V → ℕ) =
      {G | G.IsClique ((univ : Finset V) : Set V)}.indicator 1 := by
    funext G
    have h := G.triangleCount_eq_sum_indicator (R := ℕ)
    rwa [Nat.cast_id, ← hV, ← card_univ, powersetCard_self, sum_singleton] at h
  rw [hcount, (hasLaw_indicator_one_bernoulliMeasure (M := ℕ) (P := G(V, p))
    (MeasurableSet.of_discrete).nullMeasurableSet).map_eq]
  congr 1
  exact Subtype.ext ((binomialRandom_real_setOf_isClique p univ).trans (by simp [hV]))

/-- On three vertices the bound of `TauCeti.Probability.tvDist_triangleCount_le`, with
`λ = C(3, 3) p³ = p³`, is an equality. -/
theorem tvDist_triangleCount_of_card_eq_three (hV : Fintype.card V = 3) :
    tvDist (G(V, p).map triangleCount) (poissonMeasure (unitInterval.toNNReal (p ^ 3))) =
      2 * (1 - Real.exp (-(unitInterval.toNNReal (p ^ 3) : ℝ))) *
        ((p : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * (p : ℝ) ^ 2 * (1 - p)) := by
  rw [map_triangleCount_of_card_eq_three p hV, tvDist_bernoulliMeasure_poissonMeasure, hV]
  simp only [unitInterval.coe_toNNReal, Set.Icc.coe_pow, Nat.cast_ofNat, sub_self]
  ring

/-- **Complete graphs.** For `p = 1` the triangle count is the constant `N = C(n, 3)`, and its law
is at distance exactly `2 (1 - e^(-N) N^N / N!)` from the Poisson law with mean `N`. -/
theorem tvDist_triangleCount_one :
    tvDist (G(V, 1).map triangleCount) (poissonMeasure ((Fintype.card V).choose 3 : ℕ)) =
      2 * (1 - Real.exp (-(Fintype.card V).choose 3) *
        ((Fintype.card V).choose 3 : ℝ) ^ (Fintype.card V).choose 3 /
          ((Fintype.card V).choose 3).factorial) := by
  simp [Measure.map_dirac, poissonMeasure_real_singleton]

/-- The complete graph on four vertices has four triangles: the distance is `1.6093`, to within
`10⁻⁴`, and the bound of `TauCeti.Probability.tvDist_triangleCount_le`, with `λ = 4`, is `1.9634`,
to within `10⁻⁴`. -/
example (hV : Fintype.card V = 4) :
    |tvDist (G(V, 1).map triangleCount) (poissonMeasure 4) - 1.6093| < 1e-4 ∧
      |2 * (1 - Real.exp (-4)) * ((1 : ℝ) ^ 3 + 3 * ((Fintype.card V : ℝ) - 3) * 1 ^ 2 * (1 - 1)) -
        1.9634| < 1e-4 := by
  have h := tvDist_triangleCount_one (V := V)
  have hc : (4 : ℕ).choose 3 = 4 := rfl
  have he : Real.exp (-4) = Real.exp (-1) ^ 4 := by
    rw [← Real.exp_natCast_mul]
    norm_num
  have h1 : Real.exp (-4) < 0.018316 := he ▸
    (pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_pos _).le (by norm_num)).trans
      (by norm_num)
  have h2 : 0.018315 < Real.exp (-4) := he ▸
    lt_trans (by norm_num) (pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by norm_num) four_ne_zero)
  rw [hV, hc, Nat.cast_ofNat, Nat.cast_ofNat] at h
  rw [h, hV, abs_sub_lt_iff, abs_sub_lt_iff]
  norm_num [Nat.factorial]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- On six vertices with `p = 1/10`, the triangle count has mean `1/50`, and its law is within
`0.00325` of the Poisson law with this mean. -/
example (hV : Fintype.card V = 6) (hp : (p : ℝ) = 1 / 10) :
    tvDist (G(V, p).map triangleCount) (poissonMeasure (1 / 50)) < 0.00325 := by
  have h := tvDist_triangleCount_le p (V := V) (lam := 1 / 50) (by
    rw [hV, hp, show (6 : ℕ).choose 3 = 20 from rfl]
    norm_num)
  have he := (abs_le.1 (Real.exp_bound (x := -(1 / 50)) (by norm_num) (n := 3) (by norm_num))).1
  rw [hV, hp] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h he
  linarith

end TauCeti.Examples.PoissonTriangleCount
