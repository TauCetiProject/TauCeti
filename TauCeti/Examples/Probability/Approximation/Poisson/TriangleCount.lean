/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Approximation.Poisson.TriangleCount
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Approximation.Poisson.LeCam
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Clique
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.EdgeProb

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

At the edge probability `1 / (n + 1)`, where `n p → 1`, the number of triangles of `G(n, p)` is
asymptotically Poisson with mean `1 / 6`: the probabilities of no triangle and of exactly one
triangle tend to `e^(-1/6)` and `e^(-1/6) / 6`.

At the edge probability `TauCeti.RandomGraph.edgeProb c n`, which is `c / n` clipped to `[0, 1]`,
the bound is asymptotically `6 c² (1 - e^(-c³ / 6)) / n`.
-/

public section

open Filter MeasureTheory ProbabilityTheory unitInterval Finset SimpleGraph TauCeti.Probability
open scoped Topology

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

/-- The edge probability `1 / (n + 1)`. -/
noncomputable def edgeProbability (n : ℕ) : I :=
  ⟨1 / ((n : ℝ) + 1), unitInterval.div_mem zero_le_one (by positivity) (by simp)⟩

/-- The value of `edgeProbability n` is `1 / (n + 1)`. -/
@[simp]
theorem coe_edgeProbability (n : ℕ) : (edgeProbability n : ℝ) = 1 / ((n : ℝ) + 1) := (rfl)

/-- The edge probability `1 / (n + 1)` is at the threshold: `n / (n + 1)` tends to `1`. -/
private theorem tendsto_card_mul_edgeProbability :
    Tendsto (fun n : ℕ ↦ (Fintype.card (Fin n) : ℝ) * edgeProbability n) atTop (𝓝 1) := by
  simpa [div_eq_mul_inv] using tendsto_natCast_div_add_atTop (1 : ℝ)

/-- With edge probability `1 / (n + 1)`, the probability that `G(n, p)` has no triangle tends to
`e^(-1/6)`. -/
theorem tendsto_cliqueFree_three_edgeProbability :
    Tendsto (fun n : ℕ ↦ G(Fin n, edgeProbability n).real {G | G.CliqueFree 3}) atTop
      (𝓝 (Real.exp (-(1 / 6)))) := by
  simpa using tendsto_binomialRandom_real_setOf_cliqueFree_three
    (tendsto_id.congr (by simp)) tendsto_card_mul_edgeProbability

/-- With edge probability `1 / (n + 1)`, the probability that `G(n, p)` has exactly one triangle
tends to `e^(-1/6) / 6`. -/
theorem tendsto_triangleCount_eq_one_edgeProbability :
    Tendsto (fun n : ℕ ↦ G(Fin n, edgeProbability n).real {G | G.triangleCount = 1}) atTop
      (𝓝 (Real.exp (-(1 / 6)) / 6)) := by
  simpa [div_eq_mul_inv] using tendsto_binomialRandom_real_setOf_triangleCount_eq
    (tendsto_id.congr (by simp)) tendsto_card_mul_edgeProbability 1

/-- The Poisson approximation bound for the number of triangles of `G(n, c / n)`, multiplied by `n`,
tends to `6 c² (1 - e^(-c³ / 6))`. -/
example {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (2 * (1 - Real.exp (-(n.choose 3 * (RandomGraph.edgeProb c n : ℝ) ^ 3))) *
        ((RandomGraph.edgeProb c n : ℝ) ^ 3 +
          3 * ((n : ℝ) - 3) * (RandomGraph.edgeProb c n : ℝ) ^ 2 *
            (1 - RandomGraph.edgeProb c n)))) atTop
      (𝓝 (6 * c ^ 2 * (1 - Real.exp (-(c ^ 3 / 6))))) :=
  tendsto_natCast_mul_two_mul_one_sub_exp_mul_pow_three_add tendsto_id
    (RandomGraph.tendsto_natCast_mul_edgeProb hc)

end TauCeti.Examples.PoissonTriangleCount
