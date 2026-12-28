/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Combinatorics.BinomialRandomGraph.EdgeProb
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.SparseTriangles

/-!
# Triangles of `G(n, c / n)`

The limits of `SimpleGraph.tendsto_integral_triangleCount_nhds`,
`SimpleGraph.tendsto_variance_triangleCount_nhds` and
`TauCeti.tendsto_natCast_mul_two_mul_one_sub_exp_mul_pow_three_add`, at the edge probability
`TauCeti.RandomGraph.edgeProb c n`, which is `c / n` clipped to `[0, 1]`: the mean and the variance
of the number of triangles tend to `c³ / 6`, and the Poisson approximation bound is asymptotically
`6 c² (1 - e^(-c³ / 6)) / n`.
-/

open Filter MeasureTheory ProbabilityTheory SimpleGraph TauCeti.RandomGraph
open scoped Topology

variable {c : ℝ}

/-- The mean number of triangles of `G(n, c / n)` tends to `c³ / 6`. -/
example (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ ∫ G, (G.triangleCount : ℝ) ∂G(Fin n, edgeProb c n)) atTop
      (𝓝 (c ^ 3 / 6)) :=
  tendsto_integral_triangleCount_nhds (V := fun n ↦ Fin n)
    (by simp only [Fintype.card_fin]; exact tendsto_id)
    (by simpa using tendsto_natCast_mul_edgeProb hc)

/-- The variance of the number of triangles of `G(n, c / n)` tends to `c³ / 6`. -/
example (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ Var[fun G ↦ (G.triangleCount : ℝ); G(Fin n, edgeProb c n)]) atTop
      (𝓝 (c ^ 3 / 6)) :=
  tendsto_variance_triangleCount_nhds (V := fun n ↦ Fin n)
    (by simp only [Fintype.card_fin]; exact tendsto_id)
    (by simpa using tendsto_natCast_mul_edgeProb hc)

/-- The Poisson approximation bound for the number of triangles of `G(n, c / n)`, multiplied by `n`,
tends to `6 c² (1 - e^(-c³ / 6))`. -/
example (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (2 * (1 - Real.exp (-(n.choose 3 * (edgeProb c n : ℝ) ^ 3))) *
        ((edgeProb c n : ℝ) ^ 3 +
          3 * ((n : ℝ) - 3) * (edgeProb c n : ℝ) ^ 2 * (1 - edgeProb c n)))) atTop
      (𝓝 (6 * c ^ 2 * (1 - Real.exp (-(c ^ 3 / 6))))) :=
  TauCeti.tendsto_natCast_mul_two_mul_one_sub_exp_mul_pow_three_add tendsto_id
    (tendsto_natCast_mul_edgeProb hc)
