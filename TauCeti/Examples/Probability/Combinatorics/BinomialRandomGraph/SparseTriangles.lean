/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Combinatorics.BinomialRandomGraph.LogTime
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.SparseTriangles

/-!
# Triangles of `G(n, c / n)`

The limits of `SimpleGraph.tendsto_integral_triangleCount_nhds`,
`SimpleGraph.tendsto_variance_triangleCount_nhds` and
`SimpleGraph.tendsto_card_mul_two_mul_one_sub_exp_mul`, at the edge probability
`TauCeti.RandomGraph.logTime 0 c n`, which is `c / n` clipped to `[0, 1]`: the mean and the variance
of the number of triangles tend to `c³ / 6`, and the Poisson approximation bound is asymptotically
`6 c² (1 - e^(-c³ / 6)) / n`.
-/

open Filter MeasureTheory ProbabilityTheory SimpleGraph TauCeti.RandomGraph
open scoped Topology

variable {c : ℝ}

/-- The mean number of triangles of `G(n, c / n)` tends to `c³ / 6`. -/
example (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ ∫ G, (G.triangleCount : ℝ) ∂G(Fin n, logTime 0 c n)) atTop
      (𝓝 (c ^ 3 / 6)) :=
  tendsto_integral_triangleCount_nhds (V := fun n ↦ Fin n)
    (by simp only [Fintype.card_fin]; exact tendsto_id)
    (by simpa using tendsto_natCast_mul_logTime_zero hc)

/-- The variance of the number of triangles of `G(n, c / n)` tends to `c³ / 6`. -/
example (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ Var[fun G ↦ (G.triangleCount : ℝ); G(Fin n, logTime 0 c n)]) atTop
      (𝓝 (c ^ 3 / 6)) :=
  tendsto_variance_triangleCount_nhds (V := fun n ↦ Fin n)
    (by simp only [Fintype.card_fin]; exact tendsto_id)
    (by simpa using tendsto_natCast_mul_logTime_zero hc)

/-- The Poisson approximation bound for the number of triangles of `G(n, c / n)`, multiplied by `n`,
tends to `6 c² (1 - e^(-c³ / 6))`. -/
example (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) *
      (2 * (1 - Real.exp (-(n.choose 3 * (logTime 0 c n : ℝ) ^ 3))) *
        ((logTime 0 c n : ℝ) ^ 3 +
          3 * ((n : ℝ) - 3) * (logTime 0 c n : ℝ) ^ 2 * (1 - logTime 0 c n)))) atTop
      (𝓝 (6 * c ^ 2 * (1 - Real.exp (-(c ^ 3 / 6))))) := by
  simpa using tendsto_card_mul_two_mul_one_sub_exp_mul (V := fun n ↦ Fin n)
    (p := fun n ↦ logTime 0 c n) (by simp only [Fintype.card_fin]; exact tendsto_id)
    (by simpa using tendsto_natCast_mul_logTime_zero hc)
