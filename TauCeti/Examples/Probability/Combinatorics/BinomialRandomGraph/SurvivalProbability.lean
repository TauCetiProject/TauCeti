/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.SurvivalProbability
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# Regression examples: large components and survival probabilities

* For the edge probabilities `c / n` with `c > 1`, clipped to `[0, 1]`, the component of a vertex of
  `G(n, c / n)` has at least `k` vertices with probability `ζ + O(k / n)`, uniformly in
  `k ≥ K log n`, where `ζ > 0` solves `1 - ζ = e^(-cζ)`.
* The lower bound by a survival probability holds for every edge probability, including `p = 1`.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph TauCeti.Probability
  unitInterval
open scoped NNReal Topology

namespace TauCeti.Examples.BinomialRandomGraph

/-- The probability that a vertex of `G(n, c / n)` lies in a component of at least `k ≥ K log n`
vertices is `ζ + O(k / n)`. -/
example {c ζ K : ℝ} (hc : 1 < c) (hζ0 : 0 < ζ) (hζ : 1 - ζ = exp (-(c * ζ)))
    (hK : 1 < K * (c - 1 - log c)) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, K * log n ≤ k → ∀ v : Fin n,
      |G(Fin n, Set.projIcc 0 1 zero_le_one (c / n)).real {G | k ≤ G.componentSize v} - ζ| ≤
        C * (k / n) := by
  lift c to ℝ≥0 using by linarith
  have hsurv := ((pos_and_one_sub_eq_exp_neg_mul_iff c).1 ⟨hζ0, hζ⟩).2
  -- For `n ≥ c` nothing is clipped, and `n p_n = c`.
  have hp : ∀ᶠ n : ℕ in atTop,
      n * (Set.projIcc (0 : ℝ) 1 zero_le_one (c / n) : ℝ) = c := by
    filter_upwards [eventually_ge_atTop ⌈c⌉₊, eventually_gt_atTop 0] with n hn hn0
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hcn : (c : ℝ) ≤ n := by exact_mod_cast Nat.ceil_le.1 hn
    rw [Set.projIcc_of_mem _ ⟨by positivity, (div_le_one hn').2 hcn⟩]
    exact mul_div_cancel₀ _ hn'.ne'
  obtain ⟨C, hC⟩ := exists_abs_binomialRandom_real_le_componentSize_sub_le
    (zero_lt_one.trans (by exact_mod_cast hc)) hK
    (tendsto_const_nhds.congr' (hp.mono fun _ h ↦ h.symm))
  refine ⟨C, ?_⟩
  filter_upwards [hC, hp] with n hC hp k hk v
  simpa [hp, hsurv] using hC k hk v

/-- With every edge present the lower bound is the survival probability for the mean
`n + 1 - k`. -/
example (n k : ℕ) (v : Fin n) :
    1 - (poissonMeasure ((n + 1 - k : ℕ) * 1)).extinctionProb ≤
      G(Fin n, 1).real {G | k ≤ G.componentSize v} := by
  simpa using one_sub_extinctionProb_le_binomialRandom_real_le_componentSize 1 v k

end TauCeti.Examples.BinomialRandomGraph
