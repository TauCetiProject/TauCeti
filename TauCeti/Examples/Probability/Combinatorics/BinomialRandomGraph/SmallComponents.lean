/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.SmallComponents

/-!
# Regression example: the number of vertices of `G(n, 2 / n)` in large components

For the supercritical edge probabilities `2 / n`, the number of vertices in components with at least
`K log n` vertices is within `n ^ a` of its mean up to polynomially small probability, for every
`a > 1 / 2`. This is the form in which the concentration enters the giant component theorem.
-/

public section

open Asymptotics Filter Finset MeasureTheory SimpleGraph

namespace TauCeti.Examples.BinomialRandomGraph

example (K : ℝ) {a : ℝ} (ha : 1 / 2 < a) : ∃ δ : ℝ, 0 < δ ∧
    (fun n : ℕ ↦ G(Fin n, Set.projIcc 0 1 zero_le_one (2 / n)).real
      {G | (n : ℝ) ^ a ≤ |(#{w | K * Real.log n ≤ (G.componentSize w : ℝ)} : ℝ) -
        ∫ H, (#{w | K * Real.log n ≤ (H.componentSize w : ℝ)} : ℝ)
          ∂G(Fin n, Set.projIcc 0 1 zero_le_one (2 / n))|}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) :=
  ⟨a - 1 / 2, by linarith,
    isBigO_binomialRandom_real_rpow_le_abs_card_mul_log_le_componentSize_sub_integral 2 K
      (by linarith)⟩

end TauCeti.Examples.BinomialRandomGraph
