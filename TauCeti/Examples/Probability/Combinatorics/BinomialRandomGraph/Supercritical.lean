/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Supercritical
import TauCeti.Probability.GaltonWatson.PoissonExtinction

/-!
# Regression examples: component sizes in a supercritical binomial random graph

* For components of size `1` the binomial bound is `(1 - p) ^ (|V| - 1)`, the probability that a
  vertex is isolated.
* For `c > 1` the survival probability `ζ` of a Galton–Watson process with Poisson(`c`) offspring
  is positive, and for every `α < ζ` the graph `G(n, c/n)`, with `c/n` clipped to `[0, 1]`, has no
  component with between `K log n` and `α n` vertices, up to a probability `O(1/n)`.
-/

open Asymptotics Filter MeasureTheory Measure ProbabilityTheory Real SimpleGraph unitInterval
  TauCeti.Probability
open scoped NNReal

-- A vertex is isolated with probability at most `(1 - p) ^ (|V| - 1)`.
example {V : Type*} [Fintype V] (p : I) (v : V) :
    G(V, p).real {G | G.componentSize v = 1} ≤ (1 - p) ^ (Fintype.card V - 1) := by
  refine (ENNReal.toReal_mono (measure_ne_top _ _)
    (binomialRandom_componentSize_eq_le_binomial p v 1)).trans_eq ?_
  rw [← measureReal_def, Nat.sub_self, binomial_real_zero]
  simp

-- The gap in the component sizes of `G(n, c / n)`.
example {c : ℝ≥0} (hc : 1 < c) : ∃ ζ : ℝ, 0 < ζ ∧ 1 - ζ = exp (-(c * ζ)) ∧ ∀ α < ζ, ∃ K : ℝ, 0 < K ∧
    (fun n : ℕ ↦ G(Fin n, Set.projIcc 0 1 zero_le_one (c / n)).real
      {G | ∃ v, (G.componentSize v : ℝ) ∈ Set.Icc (K * log n) (α * n)}) =O[atTop]
    fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
  obtain ⟨ζ, ⟨hζ0, hζ⟩, -⟩ := existsUnique_pos_one_sub_eq_exp_neg_mul hc
  refine ⟨ζ, hζ0, hζ, fun α hα ↦
    exists_isBigO_binomialRandom_real_exists_componentSize_mem_Icc hζ hα ?_ 1⟩
  filter_upwards [eventually_ge_atTop ⌈c⌉₊, eventually_gt_atTop 0] with n hcn hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hle : (c : ℝ) / n ≤ 1 := (div_le_one hn0).2 (by exact_mod_cast Nat.ceil_le.1 hcn)
  rw [Set.projIcc_of_mem zero_le_one ⟨by positivity, hle⟩, mul_div_cancel₀ _ hn0.ne']
