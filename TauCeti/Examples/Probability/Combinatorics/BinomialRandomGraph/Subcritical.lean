/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Subcritical
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Regression examples: the largest component of a subcritical binomial random graph

* In `G(1000, 1/2000)` a component of more than `100` vertices has probability less than `10⁻⁵`.
* The largest component of `G(n, c/n)`, with `c/n` clipped to `[0, 1]` and `0 < c < 1`, has more
  than `a log n` vertices with probability tending to `0`, for every `a > 1 / (c - 1 - log c)`.
* The largest component of the edgeless graph on two vertices has one vertex, and that of the
  complete graph has two.
-/

open Filter MeasureTheory Real SimpleGraph Topology unitInterval

-- At `l = 1/2` the bound is `1000 e^{-100 (log 2 - 1/2)} = 1000 e^{50} / 2^{100}`.
example (p : I) (hp : (p : ℝ) = 1 / 2000) :
    G(Fin 1000, p).real {G | 100 < G.maxComponentSize} < 1 / 10 ^ 5 := by
  refine (binomialRandom_real_lt_maxComponentSize_le (m := 1000) (l := 1 / 2) (by simp)
    (by norm_num) (by rw [hp]; norm_num) 100).trans_lt ?_
  have hexp : exp (-((100 : ℕ) * (1 / 2 - 1 - log (1 / 2)))) = exp 1 ^ 50 / 2 ^ 100 := by
    rw [← exp_natCast_mul, eq_div_iff (by positivity),
      ← exp_log (show (0 : ℝ) < 2 ^ 100 by positivity), ← exp_add, log_pow, one_div, log_inv]
    push_cast
    ring_nf
  have he : exp 1 ^ 50 < 2.7182818286 ^ 50 :=
    pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos 1).le (by norm_num)
  rw [hexp, Fintype.card_fin]
  calc _ < ((1000 : ℕ) : ℝ) * (2.7182818286 ^ 50 / 2 ^ 100) := by gcongr
    _ < _ := by norm_num

-- The edge probabilities `c / n`.
example {c a : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (ha : 1 / (c - 1 - log c) < a) :
    Tendsto (fun n : ℕ ↦ G(Fin n, Set.projIcc 0 1 zero_le_one (c / n)).real
      {G | a < G.maxComponentSize / log n}) atTop (𝓝 0) := by
  refine tendsto_binomialRandom_real_lt_maxComponentSize_div_log hc0 hc1 ha ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Set.coe_projIcc, max_eq_right (le_min zero_le_one (by positivity))]
  calc n * min 1 (c / n) ≤ n * (c / n) := by gcongr; exact min_le_right _ _
    _ = c := mul_div_cancel₀ _ hn0.ne'

-- The edgeless and the complete graph on two vertices.
example : (⊥ : SimpleGraph (Fin 2)).maxComponentSize = 1 :=
  le_antisymm (maxComponentSize_le_iff.2 fun v ↦
    componentSize_le_card (s := {v}) (by simp) (by simp)) ((maxComponentSize_pos_iff _).2 ⟨0⟩)

example : (⊤ : SimpleGraph (Fin 2)).maxComponentSize = 2 :=
  le_antisymm (maxComponentSize_le_card _)
    ((card_le_componentSize (G := ⊤) (v := (0 : Fin 2)) (s := Finset.univ)
      fun w _ ↦ connected_top.preconnected 0 w).trans (componentSize_le_maxComponentSize _ _))
