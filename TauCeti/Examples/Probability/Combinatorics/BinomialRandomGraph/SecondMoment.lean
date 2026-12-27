/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Combinatorics.BinomialRandomGraph.IsolatedCount
import TauCeti.Probability.Combinatorics.BinomialRandomGraph.SecondMoment

/-!
# Regression example: the second moment method for components

If `n p_n → c` with `0 < c < 1`, then the hypotheses of the existence theorem hold at the constant
threshold `k = 2`: a given vertex has a neighbour with probability bounded away from `0`, so
`G(n, p_n)` has an edge outside an event of probability `O(n ^ (-δ))`, for every `δ < 1`.
-/

open Asymptotics Filter MeasureTheory Real SimpleGraph Topology unitInterval

example {c δ : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {p : ℕ → I}
    (hp : Tendsto (fun n : ℕ ↦ n * (p n : ℝ)) atTop (𝓝 c)) (hδ : δ < 1) :
    (fun n : ℕ ↦ G(Fin n, p n).real {G | ∀ w, G.componentSize w < 2}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  obtain ⟨d, hcd, hd1⟩ := exists_between hc1
  -- Any `b > 0` with `2 b < 1 - δ` will do, as `P(|C(v)| ≥ 2)` does not tend to `0`.
  refine isBigO_binomialRandom_real_setOf_forall_componentSize_lt (a := 0) (b := (1 - δ) / 4)
    (k := fun _ ↦ 2) (hc0.trans hcd) hd1 ?_ (by simp) ?_ (by linarith)
  · filter_upwards [hp.eventually_le_const hcd] with n hn
    refine (mul_le_mul_of_nonneg_right ?_ (p n).property.1).trans hn
    exact_mod_cast Nat.sub_le n 1
  have hpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-((1 - δ) / 4))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have he : 0 < 1 - exp (-(c / 4)) := sub_pos.2 (exp_lt_one_iff.2 (by linarith))
  filter_upwards [hpow.eventually_le_const he, hp.eventually_const_le (half_lt_self hc0),
    eventually_ge_atTop 2] with n hn hpn hn2
  let v : Fin n := ⟨0, by omega⟩
  refine ⟨v, hn.trans ?_⟩
  -- The vertex `v` is isolated with probability
  -- `(1 - p) ^ (n - 1) ≤ e ^ (-(n - 1) p) ≤ e ^ (-c / 4)`.
  have hiso : G(Fin n, p n).real {G | G.IsIsolated v} ≤ exp (-(c / 4)) := by
    have hn2' : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have hp0 : (0 : ℝ) ≤ p n := (p n).property.1
    rw [binomialRandom_real_setOf_isIsolated, Fintype.card_fin]
    calc _ ≤ exp (-(p n : ℝ)) ^ (n - 1) :=
          pow_le_pow_left₀ (sub_nonneg.2 (p n).property.2) (one_sub_le_exp_neg _) _
      _ = exp (-((n - 1) * p n)) := by
          rw [← exp_natCast_mul, Nat.cast_sub (by omega), Nat.cast_one, mul_neg]
      _ ≤ _ := by
          gcongr
          nlinarith
  calc _ ≤ 1 - G(Fin n, p n).real {G | G.IsIsolated v} := by gcongr
    _ = G(Fin n, p n).real {G | G.IsIsolated v}ᶜ := (probReal_compl_eq_one_sub .of_discrete).symm
    _ ≤ _ := measureReal_mono fun G hG ↦ by
      -- A neighbour of `v` lies in the component of `v`.
      obtain ⟨w, hw⟩ := exists_adj_iff_not_isIsolated.mpr hG
      rw [Set.mem_ofPred_eq, ← Finset.card_pair hw.ne]
      exact card_le_componentSize (by simp [hw.reachable])
