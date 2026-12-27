/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Combinatorics.BinomialRandomGraph.SmallComponents

/-!
# Regression examples: the number of vertices of `G(n, c / n)` in large components

For edge probabilities `c / n`, clipped to `[0, 1]`, and components with at least `K log n`
vertices, the number of vertices in these components is within `n ^ a` of its mean up to
polynomially small probability, for every `a > 1 / 2`. There is no condition on `c` or `K`: the
statement covers the subcritical, critical and supercritical cases.
-/

public section

open Asymptotics Filter Finset MeasureTheory SimpleGraph

namespace TauCeti.Examples.BinomialRandomGraph

example (c K : ℝ) {a : ℝ} (ha : 1 / 2 < a) : ∃ δ : ℝ, 0 < δ ∧
    (fun n : ℕ ↦ G(Fin n, Set.projIcc 0 1 zero_le_one (c / n)).real
      {G | (n : ℝ) ^ a ≤ |(#{w | K * Real.log n ≤ (G.componentSize w : ℝ)} : ℝ) -
        ∫ H, (#{w | K * Real.log n ≤ (H.componentSize w : ℝ)} : ℝ)
          ∂G(Fin n, Set.projIcc 0 1 zero_le_one (c / n))|}) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-δ) := by
  refine ⟨a - 1 / 2, by linarith, ?_⟩
  simp_rw [← Nat.ceil_le]
  refine isBigO_binomialRandom_real_rpow_le_abs_card_le_componentSize_sub_integral ?_ ?_
    (by linarith)
  · -- The clipped value of `c / n` is at most `|c| / n`.
    refine .of_bound |c| (Eventually.of_forall fun n ↦ ?_)
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : (Set.projIcc (0 : ℝ) 1 zero_le_one (c / n) : ℝ) ≤ |c| / n := by
      rw [Set.coe_projIcc]
      exact max_le (by positivity) ((min_le_right _ _).trans (by gcongr; exact le_abs_self c))
    rw [Real.norm_of_nonneg (mul_nonneg hn'.le (Set.projIcc _ _ _ _).property.1), norm_one, mul_one]
    calc _ ≤ n * (|c| / n) := by gcongr
      _ = |c| := by field_simp
  · refine .of_bound (|K| + 1) ?_
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with n hn
    have hn : 1 ≤ Real.log n := hn
    rw [Real.norm_natCast, Real.norm_of_nonneg (by linarith)]
    have hK : K * Real.log n ≤ |K| * Real.log n := by gcongr; exact le_abs_self K
    calc (⌈K * Real.log n⌉₊ : ℝ) ≤ ⌈|K| * Real.log n⌉₊ := by gcongr
      _ ≤ |K| * Real.log n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ (|K| + 1) * Real.log n := by linarith

end TauCeti.Examples.BinomialRandomGraph
