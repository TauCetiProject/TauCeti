/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.ClopperPearson

/-!
# Checks for binomial tails and Clopper–Pearson bounds

Small binomial tails at success probability `1/2`, the Clopper–Pearson bound at the degenerate
counts and levels, and closed forms of the bound: `α` after one success in one trial,
`(1/20) ^ (1/10)` after ten successes in ten trials, `1/2` after two in two at level `1/4`, and
`1 - 1/√2` after one success in two trials at level `1/2`. After no successes in `N` trials the
upper bound is `1 - α ^ (1/N)`.

The coverage event `{k | p < cpLower α N k}` is computed exactly in three cases. With one trial and
`α < 1` it has probability `p · 1[p < α]`. At level `0` it is `{k | N < k}` when `p < 1` and empty
when `p = 1`, so it is null. At level `1` the bound is `1` at every count, and the event has
probability `1[p < 1]`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval
open TauCeti.Probability TauCeti.Probability.RandomizedSmoothing

example (q : I) (hq : (q : ℝ) = 1 / 2) : tail 2 1 q = 3 / 4 := by
  rw [tail_one]
  norm_num [hq]

example (q : I) (hq : (q : ℝ) = 1 / 2) : tail 2 2 q = 1 / 4 := by
  rw [tail_eq_sum]
  norm_num [hq]

example (q : I) (hq : (q : ℝ) = 1 / 2) : tail 3 3 q = 1 / 8 := by
  rw [tail_eq_sum]
  norm_num [hq]

example (N : ℕ) (q : I) : tail N 0 q = 1 := by
  simp

example (N : ℕ) (q : I) : tail N (N + 1) q = 0 :=
  tail_eq_zero_of_lt (Nat.lt_succ_self N) q

example (N : ℕ) : cpLower 1 N 0 = 1 := cpLower_eq_one_of_one_le le_rfl N 0

example (N : ℕ) : cpLower (1 / 2) N 0 = 0 := cpLower_zero (by norm_num) N

example (N : ℕ) : cpLower 0 N N = 0 := cpLower_eq_zero_of_nonpos le_rfl le_rfl

example (N : ℕ) : cpLower (1 / 2) N (N + 1) = 1 :=
  cpLower_eq_one_of_lt (by norm_num) (Nat.lt_succ_self N)

example {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : cpLower α 1 1 = α := by
  rw [cpLower_self hα₀ hα₁ le_rfl, Nat.cast_one, div_one, Real.rpow_one]

example : cpLower (1 / 20) 10 10 = (1 / 20 : ℝ) ^ ((1 : ℝ) / 10) := by
  rw [cpLower_self (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- One tail evaluation certifies `1/2 ≤ cpLower (1/4) 2 2`, and the bound equals `1/2`. -/
example (q : I) (hq : (q : ℝ) = 1 / 2) :
    (q : ℝ) ≤ cpLower (1 / 4) 2 2 ∧ cpLower (1 / 4) 2 2 = 1 / 2 := by
  refine ⟨le_cpLower_of_tail_le ?_, ?_⟩
  · rw [tail_eq_sum]
    norm_num [hq]
  · rw [cpLower_self (by norm_num) (by norm_num) (by norm_num), Nat.cast_ofNat,
      ← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

/-- After one success in two trials at level `1/2` the bound is `1 - 1/√2`, below `1/2`. -/
example : cpLower (1 / 2) 2 1 = 1 - 1 / √2 := by
  have hb : ((2 : ℕ) : ℝ) - 1 + 1 = 2 := by norm_num
  rw [cpLower_eq_quantile_betaMeasure (by norm_num) le_rfl (by norm_num), Nat.cast_one, hb,
    quantile_betaMeasure_one_left two_pos (by norm_num)]
  norm_num [Real.sqrt_eq_rpow, Real.div_rpow]

/-- The degenerate values are simp lemmas, applied when their hypotheses are available. -/
example (N : ℕ) {α : ℝ} (hα : α < 1) :
    cpLower 1 N 0 = 1 ∧ cpLower α N 0 = 0 ∧ cpLower 0 N N = 0 ∧ cpLower 1 N (N + 1) = 1 := by
  simp [hα]

/-- After no successes in `N ≥ 1` trials the upper Clopper–Pearson bound
`1 - cpLower α N (N - 0)` is `1 - α ^ (1/N)`. -/
example {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    1 - cpLower α N (N - 0) = 1 - α ^ ((1 : ℝ) / N) := by
  rw [Nat.sub_zero, cpLower_self hα₀ hα₁ hN]

/-! ### Coverage events -/

/-- With one trial and `α ∈ [0, 1)`, the coverage event `{k | p < cpLower α 1 k}` has probability
`p · 1[p < α]`, which is at most `α`. -/
example {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (p : I) :
    Bin(1, p).real {k | (p : ℝ) < cpLower α 1 k} = if (p : ℝ) < α then (p : ℝ) else 0 := by
  have h0 : cpLower α 1 0 = 0 := cpLower_zero hα₁ 1
  have h1 : cpLower α 1 1 = α := by
    rw [cpLower_self hα₀ hα₁.le le_rfl, Nat.cast_one, div_one, Real.rpow_one]
  split_ifs with hp
  · -- the bounds at the counts `0`, `1` and `k + 2` are `0`, `α > p` and `1 > p`,
    -- so the event is `{k | 1 ≤ k}`
    have hS : {k | (p : ℝ) < cpLower α 1 k} = {k | 1 ≤ k} := by
      ext k
      rcases k with _ | _ | k
      · simp [h0, unitInterval.nonneg p]
      · simp [h1, hp]
      · simp [cpLower_eq_one_of_lt hα₀ (by omega : 1 < k + 2), hp.trans hα₁]
    rw [hS, ← tail_def, tail_one, pow_one, sub_sub_cancel]
  · -- the event lies in `{k | 2 ≤ k}`, which has probability `0`
    refine le_antisymm ?_ measureReal_nonneg
    calc Bin(1, p).real {k | (p : ℝ) < cpLower α 1 k}
        ≤ Bin(1, p).real {k | 2 ≤ k} := by
          refine measureReal_mono fun k hk => ?_
          rcases k with _ | _ | k
          · simp [h0, not_lt.2 (unitInterval.nonneg p)] at hk
          · simp [h1, hp] at hk
          · simp
      _ = 0 := by rw [← tail_def, tail_eq_zero_of_lt one_lt_two]

/-- At level `α = 0` the coverage event is `{k | N < k}` when `p < 1` and empty when `p = 1`;
either way it has probability `0`. -/
example (N : ℕ) (p : I) :
    {k | (p : ℝ) < cpLower 0 N k} = (if (p : ℝ) < 1 then {k | N < k} else ∅) ∧
      Bin(N, p).real {k | (p : ℝ) < cpLower 0 N k} = 0 := by
  have hS : {k | (p : ℝ) < cpLower 0 N k} = (if (p : ℝ) < 1 then {k | N < k} else ∅) := by
    ext k
    rcases le_or_gt k N with hk | hk
    · simp [cpLower_eq_zero_of_nonpos le_rfl hk, not_lt.2 (unitInterval.nonneg p), hk.not_gt]
    · simp [hk]
  refine ⟨hS, ?_⟩
  rw [hS]
  split_ifs
  · simp_rw [Nat.lt_iff_add_one_le]
    rw [← tail_def, tail_eq_zero_of_lt N.lt_add_one]
  · simp

/-- At level `α = 1` the bound is `1` at every count, so the coverage event is everything when
`p < 1` and empty when `p = 1`: its probability is `1[p < 1] ≤ 1`. -/
example (N : ℕ) (p : I) :
    Bin(N, p).real {k | (p : ℝ) < cpLower 1 N k} = if (p : ℝ) < 1 then 1 else 0 := by
  simp only [cpLower_eq_one_of_one_le le_rfl]
  split_ifs with hp <;> simp [hp]
