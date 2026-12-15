/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomizedSmoothing.ClopperPearson
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Checks for binomial tails and Clopper–Pearson bounds

Small binomial tails at success probability `1/2`, the Clopper–Pearson bound at the degenerate
counts and levels, and closed forms of the bound: `α` after one success in one trial, where
`Beta(1, 1)` is the uniform law on `[0, 1]` and its quantile at `α` is `α`,
`(1/20) ^ (1/10)`, between `0.7411` and `0.7412`, after ten successes in ten trials, `1/2` after
two in two at level `1/4`, and `1 - 1/√2 < 1/2` after one success in two trials at level `1/2`,
which a single tail evaluation above the level already places below `1/2`.

The coverage event `{k | p < cpLower α N k}` is computed exactly in three cases: with one trial
at level `α ∈ [0, 1)` it has probability `p · 1[p < α]`; at level `0` it is `{k | N < k}` for
`p < 1`, empty for `p = 1`, and null under `Bin(N, p)`; at level `1` it has probability
`1[p < 1]`. After no successes in `N ≥ 1` trials the upper bound is `1 - α ^ (1 / N)`.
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

example {α : ℝ} (hα : α ∈ Ioo 0 1) :
    cpLower α 1 1 = (betaMeasure 1 1).quantile α ∧ (betaMeasure 1 1).quantile α = α := by
  refine ⟨by simpa using cpLower_eq_quantile_betaMeasure hα le_rfl le_rfl, ?_⟩
  rw [betaMeasure_one_one, quantile_uniformMeasure zero_lt_one hα]
  ring

example : cpLower (1 / 20) 10 10 = (1 / 20 : ℝ) ^ ((1 : ℝ) / 10) := by
  rw [cpLower_self (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-- After ten successes in ten trials at level `1/20` the bound is `0.7411…`: it lies strictly
between `0.7411` and `0.7412`, since `0.7411 ^ 10 < 1/20 < 0.7412 ^ 10`. -/
example : 0.7411 < cpLower (1 / 20) 10 10 ∧ cpLower (1 / 20) 10 10 < 0.7412 := by
  rw [cpLower_self (by norm_num) (by norm_num) (by norm_num), Nat.cast_ofNat, one_div (10 : ℝ),
    Real.lt_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num),
    Real.rpow_inv_lt_iff_of_pos (by norm_num) (by norm_num) (by norm_num)]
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
example : cpLower (1 / 2) 2 1 = 1 - 1 / √2 ∧ 1 - 1 / √2 < (1 / 2 : ℝ) := by
  have hb : ((2 : ℕ) : ℝ) - 1 + 1 = 2 := by norm_num
  refine ⟨?_, ?_⟩
  · rw [cpLower_eq_quantile_betaMeasure (by norm_num) le_rfl (by norm_num), Nat.cast_one, hb,
      quantile_betaMeasure_one_left two_pos (by norm_num)]
    norm_num [Real.sqrt_eq_rpow, Real.div_rpow]
  · have : √2 < 2 := by
      rw [Real.sqrt_lt' two_pos]
      norm_num
    rw [sub_lt_comm, lt_div_iff₀ (by positivity)]
    linarith

/-- One tail evaluation above the level places the success probability above the bound:
`tail 2 1 (1/2) = 3/4 > 1/2` gives `cpLower (1/2) 2 1 < 1/2`, without the closed form. -/
example (q : I) (hq : (q : ℝ) = 1 / 2) : cpLower (1 / 2) 2 1 < q := by
  refine not_le.1 fun h => ?_
  have := (le_cpLower_iff (by rw [tail_prob_zero 2 le_rfl]; norm_num)).1 h
  rw [tail_one, hq] at this
  norm_num at this

/-- The degenerate values are simp lemmas, applied when their hypotheses are available. -/
example (N : ℕ) {α : ℝ} (hα : α < 1) :
    cpLower 1 N 0 = 1 ∧ cpLower α N 0 = 0 ∧ cpLower 0 N N = 0 ∧ cpLower 1 N (N + 1) = 1 := by
  simp [hα]

/-! ### Coverage -/

/-- With one trial at level `α ∈ [0, 1)` the coverage event `{k | p < cpLower α 1 k}` has
probability `p · 1[p < α]`, which is at most `α` as `binomial_real_lt_cpLower_le` requires. The
bound is `0`, `α` and `1` after `0`, `1` and more than one success, and `Bin(1, p)` gives no mass
to more than one success. -/
example {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) (p : I) :
    Bin(1, p).real {k | (p : ℝ) < cpLower α 1 k} = if (p : ℝ) < α then (p : ℝ) else 0 := by
  have hc : ∀ k, cpLower α 1 k = if k = 0 then 0 else if k = 1 then α else 1 := fun k => by
    rcases k with _ | _ | k
    · simp [hα₁]
    · simp [cpLower_self hα₀ hα₁.le le_rfl]
    · simp [cpLower_eq_one_of_lt hα₀ (by omega : 1 < k + 2)]
  split_ifs with hpα
  · have hS : {k | (p : ℝ) < cpLower α 1 k} = {k | 1 ≤ k} := by
      ext (_ | _ | k)
      · simpa [hc] using unitInterval.nonneg p
      · simp [hc, hpα]
      · simp [hc, hpα.trans hα₁]
    rw [hS, ← tail_def, tail_one]
    ring
  · refine le_antisymm ?_ measureReal_nonneg
    calc Bin(1, p).real {k | (p : ℝ) < cpLower α 1 k} ≤ Bin(1, p).real {k | 2 ≤ k} := by
          refine measureReal_mono (fun k hk => ?_) (measure_ne_top _ _)
          rcases k with _ | _ | k
          · simp [hc, (unitInterval.nonneg p).not_gt] at hk
          · exact absurd (by simpa [hc] using hk) hpα
          · simp
      _ = 0 := by rw [← tail_def, tail_eq_zero_of_lt (by norm_num)]

/-- At level `α = 0` the bound is `0` for every count `k ≤ N`, so for `p < 1` the coverage event
is `{k | N < k}`, and for `p = 1` it is empty. -/
example (N : ℕ) (p : I) (hp : (p : ℝ) < 1) : {k | (p : ℝ) < cpLower 0 N k} = {k | N < k} := by
  ext k
  rcases le_or_gt k N with hk | hk
  · simp only [mem_ofPred_eq, cpLower_eq_zero_of_nonpos le_rfl hk]
    exact iff_of_false (unitInterval.nonneg p).not_gt hk.not_gt
  · simp [hk, hp]

example (N : ℕ) : {k | ((1 : I) : ℝ) < cpLower 0 N k} = ∅ := by
  ext k
  simp [cpLower_le_one]

/-- At level `α = 0` the coverage event has probability `0`. -/
example (N : ℕ) (p : I) : Bin(N, p).real {k | (p : ℝ) < cpLower 0 N k} = 0 := by
  refine le_antisymm ?_ measureReal_nonneg
  calc Bin(N, p).real {k | (p : ℝ) < cpLower 0 N k} ≤ Bin(N, p).real {k | N + 1 ≤ k} := by
        refine measureReal_mono (fun k hk => ?_) (measure_ne_top _ _)
        rw [mem_ofPred_eq] at hk ⊢
        by_contra hkN
        rw [cpLower_eq_zero_of_nonpos le_rfl (by omega)] at hk
        exact (unitInterval.nonneg p).not_gt hk
    _ = 0 := by rw [← tail_def, tail_eq_zero_of_lt (Nat.lt_succ_self N)]

/-- At level `α = 1` the bound is `1` for every count, so the coverage event is everything when
`p < 1` and empty when `p = 1`: its probability is `1[p < 1] ≤ 1`. -/
example (N : ℕ) (p : I) :
    Bin(N, p).real {k | (p : ℝ) < cpLower 1 N k} = if (p : ℝ) < 1 then 1 else 0 := by
  split_ifs with hp <;> simp [hp]

/-! ### The upper bound -/

/-- After `k = 0` successes in `N ≥ 1` trials the upper Clopper–Pearson bound
`1 - cpLower α N (N - k)`, whose coverage is `binomial_real_one_sub_cpLower_sub_lt_le`, is
`1 - α ^ (1 / N)`. -/
example {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    1 - cpLower α N (N - 0) = 1 - α ^ ((1 : ℝ) / N) := by
  rw [Nat.sub_zero, cpLower_self hα₀ hα₁ hN]
