/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Increments of sequences on a power scale

A real sequence `s` that is negligible against `n ^ (1 / p)` has increments `s (n + 1) - s n`
negligible against the same scale. Raised to the power `p`, this says
`|s (n + 1) - s n| ^ p / n → 0`. Applied to partial sums `s n = X 0 + ⋯ + X (n - 1)`, whose
increments are the summands, this is the first step of the converse of the
Marcinkiewicz–Zygmund strong law: it turns `Sₙ / n ^ (1 / p) → 0` into `|X n| ^ p / n → 0`.
The same holds with "bounded" in place of "negligible".

## Main results

* `TauCeti.tendsto_abs_sub_rpow_div_of_tendsto_div_rpow`: if `s n / n ^ (1 / p) → 0` with
  `p > 0`, then `|s (n + 1) - s n| ^ p / n → 0`.
* `TauCeti.isBoundedUnder_abs_sub_rpow_div_of_isBoundedUnder_div_rpow`: if `s n / n ^ (1 / p)` is
  bounded with `p > 0`, then `|s (n + 1) - s n| ^ p / n` is bounded.
-/

public section

open Filter Topology

namespace TauCeti

/-- One increment of `s` on the scale `n ^ (1 / p)` is bounded by the two terms it is made of, since
`(n + 1) ^ (1 / p) ≤ 2 ^ (1 / p) * n ^ (1 / p)`. -/
private theorem abs_sub_div_rpow_le (s : ℕ → ℝ) {p : ℝ} (hp : 0 < p) {n : ℕ} (hn : 0 < n) :
    |s (n + 1) - s n| / (n : ℝ) ^ (1 / p) ≤
      2 ^ (1 / p) * |s (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (1 / p)| + |s n / (n : ℝ) ^ (1 / p)| := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by linarith) _
  have hn0' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  have hsucc : ((n + 1 : ℕ) : ℝ) ^ (1 / p) ≤ 2 ^ (1 / p) * (n : ℝ) ^ (1 / p) := by
    rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]
    gcongr
    push_cast
    linarith
  simp only [abs_div, abs_of_pos hn0, abs_of_pos hn0']
  rw [div_le_iff₀ hn0]
  calc |s (n + 1) - s n| ≤ |s (n + 1)| + |s n| := abs_sub _ _
    _ = |s (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ (1 / p) * ((n + 1 : ℕ) : ℝ) ^ (1 / p) + |s n| := by
      rw [div_mul_cancel₀ _ hn0'.ne']
    _ ≤ |s (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ (1 / p) * (2 ^ (1 / p) * (n : ℝ) ^ (1 / p)) +
        |s n| := by gcongr
    _ = (2 ^ (1 / p) * (|s (n + 1)| / ((n + 1 : ℕ) : ℝ) ^ (1 / p)) +
        |s n| / (n : ℝ) ^ (1 / p)) * (n : ℝ) ^ (1 / p) := by
      field_simp

/-- Raising to the power `p` turns the scale `n ^ (1 / p)` into `n`. -/
private theorem abs_div_rpow_one_div_rpow (x : ℝ) {p : ℝ} (hp : 0 < p) (n : ℕ) :
    (|x| / (n : ℝ) ^ (1 / p)) ^ p = |x| ^ p / n := by
  rw [Real.div_rpow (abs_nonneg _) (by positivity), ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- **Increments of a sequence negligible against `n ^ (1 / p)`.** For `p > 0`, if
`s n / n ^ (1 / p) → 0`, then the increments of `s` satisfy `|s (n + 1) - s n| ^ p / n → 0`. -/
theorem tendsto_abs_sub_rpow_div_of_tendsto_div_rpow {s : ℕ → ℝ} {p : ℝ} (hp : 0 < p)
    (h : Tendsto (fun n : ℕ ↦ s n / (n : ℝ) ^ (1 / p)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ |s (n + 1) - s n| ^ p / n) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ ↦ 2 ^ (1 / p) * |s (n + 1) / ((n + 1 : ℕ) : ℝ) ^ (1 / p)| +
      |s n / (n : ℝ) ^ (1 / p)|) atTop (𝓝 0) := by
    simpa using ((h.comp (tendsto_add_atTop_nat 1)).abs.const_mul (2 ^ (1 / p))).add h.abs
  have hu : Tendsto (fun n : ℕ ↦ |s (n + 1) - s n| / (n : ℝ) ^ (1 / p)) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun n ↦ by positivity)
      ((eventually_gt_atTop 0).mono fun n hn ↦ abs_sub_div_rpow_le s hp hn) hlim
  have hpow := hu.rpow_const (Or.inr hp.le)
  rw [Real.zero_rpow hp.ne'] at hpow
  exact hpow.congr fun n ↦ abs_div_rpow_one_div_rpow _ hp n

/-- **Increments of a sequence bounded on the scale `n ^ (1 / p)`.** For `p > 0`, if
`s n / n ^ (1 / p)` is bounded, then so is `|s (n + 1) - s n| ^ p / n`. -/
theorem isBoundedUnder_abs_sub_rpow_div_of_isBoundedUnder_div_rpow {s : ℕ → ℝ} {p : ℝ}
    (hp : 0 < p) (h : IsBoundedUnder (· ≤ ·) atTop fun n : ℕ ↦ |s n / (n : ℝ) ^ (1 / p)|) :
    IsBoundedUnder (· ≤ ·) atTop fun n : ℕ ↦ |s (n + 1) - s n| ^ p / n := by
  obtain ⟨K, hK⟩ := h.eventually_le
  refine isBoundedUnder_of_eventually_le (a := (2 ^ (1 / p) * K + K) ^ p) ?_
  filter_upwards [hK, (tendsto_add_atTop_nat 1).eventually hK, eventually_gt_atTop 0]
    with n hn hn1 hn0
  rw [← abs_div_rpow_one_div_rpow _ hp]
  refine Real.rpow_le_rpow (by positivity) ((abs_sub_div_rpow_le s hp hn0).trans ?_) hp.le
  gcongr

end TauCeti
