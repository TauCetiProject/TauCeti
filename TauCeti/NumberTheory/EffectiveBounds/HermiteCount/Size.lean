/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.NumberTheory.EffectiveBounds.HermiteCount.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The size of the explicit Hermite count

`TauCeti/NumberTheory/EffectiveBounds/HermiteCount/Basic.lean` bounds the number of number fields
of discriminant at most `N` inside a field of characteristic `0` by the natural number
`H(N) = hermiteCountBound D_N C_N = (2 C_N + 1) ^ (D_N + 1) * D_N`, where `D_N = rankOfDiscrBdd N`
is Mathlib's degree bound `max 1 ⌊log (9N/4) / log (3π/4)⌋₊` and `C_N = coeffBoundOfDiscrBdd N`
is the coefficient bound built from Mathlib's Minkowski bound `M_N = boundOfDiscBdd N`. This file
determines the size of `H(N)`: with `L = log₂ N`, the logarithm `log₂ H(N)` is of the order of
`L³`. So the count grows faster than every power of `N`, and it is the yardstick against which
later explicit counts of number fields (for instance of fields unramified outside a fixed set of
primes) are measured.

## Main results

* `NumberField.hermiteTheorem.rankOfDiscrBdd_le_logb_add_one` and
  `NumberField.hermiteTheorem.mul_logb_sub_lt_rankOfDiscrBdd`: the degree bound is
  `4/5 · L − 1/10 < D_N ≤ L + 1`. In particular `4/5 · L − 1 < D_N`.
* `NumberField.mul_logb_le_logb_hermiteCountBound` and `NumberField.logb_hermiteCountBound_le`:
  the bounds `(D_N + 1) D_N L / 2 ≤ log₂ H(N) ≤ (D_N + 1) (D_N (L/2 + D_N + 2) + 3) + log₂ D_N`.
* `NumberField.mul_logb_pow_three_le_logb_hermiteCountBound_and_le`: **the size of the Hermite
  count**, `0.32 L³ ≤ log₂ H(N) ≤ 2 (L + 3)³`.
* `NumberField.monotone_hermiteCountBound_rankOfDiscrBdd`: `H(N)` is monotone in `N`, as are
  `D_N`, `M_N` and `C_N` (`NumberField.hermiteTheorem.rankOfDiscrBdd_mono`,
  `NumberField.hermiteTheorem.boundOfDiscBdd_mono`, `NumberField.coeffBoundOfDiscrBdd_mono`).

All bounds hold for every natural `N`, including `N = 0`, where `log₂ 0 = 0` and `D_0 = 1`.

## Implementation notes

The constants come from `3 < π < 3.15`: then `2 ≤ 9/4 ≤ 3π/4`, `(3π/4)⁴ < 2⁵` and
`(3π/4)⁹ < (9/4)¹⁰`, which give `L + 1` and `4/5 · L + 9/10` as an upper and a lower bound for
`log (9N/4) / log (3π/4)`. The lower bound for `log₂ H(N)` keeps only the factor `√N` of `M_N`;
the upper bound uses `√(1 + M_N²) ≤ M_N + 1 ≤ 2 √N 2^{D_N}` and `binom(D_N, ⌊D_N/2⌋) ≤ 2^{D_N}`.
-/

public section

open Real

namespace NumberField

namespace hermiteTheorem

/-! ### The degree bound `rankOfDiscrBdd` -/

private theorem log_three_mul_pi_div_four_bounds :
    log 2 ≤ log (3 * π / 4) ∧ log (9 / 4) ≤ log (3 * π / 4) ∧
      4 * log (3 * π / 4) < 5 * log 2 ∧ 9 * log (3 * π / 4) < 10 * log (9 / 4) := by
  have h3 := pi_gt_three
  have h315 := pi_lt_d2
  have hlt : 3 * π / 4 < 189 / 80 := by linarith
  have hpos : 0 < 3 * π / 4 := by positivity
  have h4 : log ((3 * π / 4) ^ 4) < log (2 ^ 5) := log_lt_log (by positivity)
    ((pow_lt_pow_left₀ hlt hpos.le (by norm_num)).trans_le (by norm_num))
  have h9 : log ((3 * π / 4) ^ 9) < log ((9 / 4) ^ 10) := log_lt_log (by positivity)
    ((pow_lt_pow_left₀ hlt hpos.le (by norm_num)).trans_le (by norm_num))
  simp only [log_pow, Nat.cast_ofNat] at h4 h9
  exact ⟨log_le_log two_pos (by linarith), log_le_log (by norm_num) (by linarith), h4, h9⟩

/-- For `N ≥ 1` the argument `log (9N/4) / log (3π/4)` of the floor in `rankOfDiscrBdd N` lies in
`(4/5 · L + 9/10, L + 1]`, where `L = log₂ N`. -/
private theorem logb_bounds_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    4 / 5 * logb 2 N + 9 / 10 < log ((9 / 4 : ℝ) * N) / log (3 * π / 4) ∧
      log ((9 / 4 : ℝ) * N) / log (3 * π / 4) ≤ logb 2 N + 1 := by
  obtain ⟨h2, h94, h4, h9⟩ := log_three_mul_pi_div_four_bounds
  have hℓ : 0 < log 2 := log_pos one_lt_two
  have hc : 0 < log (3 * π / 4) := hℓ.trans_le h2
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 ≤ logb 2 N := logb_nonneg one_lt_two hN'
  have hlog : log ((9 / 4 : ℝ) * N) = log (9 / 4) + logb 2 N * log 2 := by
    rw [log_mul (by norm_num) (by positivity), ← log_div_log, div_mul_cancel₀ _ hℓ.ne']
  rw [hlog, lt_div_iff₀ hc, div_le_iff₀ hc]
  constructor <;> nlinarith

/-- **The degree bound is at most `log₂ N + 1`.** -/
theorem rankOfDiscrBdd_le_logb_add_one (N : ℕ) : (rankOfDiscrBdd N : ℝ) ≤ logb 2 N + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [rankOfDiscrBdd]
  obtain ⟨hlow, hup⟩ := logb_bounds_of_one_le hN
  have hL : 0 ≤ logb 2 N := logb_nonneg one_lt_two (by exact_mod_cast hN)
  rw [rankOfDiscrBdd, Nat.cast_max, Nat.cast_one]
  refine max_le (by linarith) ((Nat.floor_le ?_).trans hup)
  linarith

/-- **The degree bound is more than `4/5 · log₂ N − 1/10`.** In particular it is more than
`4/5 · log₂ N − 1`. -/
theorem mul_logb_sub_lt_rankOfDiscrBdd (N : ℕ) :
    4 / 5 * logb 2 N - 1 / 10 < rankOfDiscrBdd N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · norm_num [rankOfDiscrBdd]
  obtain ⟨hlow, -⟩ := logb_bounds_of_one_le hN
  have hfloor := Nat.lt_floor_add_one (log ((9 / 4 : ℝ) * N) / log (3 * π / 4))
  have hmax : (⌊log ((9 / 4 : ℝ) * N) / log (3 * π / 4)⌋₊ : ℝ) ≤ rankOfDiscrBdd N := by
    exact_mod_cast le_max_right _ _
  linarith

/-- The degree bound `rankOfDiscrBdd N` is monotone in `N`. -/
theorem rankOfDiscrBdd_mono : Monotone rankOfDiscrBdd := by
  intro N N' h
  have hc : 0 ≤ log (3 * π / 4) :=
    (log_pos one_lt_two).le.trans log_three_mul_pi_div_four_bounds.1
  refine max_le_max le_rfl (Nat.floor_le_floor (div_le_div_of_nonneg_right ?_ hc))
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero, mul_zero, log_zero]
    rcases Nat.eq_zero_or_pos N' with rfl | hN'
    · simp
    · exact log_nonneg (by nlinarith [(Nat.one_le_cast (α := ℝ)).2 hN'])
  · exact log_le_log (by positivity) (by gcongr)

/-- Mathlib's bound `boundOfDiscBdd N` for the Minkowski bound is monotone in `N`. -/
theorem boundOfDiscBdd_mono : Monotone boundOfDiscBdd := by
  intro N N' h
  have hD := rankOfDiscrBdd_mono h
  dsimp only [boundOfDiscBdd]
  gcongr
  exact one_le_two

end hermiteTheorem

open hermiteTheorem

/-! ### The coefficient bound and the count -/

/-- The coefficient bound `coeffBoundOfDiscrBdd N` is monotone in `N`. -/
theorem coeffBoundOfDiscrBdd_mono : Monotone coeffBoundOfDiscrBdd := by
  intro N N' h
  have hD := rankOfDiscrBdd_mono h
  have hM : (boundOfDiscBdd N : ℝ) ≤ boundOfDiscBdd N' := by exact_mod_cast boundOfDiscBdd_mono h
  have hchoose : (rankOfDiscrBdd N).choose (rankOfDiscrBdd N / 2) ≤
      (rankOfDiscrBdd N').choose (rankOfDiscrBdd N' / 2) :=
    (Nat.choose_le_choose _ hD).trans (Nat.choose_le_middle _ _)
  rw [coeffBoundOfDiscrBdd_def, coeffBoundOfDiscrBdd_def]
  refine Nat.ceil_mono (mul_le_mul ?_ (by exact_mod_cast hchoose) (by positivity) (by positivity))
  calc (max √(1 + (boundOfDiscBdd N : ℝ) ^ 2) 1) ^ rankOfDiscrBdd N
      ≤ (max √(1 + (boundOfDiscBdd N' : ℝ) ^ 2) 1) ^ rankOfDiscrBdd N := by gcongr
    _ ≤ (max √(1 + (boundOfDiscBdd N' : ℝ) ^ 2) 1) ^ rankOfDiscrBdd N' :=
        pow_le_pow_right₀ (le_max_right _ _) hD

/-- **The explicit Hermite count is monotone**: `H(N) ≤ H(N')` for `N ≤ N'`, where
`H(N) = hermiteCountBound (rankOfDiscrBdd N) (coeffBoundOfDiscrBdd N)`. -/
theorem monotone_hermiteCountBound_rankOfDiscrBdd :
    Monotone fun N ↦ hermiteCountBound (rankOfDiscrBdd N) (coeffBoundOfDiscrBdd N) :=
  fun _ _ h ↦ hermiteCountBound_mono (rankOfDiscrBdd_mono h) (coeffBoundOfDiscrBdd_mono h)

/-- Bounds for the coefficient bound `C_N` through `s = max √N 1`: with `D = D_N`,
`s ^ D ≤ C_N` and `2 C_N + 1 ≤ 2 ^ 3 · (2 · 2 ^ D) ^ D · 2 ^ D · s ^ D`. -/
private theorem coeffBoundOfDiscrBdd_bounds (N : ℕ) :
    (max √(N : ℝ) 1) ^ rankOfDiscrBdd N ≤ coeffBoundOfDiscrBdd N ∧
      2 * (coeffBoundOfDiscrBdd N : ℝ) + 1 ≤
        2 ^ 3 * ((2 * 2 ^ rankOfDiscrBdd N) ^ rankOfDiscrBdd N * 2 ^ rankOfDiscrBdd N *
          (max √(N : ℝ) 1) ^ rankOfDiscrBdd N) := by
  set D := rankOfDiscrBdd N with hDdef
  set M : ℝ := (boundOfDiscBdd N : ℝ) with hMdef
  set s : ℝ := max √(N : ℝ) 1
  set B : ℝ := (max √(1 + M ^ 2) 1) ^ D * (D.choose (D / 2) : ℝ)
  have hM : M = √(N : ℝ) * 2 ^ D + 1 := by simp [hMdef, boundOfDiscBdd, hDdef]
  have hs1 : 1 ≤ s := le_max_right _ _
  have h2D : (2 : ℝ) ≤ 2 ^ D := by
    simpa using pow_le_pow_right₀ one_le_two (le_max_left _ _ : 1 ≤ D)
  have hsM : s ≤ M := by
    rw [hM]
    exact max_le (by nlinarith [sqrt_nonneg (N : ℝ)]) (by nlinarith [sqrt_nonneg (N : ℝ)])
  have hMs : M + 1 ≤ 2 * 2 ^ D * s := by
    rw [hM]
    nlinarith [le_max_left √(N : ℝ) 1, sqrt_nonneg (N : ℝ)]
  -- `s ≤ max √(1 + M²) 1 ≤ 2 · 2 ^ D · s`, and `1 ≤ binom(D, ⌊D/2⌋) ≤ 2 ^ D`.
  have hmax_low : s ≤ max √(1 + M ^ 2) 1 :=
    hsM.trans ((le_sqrt_of_sq_le (by linarith)).trans (le_max_left _ _))
  have hmax_up : max √(1 + M ^ 2) 1 ≤ 2 * 2 ^ D * s :=
    (max_le (sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩) (by linarith)).trans hMs
  have hchoose1 : (1 : ℝ) ≤ D.choose (D / 2) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self D 2)
  have hchoose2 : (D.choose (D / 2) : ℝ) ≤ 2 ^ D := by exact_mod_cast Nat.choose_le_two_pow _ _
  have hsD : s ^ D ≤ B := by
    have := pow_le_pow_left₀ (by positivity) hmax_low D
    have : 0 ≤ (max √(1 + M ^ 2) 1) ^ D := by positivity
    nlinarith
  have hB1 : 1 ≤ B := (one_le_pow₀ hs1).trans hsD
  have hBup : B ≤ (2 * 2 ^ D * s) ^ D * 2 ^ D :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hmax_up _) hchoose2 (by positivity)
      (by positivity)
  -- `C_N = ⌈B⌉₊` lies in `[B, B + 1)`.
  have hC : B ≤ (coeffBoundOfDiscrBdd N : ℝ) ∧ (coeffBoundOfDiscrBdd N : ℝ) < B + 1 := by
    rw [coeffBoundOfDiscrBdd_def]
    exact ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have : (2 * 2 ^ D * s) ^ D * 2 ^ D = (2 * 2 ^ D) ^ D * 2 ^ D * s ^ D := by ring
  exact ⟨hsD.trans hC.1, by nlinarith⟩

/-- The two estimates for the logarithm of the Hermite count, in natural logarithms: with
`D = D_N`, `log H(N)` lies between `(D + 1) D log N / 2` and
`(D + 1) (D (log N / 2 + (D + 2) log 2) + 3 log 2) + log D`. -/
private theorem log_hermiteCountBound_bounds (N : ℕ) :
    ((rankOfDiscrBdd N : ℝ) + 1) * rankOfDiscrBdd N * (log N / 2) ≤
        log (hermiteCountBound (rankOfDiscrBdd N) (coeffBoundOfDiscrBdd N)) ∧
      log (hermiteCountBound (rankOfDiscrBdd N) (coeffBoundOfDiscrBdd N)) ≤
        ((rankOfDiscrBdd N : ℝ) + 1) * (rankOfDiscrBdd N *
          (log N / 2 + (rankOfDiscrBdd N + 2) * log 2) + 3 * log 2) +
          log (rankOfDiscrBdd N) := by
  obtain ⟨hlowC, hupC⟩ := coeffBoundOfDiscrBdd_bounds N
  set D := rankOfDiscrBdd N
  set s : ℝ := max √(N : ℝ) 1
  set C : ℝ := (coeffBoundOfDiscrBdd N : ℝ)
  have hD1 : (1 : ℝ) ≤ D := Nat.one_le_cast.2 (le_max_left _ _)
  have hC0 : 0 < 2 * C + 1 := by positivity
  have hlogH : log (hermiteCountBound D (coeffBoundOfDiscrBdd N) : ℝ) =
      (D + 1) * log (2 * C + 1) + log D := by
    rw [hermiteCountBound_def, Nat.cast_mul, Nat.cast_pow, log_mul (by positivity)
      (by positivity), log_pow]
    push_cast
    ring
  -- `log s = log N / 2` also at `N = 0`, where both sides vanish.
  have hlogs : log s = log N / 2 := by
    rcases Nat.eq_zero_or_pos N with h0 | hN
    · simp [s, h0]
    rw [show s = √(N : ℝ) from max_eq_left (one_le_sqrt.2 (Nat.one_le_cast.2 hN)),
      log_sqrt (by positivity)]
  rw [hlogH]
  constructor
  · have hlow : D * (log N / 2) ≤ log (2 * C + 1) := by
      rw [← hlogs, ← log_pow]
      exact log_le_log (pow_pos (by positivity) _) (by linarith)
    nlinarith [log_nonneg hD1]
  · have hup : log (2 * C + 1) ≤ D * (log N / 2 + (D + 2) * log 2) + 3 * log 2 := by
      refine (log_le_log hC0 hupC).trans_eq ?_
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_pow,
        log_mul (by positivity) (by positivity), log_pow, hlogs]
      push_cast
      ring
    nlinarith

/-- **Lower bound for the Hermite count**: `(D_N + 1) D_N log₂ N / 2 ≤ log₂ H(N)`. -/
theorem mul_logb_le_logb_hermiteCountBound (N : ℕ) :
    ((rankOfDiscrBdd N : ℝ) + 1) * rankOfDiscrBdd N * logb 2 N / 2 ≤
      logb 2 (hermiteCountBound (rankOfDiscrBdd N) (coeffBoundOfDiscrBdd N)) := by
  have hℓ : 0 < log 2 := log_pos one_lt_two
  rw [← log_div_log, ← log_div_log, le_div_iff₀ hℓ]
  calc _ = ((rankOfDiscrBdd N : ℝ) + 1) * rankOfDiscrBdd N * (log N / 2) := by
        field_simp
    _ ≤ _ := (log_hermiteCountBound_bounds N).1

/-- **Upper bound for the Hermite count**:
`log₂ H(N) ≤ (D_N + 1) (D_N (log₂ N / 2 + D_N + 2) + 3) + log₂ D_N`. -/
theorem logb_hermiteCountBound_le (N : ℕ) :
    logb 2 (hermiteCountBound (rankOfDiscrBdd N) (coeffBoundOfDiscrBdd N)) ≤
      ((rankOfDiscrBdd N : ℝ) + 1) * (rankOfDiscrBdd N *
        (logb 2 N / 2 + rankOfDiscrBdd N + 2) + 3) + logb 2 (rankOfDiscrBdd N) := by
  have hℓ : 0 < log 2 := log_pos one_lt_two
  rw [← log_div_log, ← log_div_log, ← log_div_log, div_le_iff₀ hℓ]
  refine (log_hermiteCountBound_bounds N).2.trans_eq ?_
  field_simp
  ring

/-- **The size of the explicit Hermite count.** For every natural `N`, with `L = log₂ N`, the
logarithm to base `2` of `H(N) = hermiteCountBound (rankOfDiscrBdd N) (coeffBoundOfDiscrBdd N)`
satisfies `0.32 L³ ≤ log₂ H(N) ≤ 2 (L + 3)³`. -/
theorem mul_logb_pow_three_le_logb_hermiteCountBound_and_le (N : ℕ) :
    0.32 * logb 2 N ^ 3 ≤
        logb 2 (hermiteCountBound (rankOfDiscrBdd N) (coeffBoundOfDiscrBdd N)) ∧
      logb 2 (hermiteCountBound (rankOfDiscrBdd N) (coeffBoundOfDiscrBdd N)) ≤
        2 * (logb 2 N + 3) ^ 3 := by
  set L := logb 2 N with hLdef
  set D : ℝ := (rankOfDiscrBdd N : ℝ) with hDdef
  have hL : 0 ≤ L := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [hLdef]
    · exact logb_nonneg one_lt_two (by exact_mod_cast hN)
  have hD1 : 1 ≤ D := Nat.one_le_cast.2 (le_max_left _ _)
  have hDup : D ≤ L + 1 := rankOfDiscrBdd_le_logb_add_one N
  have hDlow : 4 / 5 * L - 1 / 10 < D := mul_logb_sub_lt_rankOfDiscrBdd N
  constructor
  · refine le_trans ?_ (mul_logb_le_logb_hermiteCountBound N)
    have hsq : 0.64 * L ^ 2 ≤ (D + 1) * D := by
      rcases le_or_gt L 1 with h | h
      · nlinarith
      · nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hsq hL]
  · refine (logb_hermiteCountBound_le N).trans ?_
    have hlogD : logb 2 D ≤ D := by
      have h := (Nat.lt_two_pow_self (n := rankOfDiscrBdd N)).le
      rw [logb_le_iff_le_rpow one_lt_two (by linarith), hDdef, Real.rpow_natCast]
      exact_mod_cast h
    nlinarith [mul_nonneg hL hL, mul_nonneg (mul_nonneg hL hL) hL, mul_nonneg (by linarith : 0 ≤ D)
      (by linarith : 0 ≤ L + 1 - D)]

end NumberField
