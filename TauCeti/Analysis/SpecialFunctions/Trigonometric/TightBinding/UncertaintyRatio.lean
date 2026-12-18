/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The squared uncertainty ratio of the open chain exceeds one from `d = 4`

Source and credit: the closed form of `uncertaintyRatioSq d` is that of `uncertaintyRatio_sq_eq`,
and the bound `1 < uncertaintyRatioSq d` for `4 ≤ d` is that of `one_lt_uncertaintyRatio`, both
formalised in `leanprover-community/physlib` at commit `7e0bd142f6`
(`MaxCurrentState/Variances.lean` and `MaxCurrentState/UncertaintyRatio.lean`, author Eduardo
Nava-Hernandez, GitHub naype888-cloud). The notion was introduced in physlib pull request #1723
(`ElementalUncertainty.lean`, as `C_Nava`). The physlib theorems are statements about the
maximal-current state of the open chain; this file does not restate them. It defines the size-only
closed form `uncertaintyRatioSq d` and proves its values at `d = 2, 3, 4, 5` and the lower bound
`1 < uncertaintyRatioSq d` for `4 ≤ d` by trigonometric estimates.

`uncertaintyRatioSq d` is a closed form in `θ = π / (d + 1)` that depends on `d` only. It equals `1`
at `d = 2, 3` and is strictly greater than `1` for every `d ≥ 4`: `d = 4, 5` in closed form, `d ≥ 6`
by certified Taylor bounds on `sin` and `cos` and `Real.pi_gt_d2`.

## Main results

- `chainAngle_def`, `chainAngle_pos` : evaluation and positivity of the fundamental angle.
- `cos_chainAngle_pos` : positivity of `cos (chainAngle d)` for `2 ≤ d`.
- `uncertaintyRatioSq_def` : unfolding equation of `uncertaintyRatioSq d`.
- `uncertaintyRatioSq_two`, `uncertaintyRatioSq_three` : the value `1` at `d = 2` and `d = 3`.
- `uncertaintyRatioSq_four` : `uncertaintyRatioSq 4 = (99 - 42 √5) / 5`.
- `uncertaintyRatioSq_five` : `uncertaintyRatioSq 5 = 28 / 27`.
- `one_lt_uncertaintyRatioSq` : `1 < uncertaintyRatioSq d` for `4 ≤ d`.
-/

public noncomputable section

open Real

namespace TauCeti.TightBinding

/-- The fundamental angle `θ_d = π/(d+1)`. -/
noncomputable def chainAngle (d : ℕ) : ℝ := π / ((d : ℝ) + 1)

/-- Evaluation of `chainAngle d`. -/
theorem chainAngle_def (d : ℕ) : chainAngle d = π / ((d : ℝ) + 1) := by
  rfl

/-- The fundamental angle is positive. -/
theorem chainAngle_pos (d : ℕ) : 0 < chainAngle d := by
  rw [chainAngle_def]
  positivity

/-- The closed form `2 (d - 1) / ((d + 1) cos² θ) * (((d + 1)² + 2) / 6 * sin² θ - 1)` at
`θ = π / (d + 1)`, a function of `d` only. -/
noncomputable def uncertaintyRatioSq (d : ℕ) : ℝ :=
  2 * ((d : ℝ) - 1) / (((d : ℝ) + 1) * Real.cos (chainAngle d) ^ 2) *
    (((((d : ℝ) + 1) ^ 2 + 2) / 6) * Real.sin (chainAngle d) ^ 2 - 1)

/-- Evaluation of `uncertaintyRatioSq d`. -/
theorem uncertaintyRatioSq_def (d : ℕ) : uncertaintyRatioSq d =
    2 * ((d : ℝ) - 1) / (((d : ℝ) + 1) * Real.cos (chainAngle d) ^ 2) *
      (((((d : ℝ) + 1) ^ 2 + 2) / 6) * Real.sin (chainAngle d) ^ 2 - 1) := by
  rfl


/-! ## Values at `d = 2, 3, 4, 5` -/

/-- `uncertaintyRatioSq 2 = 1`. -/
@[simp]
theorem uncertaintyRatioSq_two : uncertaintyRatioSq 2 = 1 := by
  simp only [uncertaintyRatioSq, chainAngle, Nat.cast_ofNat]
  have e1 : (2 : ℝ) + 1 = 3 := by norm_num
  have e2 : (2 : ℝ) - 1 = 1 := by norm_num
  rw [e1, e2]
  rw [cos_pi_div_three, sq_sin_pi_div_three]
  norm_num

/-- `uncertaintyRatioSq 3 = 1`. -/
@[simp]
theorem uncertaintyRatioSq_three : uncertaintyRatioSq 3 = 1 := by
  simp only [uncertaintyRatioSq, chainAngle, Nat.cast_ofNat]
  have e1 : (3 : ℝ) + 1 = 4 := by norm_num
  have e2 : (3 : ℝ) - 1 = 2 := by norm_num
  rw [e1, e2]
  rw [cos_pi_div_four, sin_pi_div_four]
  have h2 : (√2)^2 = (2 : ℝ) := sq_sqrt (by norm_num)
  have hs : (√2 / 2)^2 = (2 : ℝ)/4 := by rw [div_pow, h2]; norm_num
  simp [hs]; norm_num

/-- `uncertaintyRatioSq 4 = (99 - 42 √5) / 5`. -/
@[simp]
theorem uncertaintyRatioSq_four : uncertaintyRatioSq 4 = (99 - 42 * √5) / 5 := by
  simp only [uncertaintyRatioSq, chainAngle, Nat.cast_ofNat]
  have e1 : (4 : ℝ) + 1 = 5 := by norm_num
  have e2 : (4 : ℝ) - 1 = 3 := by norm_num
  rw [e1, e2]
  have hc0 : cos (π / 5) = (1 + √5) / 4 := cos_pi_div_five
  have hs5 : (√5)^2 = (5 : ℝ) := sq_sqrt (by norm_num)
  have hcos2 : cos (π / 5)^2 = (3 + √5) / 8 := by
    rw [hc0]
    linear_combination (1 / 16 : ℝ) * hs5
  have hsin2 : sin (π / 5)^2 = (5 - √5) / 8 := by
    rw [sin_sq, hcos2]; ring
  rw [hcos2, hsin2]
  have e1 : ((5 : ℝ) ^ 2 + 2) / 6 = 9 / 2 := by norm_num
  rw [e1]
  have d1 : (5 : ℝ) * ((3 + √5) / 8) ≠ 0 := by positivity
  rw [div_mul_eq_mul_div, div_eq_iff d1]
  linear_combination (21 / 4 : ℝ) * hs5

private theorem one_lt_uncertaintyRatioSq_four : 1 < uncertaintyRatioSq 4 := by
  rw [uncertaintyRatioSq_four]
  have h5 : (0 : ℝ) < 5 := by norm_num
  rw [one_lt_div h5]
  have h : √5 < (47 : ℝ) / 21 := by
    rw [sqrt_lt (by norm_num : (0 : ℝ) ≤ 5) (by positivity)]; norm_num
  have hs : (√5)^2 = (5 : ℝ) := sq_sqrt (by norm_num)
  nlinarith [hs, h, sqrt_nonneg 5]

/-- `uncertaintyRatioSq 5 = 28 / 27`. -/
@[simp]
theorem uncertaintyRatioSq_five : uncertaintyRatioSq 5 = (28 : ℝ)/27 := by
  simp only [uncertaintyRatioSq, chainAngle, Nat.cast_ofNat]
  have e1 : (5 : ℝ) + 1 = 6 := by norm_num
  have e2 : (5 : ℝ) - 1 = 4 := by norm_num
  rw [e1, e2]
  rw [sq_cos_pi_div_six, sin_pi_div_six]
  norm_num

private theorem one_lt_uncertaintyRatioSq_five : 1 < uncertaintyRatioSq 5 := by
  rw [uncertaintyRatioSq_five]; norm_num

/-- The threshold `(d - 1) ((d + 1)² - 4) / ((d - 1) ((d + 1)² + 2) + 3 (d + 1))` for
`cos (π / (d + 1)) ^ 2`: below it, `1 < uncertaintyRatioSq d`
(`one_lt_uncertaintyRatioSq_of_cos_lt_threshold`). Internal to the `d ≥ 6` argument. -/
private noncomputable def thresholdUncertaintyRatio (d : ℕ) : ℝ :=
  ((d : ℝ) - 1) * (((d : ℝ) + 1) ^ 2 - 4) /
    (((d : ℝ) - 1) * (((d : ℝ) + 1) ^ 2 + 2) + 3 * ((d : ℝ) + 1))

/-- For `2 ≤ d`, `cos (chainAngle d)` is positive. -/
theorem cos_chainAngle_pos (d : ℕ) (hd : 2 ≤ d) : 0 < cos (chainAngle d) := by
  rw [chainAngle_def]
  have hNpos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, div_pos pi_pos hNpos], ?_⟩
  rw [div_lt_div_iff₀ hNpos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [pi_pos]

private theorem uncertaintyRatioSq_eq_cos_form (d : ℕ) :
    uncertaintyRatioSq d =
      ((d : ℝ) - 1) / (3 * ((d : ℝ) + 1) * cos (π / ((d : ℝ) + 1)) ^ 2) *
        ((((d : ℝ) + 1) ^ 2 - 4) -
          (((d : ℝ) + 1) ^ 2 + 2) * cos (π / ((d : ℝ) + 1)) ^ 2) := by
  rcases Nat.lt_or_ge d 2 with hdlt | hd
  · -- At `d = 0` both sides evaluate (`cos π = -1`, `sin π = 0`); at `d = 1` both
    -- sides vanish (the factor `(d - 1)`).
    have hd01 : d = 0 ∨ d = 1 := by have := hdlt; omega
    rcases hd01 with rfl | rfl
    · simp only [uncertaintyRatioSq, chainAngle, Nat.cast_zero]
      norm_num [Real.cos_pi, Real.sin_pi]
    · simp only [uncertaintyRatioSq, chainAngle, Nat.cast_one]
      norm_num [Real.cos_pi_div_two, Real.sin_pi_div_two]
  · have hcos_ne : cos (π / ((d : ℝ) + 1)) ≠ 0 := by
      have h := (cos_chainAngle_pos d hd).ne'
      rwa [chainAngle_def] at h
    set N := (d : ℝ) + 1
    set c := cos (π / N) ^ 2
    have hs : sin (π / N) ^ 2 = 1 - c := sin_sq _
    have hcos_ne' : cos (π / N) ≠ 0 := by simpa [N] using hcos_ne
    simp only [uncertaintyRatioSq, chainAngle]
    -- Fold `N`: `simp only` produces `(d : ℝ) + 1`, defeq to the `set` abbreviation.
    change
        2 * ((d : ℝ) - 1) / (N * cos (π / N) ^ 2) *
            (((N ^ 2 + 2) / 6) * sin (π / N) ^ 2 - 1) =
          ((d : ℝ) - 1) / (3 * N * cos (π / N) ^ 2) *
            ((N ^ 2 - 4) - (N ^ 2 + 2) * cos (π / N) ^ 2)
    rw [hs]
    have hc0 : c ≠ 0 := by
      have : cos (π / N) ^ 2 ≠ 0 := pow_ne_zero 2 hcos_ne'
      simpa [c] using this
    have hN0 : N ≠ 0 := by positivity
    simp only [c] at hc0 ⊢
    field_simp [hcos_ne', hN0]
    ring

private theorem one_lt_uncertaintyRatioSq_of_cos_lt_threshold
    (d : ℕ) (hd : 2 ≤ d)
    (hthr : cos (π / ((d : ℝ) + 1)) ^ 2 < thresholdUncertaintyRatio d) :
    1 < uncertaintyRatioSq d := by
  have hcos_pos : 0 < cos (π / ((d : ℝ) + 1)) := by
    have h := cos_chainAngle_pos d hd
    rwa [chainAngle_def] at h
  set N := (d : ℝ) + 1
  set c := cos (π / N) ^ 2
  have hcpos : 0 < c := by
    -- Unfold the `set` variable `c` to apply `sq_pos_of_pos`.
    change 0 < cos (π / N) ^ 2
    exact sq_pos_of_pos (by simpa [N] using hcos_pos)
  have hform : uncertaintyRatioSq d =
      ((d : ℝ) - 1) / (3 * N * c) * ((N ^ 2 - 4) - (N ^ 2 + 2) * c) := by
    simpa [N, c] using uncertaintyRatioSq_eq_cos_form d
  have hden : 0 < 3 * N * c := mul_pos (by positivity) hcpos
  set e := (N ^ 2 - 4) - (N ^ 2 + 2) * c
  have hthr' : c <
      ((d : ℝ) - 1) * (N ^ 2 - 4) /
        (((d : ℝ) - 1) * (N ^ 2 + 2) + 3 * N) := by
    simpa [c, N, thresholdUncertaintyRatio] using hthr
  have ha : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hden' : 0 < ((d : ℝ) - 1) * (N ^ 2 + 2) + 3 * N := by positivity
  have hthr_mul :
      c * (((d : ℝ) - 1) * (N ^ 2 + 2) + 3 * N) <
        ((d : ℝ) - 1) * (N ^ 2 - 4) :=
    (lt_div_iff₀ hden').mp hthr'
  have hmul : ((d : ℝ) - 1) * e > 3 * N * c := by
    simp only [e]
    nlinarith [hthr_mul]
  have hgt : ((d : ℝ) - 1) / (3 * N * c) * e > 1 := by
    have : ((d : ℝ) - 1) * e / (3 * N * c) > 1 :=
      (one_lt_div hden).mpr hmul
    convert this using 1; ring
  rwa [hform]

private theorem sinLowerBound_poly_gt (n : ℕ) (hn : 7 ≤ n) :
    ((314 : ℝ)/100)^2 * (1 - ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2)) *
        ((n:ℝ)^3 - 2*(n:ℝ)^2 + 5*(n:ℝ) - 4) >
      (9*(n:ℝ) - 12) * (n:ℝ)^2 := by
  -- The left side grows like `(3.14)² · n³` against `9 · n³` on the right, and
  -- `(3.14)² > 9` makes the inequality uniform once the `(3.15)² / (3n²)` error is small:
  -- below `n = 13` this is a finite check, from `n = 13` on every factor is replaced
  -- by an `n`-independent constant.
  by_cases hle : n ≤ 12
  · have h6 : n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by
      have := hle
      omega
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · have hn13 : 13 ≤ n := by omega
    have hnR : (13 : ℝ) ≤ n := by exact_mod_cast hn13
    have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 13) hnR
    have h314 : ((314 : ℝ)/100)^2 ≥ (985 : ℝ)/100 := by norm_num
    have hfac : 1 - ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2) ≥ (98 : ℝ)/100 := by
      have hle' : ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2) ≤
          ((315 : ℝ)/100)^2 / (3 * 13 ^ 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        nlinarith [hnR]
      have : ((315 : ℝ)/100)^2 / (3 * 13 ^ 2) ≤ (2 : ℝ)/100 := by norm_num
      linarith
    have hden : (n:ℝ)^3 - 2*(n:ℝ)^2 + 5*(n:ℝ) - 4 ≥ (n:ℝ)^3 - 2*(n:ℝ)^2 := by
      nlinarith [hnpos]
    have hden' : (n:ℝ)^3 - 2*(n:ℝ)^2 = (n:ℝ)^2 * ((n:ℝ) - 2) := by ring
    have hmain : ((985 : ℝ)/100) * ((98 : ℝ)/100) * ((n:ℝ) - 2) >
        9 * (n:ℝ) - 12 := by
      nlinarith [hnR]
    have hfacpos : (0 : ℝ) < 1 - ((315 : ℝ)/100)^2 / (3 * (n:ℝ)^2) := by
      linarith [hfac]
    have hdenpos : (0 : ℝ) < (n:ℝ)^3 - 2*(n:ℝ)^2 + 5*(n:ℝ) - 4 := by
      nlinarith [hnR]
    have hsqnn : (0 : ℝ) ≤ (n:ℝ)^2 := sq_nonneg _
    nlinarith [h314, hfac, hden, hden', hmain, hfacpos, hdenpos, hsqnn]

/-- For `N ≥ 7`, the angle `π / N` is below `1`. -/
private theorem pi_div_lt_one_of_seven_le {N : ℝ} (hN : (7 : ℝ) ≤ N) : π / N < 1 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) hN
  rw [div_lt_one hNpos]
  linarith [pi_lt_d2]

/-- Taylor lower bound `(3.14/N) (1 - ((3.15/N)²) / 6)` for `sin (π / N)`. -/
private noncomputable def sinLowerBound (N : ℝ) : ℝ :=
  ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)

/-- For `N ≥ 7`, the rational lower bound
`(3.14/N) (1 - (3.15/N)² / 6)` lies below `θ - θ³/6` with `θ = π / N`. -/
private theorem sinLowerBound_le_sub_cube (N : ℝ) (hN : (7 : ℝ) ≤ N) :
    sinLowerBound N ≤ π / N - (π / N)^3/6 := by
  simp only [sinLowerBound]
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) hN
  set θ := π / N
  have hθpos : 0 < θ := div_pos pi_pos hNpos
  have hπlo : (314 : ℝ)/100 < π := by
    have := pi_gt_d2; norm_num at this ⊢; linarith
  have hπhi : π < (315 : ℝ)/100 := by
    have := pi_lt_d2; norm_num at this ⊢; linarith
  have hθlt1 : θ < 1 := pi_div_lt_one_of_seven_le hN
  have hs0θ : θ - θ^3/6 = θ * (1 - θ^2/6) := by ring
  have hθlo : (314 : ℝ)/100 / N ≤ θ := div_le_div_of_nonneg_right hπlo.le hNpos.le
  have hθhi2 : θ ≤ (315 : ℝ)/100 / N := div_le_div_of_nonneg_right hπhi.le hNpos.le
  have hfac : 1 - θ^2/6 ≥ 1 - ((315 : ℝ)/100 / N)^2 / 6 := by
    nlinarith [hθpos, hθhi2]
  have hfacθ : 0 ≤ 1 - θ^2/6 := by
    have : θ^2 ≤ 1 := by nlinarith [hθpos, hθlt1]
    nlinarith
  have ha : (0 : ℝ) ≤ (314 : ℝ)/100 / N := by positivity
  rw [hs0θ]
  calc ((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)
      ≤ ((314 : ℝ)/100 / N) * (1 - θ^2/6) := mul_le_mul_of_nonneg_left hfac ha
    _ ≤ θ * (1 - θ^2/6) := mul_le_mul_of_nonneg_right hθlo hfacθ

private theorem cos_sq_lt_one_sub_sinLowerBound_sq (N : ℝ) (hN : (7 : ℝ) ≤ N) :
    cos (π / N) ^ 2 < 1 - (sinLowerBound N) ^ 2 := by
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 7) hN
  set θ := π / N
  have hθpos : 0 < θ := div_pos pi_pos hNpos
  have hθlt1 : θ < 1 := pi_div_lt_one_of_seven_le hN
  have hs0pos : 0 < θ - θ^3/6 := by
    have : θ^2 < 6 := by nlinarith [hθpos, hθlt1]
    nlinarith [hθpos, this]
  have hsin : θ - θ^3/6 < sin θ := sin_gt_sub_cube hθpos
  set s0 := θ - θ^3/6
  set s0lo := sinLowerBound N with hs0lo
  have hcos2 : cos θ ^ 2 < 1 - s0 ^ 2 := by
    have hsq : s0^2 < sin θ ^ 2 :=
      pow_lt_pow_left₀ hsin hs0pos.le (by norm_num)
    linarith [cos_sq' θ]
  have hfac_s0lo_pos : 0 ≤ 1 - ((315 : ℝ)/100 / N)^2 / 6 := by
    have hle : ((315 : ℝ)/100 / N)^2 / 6 ≤ ((315 : ℝ)/100 / 7)^2 / 6 := by
      have : (315 : ℝ)/100 / N ≤ (315 : ℝ)/100 / 7 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) hN
      have hnn : (0 : ℝ) ≤ 315/100/N := by positivity
      nlinarith [this, hnn]
    have : ((315 : ℝ)/100 / 7)^2 / 6 < 1 := by norm_num
    linarith
  have hs0_ge : s0 ≥ s0lo := sinLowerBound_le_sub_cube N hN
  have hpos_lo : 0 ≤ s0lo := by simp only [hs0lo, sinLowerBound]; positivity
  have hs0sq : s0 ^ 2 ≥ s0lo ^ 2 :=
    pow_le_pow_left₀ hpos_lo hs0_ge 2
  linarith [hcos2, hs0sq]

private theorem one_sub_thresholdUncertaintyRatio_eq (d : ℕ) (hd : 2 ≤ d) :
    1 - thresholdUncertaintyRatio d =
      (9 * ((d : ℝ) + 1) - 12) /
        (((d : ℝ) + 1) ^ 3 - 2 * ((d : ℝ) + 1) ^ 2 +
          5 * ((d : ℝ) + 1) - 4) := by
  set N := (d : ℝ) + 1
  have hd1 : (d : ℝ) - 1 = N - 2 := by ring
  have hden0 : (N - 2) * (N ^ 2 + 2) + 3 * N ≠ 0 := by
    have : 0 < N - 2 := by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith
    positivity
  have hthr : thresholdUncertaintyRatio d =
      (N - 2) * (N ^ 2 - 4) / ((N - 2) * (N ^ 2 + 2) + 3 * N) := by
    unfold thresholdUncertaintyRatio; rw [hd1]
  rw [hthr]
  have hD : (N - 2) * (N ^ 2 + 2) + 3 * N =
      N ^ 3 - 2 * N ^ 2 + 5 * N - 4 := by ring
  rw [hD]
  have hden : N ^ 3 - 2 * N ^ 2 + 5 * N - 4 ≠ 0 := by
    rw [← hD]; exact hden0
  rw [one_sub_div hden]
  congr 1
  ring

/-- Weakened lower bound on the square of the Taylor lower bound for `sin (π / N)`. -/
private theorem sq_sinLowerBound_ge (N : ℝ) (hNpos : 0 < N) :
    (sinLowerBound N) ^ 2 ≥
      ((314 : ℝ)/100)^2 / N ^ 2 * (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) := by
  simp only [sinLowerBound]
  have hleft : (((314 : ℝ)/100 / N) * (1 - ((315 : ℝ)/100 / N)^2 / 6)) ^ 2 =
      ((314 : ℝ)/100)^2 / N ^ 2 * (1 - ((315 : ℝ)/100 / N)^2 / 6) ^ 2 := by
    rw [mul_pow, div_pow]
  have hsq : (1 - ((315 : ℝ)/100 / N)^2 / 6) ^ 2 ≥
      1 - 2 * (((315 : ℝ)/100 / N)^2 / 6) := by
    nlinarith [sq_nonneg (((315 : ℝ)/100 / N)^2 / 6)]
  have h2u : 2 * (((315 : ℝ)/100 / N)^2 / 6) =
      ((315 : ℝ)/100)^2 / (3 * N ^ 2) := by
    field_simp [hNpos.ne']; ring
  rw [hleft]
  have hnn : (0 : ℝ) ≤ ((314 : ℝ)/100)^2 / N^2 := by positivity
  nlinarith [hsq, hnn, h2u]

/-- For `d ≥ 6`, the squared Taylor lower bound for `sin (π / (d + 1))` exceeds
`1 - thresholdUncertaintyRatio d`. -/
private theorem sq_sinLowerBound_gt_one_sub_threshold (d : ℕ) (hd : 6 ≤ d) :
    (sinLowerBound ((d : ℝ) + 1)) ^ 2 > 1 - thresholdUncertaintyRatio d := by
  have hd2 : 2 ≤ d := by omega
  set N := (d : ℝ) + 1
  have hNnat : 7 ≤ d + 1 := by omega
  have hN : (7 : ℝ) ≤ N := by
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hNpos : 0 < N := by positivity
  set s0lo := sinLowerBound N
  have hweak : s0lo ^ 2 ≥
      ((314 : ℝ)/100)^2 / N ^ 2 * (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) :=
    sq_sinLowerBound_ge N hNpos
  have h1mthr := one_sub_thresholdUncertaintyRatio_eq d hd2
  have hden_pos : 0 < N ^ 3 - 2 * N ^ 2 + 5 * N - 4 := by
    nlinarith [hN, hNpos]
  have hkey := sinLowerBound_poly_gt (d + 1) hNnat
  have hkey' :
      ((314 : ℝ)/100)^2 * (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
          (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) >
        (9 * N - 12) * N ^ 2 := by
    simpa [N] using hkey
  have h1 : 1 - thresholdUncertaintyRatio d =
      (9 * N - 12) / (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) := by
    simpa [N] using h1mthr
  rw [h1, gt_iff_lt]
  have hN2pos : 0 < N ^ 2 := sq_pos_of_pos hNpos
  have hlo :
      ((314 : ℝ)/100)^2 / N ^ 2 *
          (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
          (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) >
        9 * N - 12 := by
    have hL :
        ((314 : ℝ)/100)^2 / N ^ 2 *
            (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
            (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) =
          (((314 : ℝ)/100)^2 *
              (1 - ((315 : ℝ)/100)^2 / (3 * N ^ 2)) *
              (N ^ 3 - 2 * N ^ 2 + 5 * N - 4)) / N ^ 2 := by ring
    rw [hL, gt_iff_lt, lt_div_iff₀ hN2pos]
    linarith [hkey']
  have hmul :
      9 * N - 12 < s0lo ^ 2 * (N ^ 3 - 2 * N ^ 2 + 5 * N - 4) := by
    nlinarith [hweak, hlo, hden_pos]
  exact (div_lt_iff₀ hden_pos).mpr hmul

private theorem one_lt_uncertaintyRatioSq_of_six_le (d : ℕ) (hd : 6 ≤ d) :
    1 < uncertaintyRatioSq d := by
  have hd2 : 2 ≤ d := by omega
  set N := (d : ℝ) + 1
  have hN : (7 : ℝ) ≤ N := by
    have : (6 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hcos_ub := cos_sq_lt_one_sub_sinLowerBound_sq N hN
  set s0lo := sinLowerBound N
  have hcos_lt : cos (π / N) ^ 2 < 1 - s0lo ^ 2 := hcos_ub
  have hs0_gt : s0lo ^ 2 > 1 - thresholdUncertaintyRatio d :=
    sq_sinLowerBound_gt_one_sub_threshold d hd
  have hcos_thr : cos (π / N) ^ 2 < thresholdUncertaintyRatio d := by
    have : 1 - s0lo ^ 2 < thresholdUncertaintyRatio d := by linarith [hs0_gt]
    linarith [hcos_lt]
  exact one_lt_uncertaintyRatioSq_of_cos_lt_threshold d hd2
    (by simpa [N] using hcos_thr)

/-- `uncertaintyRatioSq d > 1` for `d ≥ 4`: `d = 4, 5` exactly, `d ≥ 6` by Taylor bounds. -/
theorem one_lt_uncertaintyRatioSq (d : ℕ) (hd : 4 ≤ d) : 1 < uncertaintyRatioSq d := by
  match d with
  | 0 | 1 | 2 | 3 => omega
  | 4 => exact one_lt_uncertaintyRatioSq_four
  | 5 => exact one_lt_uncertaintyRatioSq_five
  | n + 6 => exact one_lt_uncertaintyRatioSq_of_six_le (n + 6) (by omega)

end TauCeti.TightBinding
