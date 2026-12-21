/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ValleePoussin
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Convergence

/-!
# The Chebyshev series of `|x|` and the order `1/n` of its polynomial approximation

The function `|x|` is the model function for which polynomial approximation on `[-1, 1]` is slow.
This file computes its Chebyshev coefficients,

`a₀ = 2/π`, `a_{2j} = (-1)^(j+1) 4/(π(4j² - 1))` for `j ≥ 1`, and `a_k = 0` for odd `k`,

and the values `f_n(0) = 2/(π(2⌊n/2⌋ + 1))` of its Chebyshev projections at `0`. Every term of
the series at `0` beyond the constant is `T_k(0) a_k = -|a_k|`, so the partial sums at `0`
telescope, the coefficients are absolutely summable, and the tail `∑_{k > n} |a_k|` equals
`f_n(0)`. Hence the projection of degree `n` is within `2/(π(2⌊n/2⌋ + 1))` of `|x|` on
`[-1, 1]`, with equality at `0`.

At `0` the de la Vallée Poussin mean averages the values `f_k(0)`, `n ≤ k < 2n`, so the
near-best estimate `|f - τ(f)| ≤ 4 Eₙ(f)` gives Rivlin's lower bound
`Eₙ(|x|) ≥ 1/(2π(2n - 1))`. Together with the projections, `1/(4π) ≤ n Eₙ(|x|) ≤ 2/π` for
`n ≥ 1`: the best polynomial error of `|x|` is of exact order `1/n`.

## Main results

* `TauCeti.chebyshevCoeff_abs_zero`, `TauCeti.chebyshevCoeff_abs_two_mul`,
  `TauCeti.chebyshevCoeff_abs_of_odd`: the Chebyshev coefficients of `|x|`.
* `TauCeti.chebyshevProj_abs_apply_zero`: `f_n(0) = 2/(π(2⌊n/2⌋ + 1))`.
* `TauCeti.hasSum_abs_chebyshevCoeff_abs_tail`: the tail `∑_{k > n} |a_k|` has the same value.
* `TauCeti.abs_sub_chebyshevProj_abs_le`: the error bound of the projections on `[-1, 1]`.
* `TauCeti.le_bestApproxError_abs`: `Eₙ(|x|) ≥ 1/(2π(2n - 1))`.
* `TauCeti.one_div_four_mul_pi_le_mul_bestApproxError_abs`,
  `TauCeti.mul_bestApproxError_abs_le_two_div_pi`: `1/(4π) ≤ n Eₙ(|x|) ≤ 2/π`.

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990, §3.4, Exercises 3.4.10–3.4.12,
  p. 180.
-/

public section

open Finset Polynomial Real

namespace TauCeti

/-- The integral `∫₀^{π/2} cos(kθ) cos θ dθ = -cos(kπ/2)/(k² - 1)`, for `k² ≠ 1`. -/
private theorem integral_cos_mul_cos_zero_pi_div_two {k : ℝ} (hk : k ^ 2 ≠ 1) :
    ∫ θ in (0 : ℝ)..π / 2, cos (k * θ) * cos θ = -cos (k * (π / 2)) / (k ^ 2 - 1) := by
  rw [integral_cos_mul_mul_cos hk]
  simp [neg_div]

/-- Reflection `θ ↦ π - θ`: the integral of `cos(kθ) |cos θ|` over `[π/2, π]` is `(-1)^k` times
the integral of `cos(kθ) cos θ` over `[0, π/2]`. -/
private theorem integral_cos_mul_abs_cos_pi_div_two_pi (k : ℕ) :
    ∫ θ in π / 2..π, cos (k * θ) * |cos θ| =
      (-1) ^ k * ∫ θ in (0 : ℝ)..π / 2, cos (k * θ) * cos θ := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ ↦ cos (k * θ) * |cos θ|) (a := 0) (b := π / 2) π
  simp only [sub_zero, show π - π / 2 = π / 2 by ring] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by positivity)] at hθ
  have hcos : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  rw [mul_sub, cos_nat_mul_pi_sub, cos_pi_sub, abs_neg, abs_of_nonneg hcos, mul_assoc]

/-- The integral `∫₀^π cos(kθ) |cos θ| dθ` is `(1 + (-1)^k) ∫₀^{π/2} cos(kθ) cos θ dθ`. -/
private theorem integral_cos_mul_abs_cos (k : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos (k * θ) * |cos θ| =
      (1 + (-1) ^ k) * ∫ θ in (0 : ℝ)..π / 2, cos (k * θ) * cos θ := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ ↦ cos (k * θ) * |cos θ|) MeasureTheory.volume
      a b := fun a b ↦ by apply Continuous.intervalIntegrable; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (π / 2)) (hint (π / 2) π),
    integral_cos_mul_abs_cos_pi_div_two_pi, add_mul, one_mul]
  congr 1
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  rw [Set.uIcc_of_le (by positivity)] at hθ
  rw [abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, pi_pos], hθ.2⟩)]

/-- The integral `∫₀^π cos(2jθ) |cos θ| dθ = (-1)^(j+1) 2/(4j² - 1)`. -/
private theorem integral_cos_two_mul_mul_abs_cos (j : ℕ) :
    ∫ θ in (0 : ℝ)..π, cos ((2 * j : ℕ) * θ) * |cos θ| =
      (-1) ^ (j + 1) * 2 / (4 * j ^ 2 - 1) := by
  have hj : ((2 * j : ℕ) : ℝ) ^ 2 ≠ 1 := by
    have h : (2 * j) ^ 2 ≠ 1 := fun h ↦ by rw [Nat.pow_eq_one] at h; omega
    exact_mod_cast h
  rw [integral_cos_mul_abs_cos, (even_two_mul j).neg_one_pow,
    integral_cos_mul_cos_zero_pi_div_two hj,
    show ((2 * j : ℕ) : ℝ) * (π / 2) = j * π by push_cast; ring, cos_nat_mul_pi]
  push_cast
  ring

/-- The Chebyshev coefficients of `|x|` as integrals of `cos(kθ) |cos θ|`. -/
private theorem chebyshevCoeff_abs_eq (k : ℕ) :
    chebyshevCoeff (fun x : ℝ ↦ |x|) k =
      (if k = 0 then 1 else 2) / π * ∫ θ in (0 : ℝ)..π, cos (k * θ) * |cos θ| := by
  simp only [chebyshevCoeff_def, smul_eq_mul]

/-- The odd Chebyshev coefficients of `|x|` vanish. -/
theorem chebyshevCoeff_abs_of_odd {k : ℕ} (hk : Odd k) :
    chebyshevCoeff (fun x : ℝ ↦ |x|) k = 0 := by
  rw [chebyshevCoeff_abs_eq, integral_cos_mul_abs_cos, hk.neg_one_pow, add_neg_cancel, zero_mul,
    mul_zero]

/-- The Chebyshev coefficient `a₀ = 2/π` of `|x|`. -/
@[simp]
theorem chebyshevCoeff_abs_zero : chebyshevCoeff (fun x : ℝ ↦ |x|) 0 = 2 / π := by
  have h := integral_cos_two_mul_mul_abs_cos 0
  simp only [mul_zero, Nat.cast_zero] at h
  rw [chebyshevCoeff_abs_eq, Nat.cast_zero, h]
  field_simp
  norm_num

/-- The even Chebyshev coefficients of `|x|`: `a_{2j} = (-1)^(j+1) 4/(π(4j² - 1))` for `j ≠ 0`. -/
theorem chebyshevCoeff_abs_two_mul {j : ℕ} (hj : j ≠ 0) :
    chebyshevCoeff (fun x : ℝ ↦ |x|) (2 * j) = (-1) ^ (j + 1) * 4 / (π * (4 * j ^ 2 - 1)) := by
  rw [chebyshevCoeff_abs_eq, ite_eq_right (by omega), integral_cos_two_mul_mul_abs_cos]
  field_simp
  ring

/-- The size `|a_{2j}| = 4/(π(4j² - 1))` of the even Chebyshev coefficients of `|x|`. -/
private theorem abs_chebyshevCoeff_abs_two_mul {j : ℕ} (hj : j ≠ 0) :
    |chebyshevCoeff (fun x : ℝ ↦ |x|) (2 * j)| = 4 / (π * (4 * j ^ 2 - 1)) := by
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
  have hpos : 0 < π * (4 * (j : ℝ) ^ 2 - 1) := mul_pos pi_pos (by nlinarith)
  simp [chebyshevCoeff_abs_two_mul hj, abs_div, abs_of_pos hpos]

/-- Every term `T_k(0) a_k` of the Chebyshev series of `|x|` at `0`, beyond the constant, is
`-|a_k|`. -/
private theorem eval_zero_T_mul_chebyshevCoeff_abs {k : ℕ} (hk : k ≠ 0) :
    (Chebyshev.T ℝ k).eval 0 * chebyshevCoeff (fun x : ℝ ↦ |x|) k =
      -|chebyshevCoeff (fun x : ℝ ↦ |x|) k| := by
  obtain ⟨j, rfl | rfl⟩ := k.even_or_odd'
  · have hj : j ≠ 0 := by omega
    have hT : (Chebyshev.T ℝ (2 * j : ℕ)).eval 0 = (-1) ^ j := by
      rw [show ((2 * j : ℕ) : ℤ) = 2 * (j : ℤ) by push_cast; ring, Chebyshev.T_eval_two_mul_zero,
        Int.cast_negOnePow_natCast]
    have hsq : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hT, abs_chebyshevCoeff_abs_two_mul hj, chebyshevCoeff_abs_two_mul hj, pow_succ]
    linear_combination (-4 / (π * (4 * (j : ℝ) ^ 2 - 1))) * hsq
  · rw [chebyshevCoeff_abs_of_odd (odd_two_mul_add_one j)]
    simp

/-! ## The Chebyshev projections of `|x|` at `0` -/

/-- The value of the Chebyshev projection of degree `n` of `|x|` at `0`:
`f_n(0) = 2/(π(2⌊n/2⌋ + 1))`. Since it is positive, it is also the error `||0| - f_n(0)|`. -/
@[simp]
theorem chebyshevProj_abs_apply_zero (n : ℕ) :
    chebyshevProj (fun x : ℝ ↦ |x|) n 0 = 2 / (π * (2 * (n / 2 : ℕ) + 1)) := by
  -- The odd projections repeat the preceding even ones.
  have hodd (j : ℕ) : chebyshevProj (fun x : ℝ ↦ |x|) (2 * j + 1) 0 =
      chebyshevProj (fun x : ℝ ↦ |x|) (2 * j) 0 := by
    rw [chebyshevProj_succ, chebyshevCoeff_abs_of_odd (odd_two_mul_add_one j), smul_zero,
      add_zero]
  have heven (j : ℕ) : chebyshevProj (fun x : ℝ ↦ |x|) (2 * j) 0 = 2 / (π * (2 * j + 1)) := by
    induction j with
    | zero => simp [chebyshevCoeff_abs_zero]
    | succ j ih =>
      have h := eval_zero_T_mul_chebyshevCoeff_abs (k := 2 * (j + 1)) (by omega)
      rw [abs_chebyshevCoeff_abs_two_mul j.succ_ne_zero] at h
      rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, chebyshevProj_succ, hodd, ih, smul_eq_mul,
        show 2 * j + 1 + 1 = 2 * (j + 1) by ring, h]
      have h4 : 4 * ((j.succ : ℕ) : ℝ) ^ 2 - 1 = (2 * j + 1) * (2 * j + 3) := by push_cast; ring
      rw [h4]
      push_cast
      field_simp
      ring
  obtain ⟨j, rfl | rfl⟩ := n.even_or_odd'
  · rw [heven, Nat.mul_div_cancel_left j two_pos]
  · rw [hodd, heven, show (2 * j + 1) / 2 = j by omega]

/-- The partial sums of `|a_k|`, `k ≥ 1`, are `a₀ - f_N(0)`. -/
private theorem sum_range_abs_chebyshevCoeff_abs_succ (N : ℕ) :
    ∑ k ∈ range N, |chebyshevCoeff (fun x : ℝ ↦ |x|) (k + 1)| =
      2 / π - chebyshevProj (fun x : ℝ ↦ |x|) N 0 := by
  rw [chebyshevProj_def, sum_range_succ', chebyshevCoeff_abs_zero]
  simp only [smul_eq_mul, eval_zero_T_mul_chebyshevCoeff_abs (Nat.succ_ne_zero _),
    sum_neg_distrib, Nat.cast_zero, Chebyshev.T_zero, eval_one, one_mul]
  ring

/-- The Chebyshev coefficients of `|x|` are absolutely summable. -/
theorem summable_abs_chebyshevCoeff_abs :
    Summable fun k ↦ |chebyshevCoeff (fun x : ℝ ↦ |x|) k| := by
  refine (summable_nat_add_iff 1).1 (summable_of_sum_range_le (c := 2 / π)
    (fun _ ↦ abs_nonneg _) fun N ↦ ?_)
  rw [sum_range_abs_chebyshevCoeff_abs_succ, chebyshevProj_abs_apply_zero]
  have : 0 < 2 / (π * (2 * (N / 2 : ℕ) + 1)) := by positivity
  linarith

/-- The tail `∑_{k > n} |a_k|` of the Chebyshev coefficients of `|x|` is
`2/(π(2⌊n/2⌋ + 1))`. -/
theorem hasSum_abs_chebyshevCoeff_abs_tail (n : ℕ) :
    HasSum (fun k ↦ |chebyshevCoeff (fun x : ℝ ↦ |x|) (k + (n + 1))|)
      (2 / (π * (2 * (n / 2 : ℕ) + 1))) := by
  have hs : Summable fun k ↦ ‖chebyshevCoeff (fun x : ℝ ↦ |x|) k‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_chebyshevCoeff_abs
  have h := (ContinuousOn.hasSum_sub_chebyshevProj (f := fun x : ℝ ↦ |x|)
    continuous_abs.continuousOn hs n (x := 0) ⟨by norm_num, by norm_num⟩).neg
  simp only [smul_eq_mul, abs_zero, zero_sub, neg_neg, chebyshevProj_abs_apply_zero] at h
  convert h using 2 with k
  rw [eval_zero_T_mul_chebyshevCoeff_abs (by omega), neg_neg]

/-- **The error of the Chebyshev projections of `|x|`**: on `[-1, 1]`,
`||x| - f_n(x)| ≤ 2/(π(2⌊n/2⌋ + 1))`. By `TauCeti.chebyshevProj_abs_apply_zero` the bound is
attained at `x = 0`. -/
theorem abs_sub_chebyshevProj_abs_le (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    |(|x|) - chebyshevProj (fun x : ℝ ↦ |x|) n x| ≤ 2 / (π * (2 * (n / 2 : ℕ) + 1)) := by
  have hs : Summable fun k ↦ ‖chebyshevCoeff (fun x : ℝ ↦ |x|) k‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_chebyshevCoeff_abs
  have h := ContinuousOn.norm_sub_chebyshevProj_le_tsum (f := fun x : ℝ ↦ |x|)
    continuous_abs.continuousOn hs n hx
  simpa only [Real.norm_eq_abs, (hasSum_abs_chebyshevCoeff_abs_tail n).tsum_eq] using h

/-! ## Best polynomial approximation of `|x|` -/

/-- The Chebyshev projections bound the best error: `Eₙ(|x|) ≤ 2/(π(2⌊n/2⌋ + 1))`. -/
theorem bestApproxError_abs_le (n : ℕ) :
    bestApproxError (-1) 1 n ((ContinuousMap.mk (fun x : ℝ ↦ |x|) continuous_abs).restrict
      (Set.Icc (-1) 1)) ≤ 2 / (π * (2 * (n / 2 : ℕ) + 1)) := by
  obtain ⟨p, hp, hproj⟩ := exists_polynomial_chebyshevProj (fun x : ℝ ↦ |x|) n
  refine (bestApproxError_le_norm_sub _ (natDegree_le_of_degree_le hp)).trans
    ((ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_)
  have h := abs_sub_chebyshevProj_abs_le n x.property
  rw [hproj] at h
  simpa using h

/-- **Rivlin's lower bound** `Eₙ(|x|) ≥ 1/(2π(2n - 1))` for the best uniform approximation of
`|x|` on `[-1, 1]` by polynomials of degree at most `n`. For `n = 0` the left side is negative. -/
theorem le_bestApproxError_abs (n : ℕ) :
    1 / (2 * π * (2 * (n : ℝ) - 1)) ≤
      bestApproxError (-1) 1 n ((ContinuousMap.mk (fun x : ℝ ↦ |x|) continuous_abs).restrict
        (Set.Icc (-1) 1)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine le_trans ?_ (bestApproxError_nonneg _)
    norm_num
    positivity
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 2 * (n : ℝ) - 1 := by linarith
  have h := abs_sub_valleePoussinMean_le (f := fun x : ℝ ↦ |x|) continuous_abs.continuousOn hn
    (x := 0) ⟨by norm_num, by norm_num⟩
  -- The function restricted in `abs_sub_valleePoussinMean_le` is the same continuous map.
  have hF : (⟨(Set.Icc (-1 : ℝ) 1).domRestrict fun x ↦ |x|,
      continuous_abs.continuousOn.domRestrict⟩ : C(Set.Icc (-1 : ℝ) 1, ℝ)) =
      (ContinuousMap.mk (fun x : ℝ ↦ |x|) continuous_abs).restrict (Set.Icc (-1) 1) :=
    ContinuousMap.ext fun _ ↦ by simp
  rw [hF] at h
  -- At `0` the mean averages the values `f_k(0)`, `n ≤ k < 2n`, each at least `2/(π(2n - 1))`.
  have hk (k : ℕ) (hk : k ∈ Ico n (2 * n)) :
      2 / (π * (2 * (n : ℝ) - 1)) ≤ chebyshevProj (fun x : ℝ ↦ |x|) k 0 := by
    rw [chebyshevProj_abs_apply_zero]
    have : (2 * (k / 2 : ℕ) + 1 : ℝ) ≤ 2 * n - 1 := by
      have : 2 * (k / 2) + 2 ≤ 2 * n := by have := (mem_Ico.1 hk).2; omega
      have : (2 * (k / 2 : ℕ) + 2 : ℝ) ≤ 2 * n := by exact_mod_cast this
      linarith
    gcongr
  have hmean : 2 / (π * (2 * (n : ℝ) - 1)) ≤ valleePoussinMean (fun x : ℝ ↦ |x|) n 0 := by
    rw [valleePoussinMean_def, smul_eq_mul, le_inv_mul_iff₀ (by positivity)]
    calc (n : ℝ) * (2 / (π * (2 * n - 1)))
        = ∑ _k ∈ Ico n (2 * n), 2 / (π * (2 * (n : ℝ) - 1)) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul, show 2 * n - n = n by omega]
      _ ≤ _ := sum_le_sum hk
  have hpos : 0 ≤ valleePoussinMean (fun x : ℝ ↦ |x|) n 0 := le_trans (by positivity) hmean
  rw [abs_zero, zero_sub, abs_neg, abs_of_nonneg hpos] at h
  calc 1 / (2 * π * (2 * (n : ℝ) - 1)) = 2 / (π * (2 * n - 1)) / 4 := by field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ four_pos]; linarith

/-- **The order `1/n` of `Eₙ(|x|)`**, lower half: `n Eₙ(|x|) ≥ 1/(4π)` for `n ≥ 1`. -/
theorem one_div_four_mul_pi_le_mul_bestApproxError_abs {n : ℕ} (hn : n ≠ 0) :
    1 / (4 * π) ≤ n * bestApproxError (-1) 1 n
      ((ContinuousMap.mk (fun x : ℝ ↦ |x|) continuous_abs).restrict (Set.Icc (-1) 1)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hd : 0 < 2 * (n : ℝ) - 1 := by linarith
  calc 1 / (4 * π) ≤ n * (1 / (2 * π * (2 * n - 1))) := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pi_pos]
    _ ≤ _ := by gcongr; exact le_bestApproxError_abs n

/-- **The order `1/n` of `Eₙ(|x|)`**, upper half: `n Eₙ(|x|) ≤ 2/π`. -/
theorem mul_bestApproxError_abs_le_two_div_pi (n : ℕ) :
    n * bestApproxError (-1) 1 n
      ((ContinuousMap.mk (fun x : ℝ ↦ |x|) continuous_abs).restrict (Set.Icc (-1) 1)) ≤ 2 / π := by
  have hn : (n : ℝ) ≤ 2 * (n / 2 : ℕ) + 1 := by
    have : n ≤ 2 * (n / 2) + 1 := by omega
    exact_mod_cast this
  calc _ ≤ n * (2 / (π * (2 * (n / 2 : ℕ) + 1))) := by gcongr; exact bestApproxError_abs_le n
    _ ≤ 2 / π := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) pi_pos]
      nlinarith [pi_pos]

end TauCeti
