/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.ValleePoussin
import TauCeti.Analysis.SpecialFunctions.Integrals.AbsSin.Basic

/-!
# Chebyshev coefficients of `|x|` and a lower bound for its best approximation

The Chebyshev coefficients of `|x|` are `a₀ = 2/π`, `a_{2i} = (-1)^(i+1) 4/(π(4i² - 1))` for
`i ≥ 1`, and `a_{2i+1} = 0`. At `x = 0` the Chebyshev projections telescope:
`s_n(0) = 2/(π(2⌊n/2⌋ + 1))`. Averaging these values over `n ≤ k ≤ 2n - 1` and comparing with
the near-best property of the de la Vallée Poussin mean gives the lower bound
`Eₙ(|x|) ≥ 1/(2π(2n - 1))` for the error of best uniform approximation of `|x|` on `[-1, 1]` by
polynomials of degree at most `n`. At `n = 0` this bound is negative and holds trivially.

## Main results

* `TauCeti.chebyshevCoeff_abs_zero`, `TauCeti.chebyshevCoeff_abs_two_mul`,
  `TauCeti.chebyshevCoeff_abs_two_mul_add_one`: the Chebyshev coefficients of `|x|`.
* `TauCeti.chebyshevProj_abs_apply_zero`: the value `2/(π(2⌊n/2⌋ + 1))` of the Chebyshev projection
  of degree `n` of `|x|` at `x = 0`.
* `TauCeti.le_bestApproxError_abs`: `1/(2π(2n - 1)) ≤ Eₙ(|x|)` on `[-1, 1]`.

## References

* T. J. Rivlin, *Chebyshev Polynomials*, 2nd ed., Wiley, 1990, §3.4, Exercises 3.4.10 and
  3.4.11, p. 180.
-/

public section

noncomputable section

open Finset Polynomial Real

namespace TauCeti

/-- The constant Chebyshev coefficient of `|x|` is `a₀ = 2/π`. -/
theorem chebyshevCoeff_abs_zero : chebyshevCoeff (fun y : ℝ ↦ |y|) 0 = 2 / π := by
  rw [chebyshevCoeff_zero, integral_abs_cos, smul_eq_mul, inv_mul_eq_div]

/-- The even Chebyshev coefficients of `|x|` of positive degree are
`a_{2i} = (-1)^(i+1) 4/(π(4i² - 1))`. -/
theorem chebyshevCoeff_abs_two_mul {i : ℕ} (hi : i ≠ 0) :
    chebyshevCoeff (fun y : ℝ ↦ |y|) (2 * i) = 4 * (-1) ^ (i + 1) / (π * (4 * i ^ 2 - 1)) := by
  simp only [chebyshevCoeff_of_ne_zero _ (mul_ne_zero two_ne_zero hi), smul_eq_mul,
    Nat.cast_mul, Nat.cast_ofNat, integral_cos_two_mul_mul_abs_cos]
  field_simp
  ring

/-- The odd Chebyshev coefficients of the even function `|x|` vanish. -/
theorem chebyshevCoeff_abs_two_mul_add_one (i : ℕ) :
    chebyshevCoeff (fun y : ℝ ↦ |y|) (2 * i + 1) = 0 := by
  simp only [chebyshevCoeff_of_ne_zero _ (by omega : 2 * i + 1 ≠ 0), smul_eq_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, integral_cos_two_mul_add_one_mul_abs_cos,
    mul_zero]

/-- The Chebyshev projections of `|x|` of degrees `2m` and `2m + 1` both take the value
`2/(π(2m + 1))` at `0`. -/
private theorem chebyshevProj_abs_apply_zero_aux (m : ℕ) :
    chebyshevProj (fun y : ℝ ↦ |y|) (2 * m) 0 = 2 / (π * (2 * m + 1)) ∧
      chebyshevProj (fun y : ℝ ↦ |y|) (2 * m + 1) 0 = 2 / (π * (2 * m + 1)) := by
  have hodd (m : ℕ) : chebyshevProj (fun y : ℝ ↦ |y|) (2 * m + 1) 0 =
      chebyshevProj (fun y : ℝ ↦ |y|) (2 * m) 0 := by
    rw [chebyshevProj_succ, chebyshevCoeff_abs_two_mul_add_one, smul_zero, add_zero]
  induction m with
  | zero =>
    rw [hodd]
    simp [chebyshevCoeff_abs_zero]
  | succ m ih =>
    -- The new term `T_{2m+2}(0) a_{2m+2}` has the sign `(-1)^(m+1) (-1)^(m+2) = -1`.
    have hterm : (Chebyshev.T ℝ (2 * (m + 1) : ℕ)).eval 0 *
        chebyshevCoeff (fun y : ℝ ↦ |y|) (2 * (m + 1)) =
          -(4 / (π * ((2 * m + 1) * (2 * m + 3)))) := by
      have hsign : (-1 : ℝ) ^ (m + 1) * (-1) ^ (m + 2) = -1 := by
        rw [← pow_add]
        exact Odd.neg_one_pow ⟨m + 1, by ring⟩
      rw [chebyshevCoeff_abs_two_mul (by omega)]
      simp only [Nat.cast_mul, Nat.cast_two]
      rw [Chebyshev.T_eval_two_mul_zero, Int.cast_negOnePow_natCast]
      push_cast
      linear_combination 4 / (π * ((2 * m + 1) * (2 * m + 3))) * hsign
    have heven : chebyshevProj (fun y : ℝ ↦ |y|) (2 * (m + 1)) 0 = 2 / (π * (2 * (m + 1) + 1)) := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, chebyshevProj_succ, ih.2,
        show 2 * m + 1 + 1 = 2 * (m + 1) by ring, smul_eq_mul, hterm]
      field_simp
      ring
    exact ⟨by exact_mod_cast heven, by rw [hodd]; exact_mod_cast heven⟩

/-- The Chebyshev projection of degree `n` of `|x|` takes the value `2/(π(2⌊n/2⌋ + 1))` at
`x = 0`. -/
theorem chebyshevProj_abs_apply_zero (n : ℕ) :
    chebyshevProj (fun y : ℝ ↦ |y|) n 0 = 2 / (π * (2 * ((n / 2 : ℕ) : ℝ) + 1)) := by
  obtain ⟨m, rfl | rfl⟩ := n.even_or_odd'
  · rw [show 2 * m / 2 = m by omega]
    exact (chebyshevProj_abs_apply_zero_aux m).1
  · rw [show (2 * m + 1) / 2 = m by omega]
    exact (chebyshevProj_abs_apply_zero_aux m).2

/-- The error of best uniform approximation of `|x|` on `[-1, 1]` by polynomials of degree at
most `n` is at least `1/(2π(2n - 1))`. For `n = 0` the left side is negative. -/
theorem le_bestApproxError_abs (n : ℕ) :
    1 / (2 * π * (2 * (n : ℝ) - 1)) ≤
      bestApproxError (-1) 1 n ((ContinuousMap.mk (fun y : ℝ ↦ |y|) continuous_abs).restrict
        (Set.Icc (-1) 1)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · refine (one_div_nonpos.mpr ?_).trans (bestApproxError_nonneg _)
    norm_num
    positivity
  have h := abs_sub_valleePoussinMean_le continuous_abs.continuousOn hn
    (x := 0) ⟨by norm_num, by norm_num⟩
  -- Each projection value `2/(π(2⌊k/2⌋ + 1))` with `k ≤ 2n - 1` is at least `2/(π(2n - 1))`.
  have hk (k : ℕ) (hkn : k ∈ Ico n (2 * n)) :
      2 / (π * (2 * (n : ℝ) - 1)) ≤ chebyshevProj (fun y : ℝ ↦ |y|) k 0 := by
    have hk2 : 2 * (k / 2) + 2 ≤ 2 * n := by have := (mem_Ico.mp hkn).2; omega
    have hk2' : 2 * ((k / 2 : ℕ) : ℝ) + 2 ≤ 2 * n := by exact_mod_cast hk2
    rw [chebyshevProj_abs_apply_zero]
    gcongr
    linarith
  have hmean : 2 / (π * (2 * (n : ℝ) - 1)) ≤ valleePoussinMean (fun y : ℝ ↦ |y|) n 0 := by
    have hsum := card_nsmul_le_sum _ _ _ hk
    rw [Nat.card_Ico, show 2 * n - n = n by omega, nsmul_eq_mul] at hsum
    rw [valleePoussinMean_def, smul_eq_mul, le_inv_mul_iff₀ (by exact_mod_cast hn)]
    exact hsum
  rw [abs_zero, zero_sub, abs_neg] at h
  calc 1 / (2 * π * (2 * (n : ℝ) - 1)) = 2 / (π * (2 * n - 1)) / 4 := by
        field_simp
        ring
    _ ≤ _ := by
      -- `ContinuousMap.restrict` and `Set.domRestrict` give the same function.
      have hE : (ContinuousMap.mk (fun y : ℝ ↦ |y|) continuous_abs).restrict (Set.Icc (-1) 1) =
          ⟨(Set.Icc (-1 : ℝ) 1).domRestrict (fun y : ℝ ↦ |y|),
            continuous_abs.continuousOn.domRestrict⟩ :=
        ContinuousMap.ext fun _ ↦ rfl
      rw [hE]
      linarith [(hmean.trans (le_abs_self _)).trans h]

end TauCeti
