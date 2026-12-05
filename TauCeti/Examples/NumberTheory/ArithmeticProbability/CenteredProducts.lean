/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.Moments

/-!
# Examples of mixed moments of centered divisibility indicators

All examples use the uniform probability measure on `{1, …, N}` and the centered divisibility
indicators `f_p(n) = 1_{p ∣ n} - 1 / p`.

* With all exponents zero the mixed moment is `1`. For `P = {2}` with exponent `2` the remainder
  bound vanishes, so `f_2 ^ 2` averages to exactly `ν_2(2) = 1 / 4` for every `N`, odd or even.
* For `N = 5`, `P = {2, 3}` and both exponents `1`, the mixed moment is `-1 / 15`, while the model
  value `ν_2(1) ν_3(1)` is `0`.
* Over the complete period `N = 3`, `f_3 ^ 3` averages to `ν_3(3) = 2 / 27`, so odd centered
  moments need not vanish.
* For `P = {3}`, `a 3 = -1`, `k = 3` and the complete period `N = 3`, the third moment of
  `-1_{3 ∣ n}` about its model mean `-1 / 3` is `-2 / 27`; taking absolute weights in the model
  would give `2 / 27`.
-/

open MeasureTheory Finset TauCeti.Probability ArithmeticFunction

-- With all exponents zero the mixed moment is `1`, for every `P` and every `N`.
example (m : ℕ) (P : Finset ℕ) :
    ∫ n, ∏ p ∈ P, ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ (fun _ => 0 : ℕ → ℕ) p
      ∂(empiricalMeasure (· + 1) m : Measure ℕ) = 1 := by
  rw [integral_empiricalMeasure_add_one_prod_centered_dvd_pow, ← sum_erase_add _ _
    (empty_mem_powerset P)]
  rw [sum_eq_zero fun D hD => ?_]
  · have hm : (m + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero m
    simp [hm]
  · obtain ⟨p, hp⟩ := ne_empty_iff_nonempty.1 (ne_of_mem_erase hD)
    rw [prod_eq_zero hp (by simp), zero_mul, zero_mul]

-- The centered square of the indicator of `2` averages to exactly `1 / 4` for every `N`: the
-- remainder bound `(|1 / 4 - 1 / 4| + 1 / 4) - 1 / 4` vanishes.
example (m : ℕ) :
    ∫ n, ∏ p ∈ ({2} : Finset ℕ), ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ (fun _ => 2 : ℕ → ℕ) p
      ∂(empiricalMeasure (· + 1) m : Measure ℕ) = 1 / 4 := by
  have h := abs_integral_empiricalMeasure_add_one_prod_centered_dvd_pow_sub_prod_le_prod_sub_prod
    (P := {2}) (by simp) m (fun _ => 2)
  norm_num at h ⊢
  linarith

-- For `N = 5` the centered indicators of `2` and `3` have mixed moment `-1 / 15`, not `0`.
example :
    ∫ n, ∏ p ∈ ({2, 3} : Finset ℕ), ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ (fun _ => 1 : ℕ → ℕ) p
      ∂(empiricalMeasure (· + 1) 4 : Measure ℕ) = -1 / 15 := by
  rw [integral_empiricalMeasure_add_one_prod_centered_dvd_pow,
    show ({2, 3} : Finset ℕ).powerset = {∅, {2}, {3}, {2, 3}} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton,
    show ({2, 3} : Finset ℕ) \ {2} = {3} by decide, show ({2, 3} : Finset ℕ) \ {3} = {2} by decide]
  norm_num [lcm_eq_nat_lcm]

-- Over the complete period `N = 3`, `f_3 ^ 3` averages to `ν_3(3) = 2 / 27`.
example :
    ∫ n, ∏ p ∈ ({3} : Finset ℕ), ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ (fun _ => 3 : ℕ → ℕ) p
      ∂(empiricalMeasure (· + 1) 2 : Measure ℕ) = 2 / 27 := by
  rw [integral_empiricalMeasure_add_one_prod_centered_dvd_pow_of_dvd (by simp) (by simp)]
  norm_num

-- For `P = {3}`, `a 3 = -1` and the complete period `N = 3`, the third moment about the model mean
-- `-1 / 3` is the signed model moment `(-1) ^ 3 ν_3(3) = -2 / 27`.
example :
    ∫ n, (primeDivisibilitySum {3} (fun _ => (-1 : ℝ)) n - ∑ p ∈ ({3} : Finset ℕ), -1 / (p : ℝ))
      ^ 3 ∂(empiricalMeasure (· + 1) 2 : Measure ℕ) = -2 / 27 := by
  rw [integral_primeDivisibilitySum_sub_pow_empiricalMeasure_add_one_of_dvd (by simp) (by simp),
    show Fintype.piFinset (fun _ : Fin 3 => ({3} : Finset ℕ)) = {fun _ => 3} from
      Fintype.piFinset_singleton _]
  simp [image_const univ_nonempty]
  norm_num
