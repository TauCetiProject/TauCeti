/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.KrikunFormula.CriticalSum

/-!
# Examples of critical partition functions of triangulations of a polygon

At the critical weight `r = 1 / (12√3)` per inner vertex, the partition function of the
triangulations of the `2`-gon is `9 / (4√3) ≈ 1.299`, and its first five terms are
`1 + 3r + 24r² + 256r³ + 3168r⁴ ≈ 1.245`. That of the `1`-gon is `(2 - √3) / 4 ≈ 0.0670`, and its
first five terms, from `n = 1` on, are `r + 4r² + 32r³ + 336r⁴ + 4096r⁵ ≈ 0.0638`.
-/

public section

open Real
open scoped Nat

namespace TauCeti.Examples.KrikunFormula

/-- The numbers of triangulations of the `2`-gon with `0, 1, 2, 3, 4` inner vertices. By convention
the single edge is the one with no inner vertex. -/
example : krikunNumber 0 2 = 1 ∧ krikunNumber 1 2 = 3 ∧ krikunNumber 2 2 = 24 ∧
    krikunNumber 3 2 = 256 ∧ krikunNumber 4 2 = 3168 := by
  norm_num [krikunNumber_def, Nat.choose, Nat.doubleFactorial, Nat.factorial]

/-- The numbers of triangulations of the `1`-gon with `1, 2, 3, 4, 5` inner vertices. -/
example : krikunNumber 1 1 = 1 ∧ krikunNumber 2 1 = 4 ∧ krikunNumber 3 1 = 32 ∧
    krikunNumber 4 1 = 336 ∧ krikunNumber 5 1 = 4096 := by
  norm_num [krikunNumber_def, Nat.choose, Nat.doubleFactorial, Nat.factorial]

/-- At `(n, p) = (0, 1)` the closed form is `1 / 2`, which is not a number of triangulations. -/
example : krikunNumber 0 1 = 1 / 2 := by
  norm_num [krikunNumber_def, Nat.choose, Nat.doubleFactorial]

/-- At `p = 2` the double factorial `(2p - 5)‼` is `0‼ = 1`. -/
example : (2 * 2 - 5)‼ = 1 := rfl

/-- The critical partition function of the `2`-gon is `9 / (4√3)`. -/
example : ∑' n : ℕ, krikunNumber n 2 * (12 * √3)⁻¹ ^ n = 9 / (4 * √3) := by
  rw [(hasSum_krikunNumber_mul_pow le_rfl).tsum_eq]
  norm_num [Nat.factorial]
  field_simp
  norm_num

/-- `9 / (4√3) ≈ 1.299`. -/
example : 9 / (4 * √3) ∈ Set.Ioo (1.299 : ℝ) 1.2991 := by
  have h1 : (1.73205 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √3 < 1.73206 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    linarith

/-- `(2 - √3) / 4 ≈ 0.0670`. -/
example : (2 - √3) / 4 ∈ Set.Ioo (0.0669 : ℝ) 0.067 := by
  have h1 : (1.732 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : √3 < 1.7321 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  constructor <;> linarith

/-- The first five terms sum to about `1.245` for the `2`-gon and, from `n = 1` on, to about
`0.0638` for the `1`-gon. Both are below the values `1.299` and `0.0670` of the full sums. -/
example :
    ∑ n ∈ Finset.range 5, krikunNumber n 2 * (12 * √3)⁻¹ ^ n ∈ Set.Ioo (1.245 : ℝ) 1.246 ∧
      ∑ n ∈ Finset.range 5, krikunNumber (n + 1) 1 * (12 * √3)⁻¹ ^ (n + 1) ∈
        Set.Ioo (0.0637 : ℝ) 0.0638 := by
  have h1 : (0.048112 : ℝ) < (12 * √3)⁻¹ := by
    have : √3 < 1.73206 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    rw [lt_inv_comm₀ (by norm_num) (by positivity)]
    linarith
  have h2 : (12 * √3)⁻¹ < 0.048113 := by
    have : (1.73205 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  generalize (12 * √3)⁻¹ = r at h1 h2
  have h0 : 0 < r := h1.trans' (by norm_num)
  have hlo (k : ℕ) (hk : k ≠ 0) : (0.048112 : ℝ) ^ k < r ^ k := by gcongr
  have hhi (k : ℕ) (hk : k ≠ 0) : r ^ k < (0.048113 : ℝ) ^ k := by gcongr
  norm_num [Finset.sum_range_succ, krikunNumber_def, Nat.choose, Nat.doubleFactorial,
    Nat.factorial]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    linarith [hlo 2 (by simp), hlo 3 (by simp), hlo 4 (by simp), hlo 5 (by simp),
      hhi 2 (by simp), hhi 3 (by simp), hhi 4 (by simp), hhi 5 (by simp)]

end TauCeti.Examples.KrikunFormula
