/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import TauCeti.NumberTheory.Bernoulli.Values

/-!
# The size of the even Bernoulli numbers and the divergence of the Bernoulli series

The Bernoulli numbers are Mathlib's `bernoulli`, with `B₁ = -1/2`. For `k ≥ 1`,

`ζ(2k) = |B_{2k}| * (2π) ^ (2k) / (2 * (2k)!)`, hence `2 * (2k)! / (2π) ^ (2k) ≤ |B_{2k}|`,

and for `‖z‖ ≥ 2π` the terms of the exponential generating series `∑ B_n z ^ n / n!` do not tend to
`0`, so the series is not summable. The statements include the circle `‖z‖ = 2π`.

## Main results

* `TauCeti.hasSum_one_div_nat_pow_abs_bernoulli`:
  `∑ 1 / n ^ (2k) = |B_{2k}| * (2π) ^ (2k) / (2 * (2k)!)` for `k ≠ 0`.
* `TauCeti.two_mul_factorial_div_le_abs_bernoulli`: `2 * (2k)! / (2π) ^ (2k) ≤ |B_{2k}|` for
  `k ≠ 0`.
* `TauCeti.two_le_norm_bernoulli_two_mul_mul_pow_div_factorial`: for `2π ≤ ‖z‖` and `k ≠ 0`,
  `2 ≤ ‖B_{2k} * z ^ (2k) / (2k)!‖`.
* `TauCeti.not_tendsto_bernoulli_mul_pow_div_factorial`,
  `TauCeti.not_summable_bernoulli_mul_pow_div_factorial`: for `2π ≤ ‖z‖`, the terms
  `B_n * z ^ n / n!` do not tend to `0`, and their series is not summable.

## References

* F. W. J. Olver et al. (eds.), *NIST Digital Library of Mathematical Functions*, §24.9,
  (24.9.8), for the lower bound of `|B_{2k}|`.
* Mathlib's `hasSum_zeta_nat` (`Mathlib.NumberTheory.ZetaValues`), Euler's evaluation of `ζ(2k)`,
  from which `TauCeti.hasSum_one_div_nat_pow_abs_bernoulli` is derived.
-/

public section

open Filter Topology
open scoped Nat Real

namespace TauCeti

/-- **Euler's formula for `ζ(2k)`, with the absolute value of the Bernoulli number.** For
`k ≠ 0`, `∑ 1 / n ^ (2k) = |B_{2k}| * (2π) ^ (2k) / (2 * (2k)!)`. -/
theorem hasSum_one_div_nat_pow_abs_bernoulli {k : ℕ} (hk : k ≠ 0) :
    HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 * k))
      (|(bernoulli (2 * k) : ℝ)| * (2 * π) ^ (2 * k) / (2 * (2 * k)!)) := by
  have hpos : (0 : ℝ) < (-1) ^ (k + 1) * bernoulli (2 * k) :=
    mod_cast neg_one_pow_mul_bernoulli_two_mul_pos hk
  have habs : |(bernoulli (2 * k) : ℝ)| = (-1) ^ (k + 1) * bernoulli (2 * k) := by
    rw [← abs_of_pos hpos, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h2 : (2 : ℝ) ^ (2 * k) = 2 * 2 ^ (2 * k - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  convert hasSum_zeta_nat hk using 1
  rw [habs, mul_pow, h2]
  field_simp

/-- **A lower bound for the even Bernoulli numbers.** For `k ≠ 0`,
`2 * (2k)! / (2π) ^ (2k) ≤ |B_{2k}|`. -/
theorem two_mul_factorial_div_le_abs_bernoulli {k : ℕ} (hk : k ≠ 0) :
    2 * (2 * k)! / (2 * π) ^ (2 * k) ≤ |(bernoulli (2 * k) : ℝ)| := by
  -- The series for `ζ(2k)` has nonnegative terms, and its term at `n = 1` is `1`.
  have h := le_hasSum (hasSum_one_div_nat_pow_abs_bernoulli hk) 1 fun _ _ ↦ by positivity
  rw [Nat.cast_one, one_pow, div_one, le_div_iff₀ (by positivity), one_mul] at h
  rwa [div_le_iff₀ (by positivity)]

variable {𝕜 : Type*} [NormedDivisionRing 𝕜] [NormedAlgebra ℝ 𝕜] {z : 𝕜}

/-- For `2π ≤ ‖z‖` and `k ≠ 0`, the term `B_{2k} * z ^ (2k) / (2k)!` of the Bernoulli series has
norm at least `2`. -/
theorem two_le_norm_bernoulli_two_mul_mul_pow_div_factorial (hz : 2 * π ≤ ‖z‖) {k : ℕ}
    (hk : k ≠ 0) :
    2 ≤ ‖(bernoulli (2 * k) : 𝕜) * z ^ (2 * k) / ((2 * k)! : 𝕜)‖ := by
  have hB : ‖(bernoulli (2 * k) : 𝕜)‖ = |(bernoulli (2 * k) : ℝ)| := by
    rw [← map_ratCast (algebraMap ℝ 𝕜), norm_algebraMap', Real.norm_eq_abs]
  have hfac : ‖((2 * k)! : 𝕜)‖ = (2 * k)! := by
    rw [← map_natCast (algebraMap ℝ 𝕜), norm_algebraMap', Real.norm_natCast]
  rw [norm_div, norm_mul, norm_pow, hB, hfac, le_div_iff₀ (by positivity)]
  calc 2 * ((2 * k)! : ℝ) = 2 * (2 * k)! / (2 * π) ^ (2 * k) * (2 * π) ^ (2 * k) := by
        field_simp
    _ ≤ |(bernoulli (2 * k) : ℝ)| * ‖z‖ ^ (2 * k) := by
        gcongr
        exact two_mul_factorial_div_le_abs_bernoulli hk

/-- **The terms of the Bernoulli series do not tend to `0` on and beyond `‖z‖ = 2π`.** -/
theorem not_tendsto_bernoulli_mul_pow_div_factorial (hz : 2 * π ≤ ‖z‖) :
    ¬Tendsto (fun n : ℕ ↦ (bernoulli n : 𝕜) * z ^ n / (n ! : 𝕜)) atTop (𝓝 0) := by
  intro h
  have hsub : Tendsto (fun k : ℕ ↦ 2 * (k + 1)) atTop atTop :=
    (strictMono_nat_of_lt_succ fun k ↦ by omega).tendsto_atTop
  have hnorm : Tendsto (fun k : ℕ ↦
      ‖(bernoulli (2 * (k + 1)) : 𝕜) * z ^ (2 * (k + 1)) / ((2 * (k + 1))! : 𝕜)‖)
      atTop (𝓝 0) := by
    simpa only [norm_zero, Function.comp_def] using (h.comp hsub).norm
  obtain ⟨k, hk⟩ := (hnorm.eventually_lt_const two_pos).exists
  exact hk.not_ge (two_le_norm_bernoulli_two_mul_mul_pow_div_factorial hz k.succ_ne_zero)

/-- **The Bernoulli series diverges on and beyond `‖z‖ = 2π`.** For `2π ≤ ‖z‖`, the series
`∑ B_n * z ^ n / n!` is not summable. -/
theorem not_summable_bernoulli_mul_pow_div_factorial (hz : 2 * π ≤ ‖z‖) :
    ¬Summable (fun n : ℕ ↦ (bernoulli n : 𝕜) * z ^ n / (n ! : 𝕜)) :=
  fun h ↦ not_tendsto_bernoulli_mul_pow_div_factorial hz h.tendsto_atTop_zero

/-! ### Examples -/

/-- `k = 1`: `|B₂| * (2π) ^ 2 / (2 * 2!) = π ^ 2 / 6 = ζ(2)`. -/
example : |(bernoulli (2 * 1) : ℝ)| * (2 * π) ^ (2 * 1) / (2 * (2 * 1)!) = π ^ 2 / 6 := by
  norm_num [bernoulli_two, Nat.factorial]
  ring

/-- The Bernoulli series is not summable at `z = 2πi`, a pole of `z / (exp z - 1)`. -/
example : ¬Summable (fun n : ℕ ↦ (bernoulli n : ℂ) * (2 * π * Complex.I) ^ n / (n ! : ℂ)) :=
  not_summable_bernoulli_mul_pow_div_factorial (by simp [abs_of_pos Real.pi_pos])

end TauCeti
