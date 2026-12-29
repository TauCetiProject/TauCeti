/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
public import TauCeti.Analysis.SpecialFunctions.MultiplicativeTheta
import Mathlib.Combinatorics.Enumerative.Pentagonal.EulerFunction
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.Analysis.Normed.Field.Basic
import TauCeti.Data.Int.MulPred

/-!
# The quintuple product identity

For `‖q‖ < 1` and `z ≠ 0` in a complete normed field,
`∑_{n ∈ ℤ} (-1)ⁿ q^{n(3n - 1)/2} z^{3n} (1 + z qⁿ) =
  (q, -z, -q/z; q)_∞ (q z², q/z²; q²)_∞`.
The series converges absolutely, and locally uniformly in the pair `(q, z)`.

By Jacobi's triple product, the right side times `(q²; q²)_∞` is a product of two theta series,
`Θ_q(z) Θ_{q²}(-q z²)`, where `Θ_q(z) = ∑_{m ∈ ℤ} q^{m(m - 1)/2} z^m` is `TauCeti.multTheta`.
Expand it as a double series and collect the coefficient of `z^N`. Completing the square, this
coefficient depends on `N` modulo `3`: for `N = 3k` and `N = 3k + 1` it is `(-1)^k` times a power
of `q` times Euler's pentagonal series in `q²`, whose sum is `(q²; q²)_∞`, and for `N = 3k + 2` it
is a multiple of `Θ_{q⁶}(-q⁶) = 0`. So the product of the two theta series is `(q²; q²)_∞` times a
sum of two theta series in `z³`, and `(q²; q²)_∞ ≠ 0` cancels. The argument does not divide by `2`,
so it holds in every characteristic.

## Main results

* `TauCeti.multTheta_mul_multTheta_eq_tprod_mul_add`: the theta-addition form
  `Θ_q(z) Θ_{q²}(-q z²) = (q²; q²)_∞ (Θ_{q³}(-q z³) + z Θ_{q³}(-q² z³))`.
* `TauCeti.hasSum_quintupleProduct`: the quintuple product identity.
* `TauCeti.summable_norm_quintupleProduct`, `TauCeti.hasSumLocallyUniformlyOn_quintupleProduct`:
  the series converges absolutely, and locally uniformly on `{(q, z) | ‖q‖ < 1, z ≠ 0}`.

## References

* G. Gasper, *Lecture notes for an introductory minicourse on q-series*, 1995, (2.2.10).
* G. Gasper and M. Rahman, *Basic Hypergeometric Series*, 2nd ed., Exercise 5.6.
-/

public section

open Set Topology

namespace TauCeti

variable {𝕜 : Type*} [NormedField 𝕜]

/-! ### The series as a sum of two theta series -/

/-- The first half of the quintuple product series is the theta series of `Θ_{q³}(-q z³)`. -/
private theorem theta_term_one (q z : 𝕜) (n : ℤ) :
    (q ^ 3) ^ (n * (n - 1) / 2) * (-(q * z ^ 3)) ^ n =
      (-1) ^ n * (q ^ (3 * (n * (n - 1) / 2)) * q ^ n) * z ^ (3 * n) := by
  rw [neg_eq_neg_one_mul, mul_zpow, mul_zpow, zpow_mul, zpow_mul z]
  norm_cast
  ring

/-- The second half of the quintuple product series is the theta series of `Θ_{q³}(-q² z³)`. -/
private theorem theta_term_two (q z : 𝕜) (n : ℤ) :
    (q ^ 3) ^ (n * (n - 1) / 2) * (-(q ^ 2 * z ^ 3)) ^ n =
      (-1) ^ n * (q ^ (3 * (n * (n - 1) / 2)) * q ^ n * q ^ n) * z ^ (3 * n) := by
  rw [neg_eq_neg_one_mul, mul_zpow, mul_zpow, zpow_mul, zpow_mul z, sq, mul_zpow]
  norm_cast
  ring

/-- The terms of the quintuple product series split into two theta terms. -/
private theorem quintupleProduct_term_eq {q : 𝕜} (hq₀ : q ≠ 0) (z : 𝕜) (n : ℤ) :
    (-1) ^ n * q ^ (n * (3 * n - 1) / 2) * z ^ (3 * n) * (1 + z * q ^ n) =
      (q ^ 3) ^ (n * (n - 1) / 2) * (-(q * z ^ 3)) ^ n +
        z * ((q ^ 3) ^ (n * (n - 1) / 2) * (-(q ^ 2 * z ^ 3)) ^ n) := by
  have h : n * (3 * n - 1) / 2 = 3 * (n * (n - 1) / 2) + n := by
    rw [← natCast_pentagonal]
    refine mul_left_cancel₀ two_ne_zero ?_
    linear_combination two_mul_natCast_pentagonal n - 3 * Int.two_mul_mul_sub_one_ediv_two n
  rw [theta_term_one, theta_term_two, h, zpow_add₀ hq₀]
  ring

/-- At `q = 0` only the term `n = 0` of the quintuple product series survives. -/
private theorem quintupleProduct_term_zero (z : 𝕜) {n : ℤ} (hn : n ≠ 0) :
    (-1) ^ n * (0 : 𝕜) ^ (n * (3 * n - 1) / 2) * z ^ (3 * n) * (1 + z * 0 ^ n) = 0 := by
  have h : n * (3 * n - 1) / 2 ≠ 0 := by
    rw [← natCast_pentagonal, Nat.cast_ne_zero]
    exact fun h0 ↦ hn (pentagonal_injective (by simpa [pentagonal_def 0] using h0))
  simp [zero_zpow _ h]

/-- For `‖q‖ < 1` and `z ≠ 0` the quintuple product series converges absolutely. -/
theorem summable_norm_quintupleProduct {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    Summable fun n : ℤ ↦
      ‖(-1) ^ n * q ^ (n * (3 * n - 1) / 2) * z ^ (3 * n) * (1 + z * q ^ n)‖ := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    rw [quintupleProduct_term_zero z (by simpa using hn), norm_zero]
  have hq3 := norm_pow_lt_one hq three_ne_zero
  have h₁ := summable_norm_multTheta (z := -(q * z ^ 3)) hq3 (by simp [hq₀, hz])
  have h₂ := summable_norm_multTheta (z := -(q ^ 2 * z ^ 3)) hq3 (by simp [hq₀, hz])
  refine (h₁.add (h₂.mul_left ‖z‖)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  rw [quintupleProduct_term_eq hq₀, ← norm_mul z]
  exact norm_add_le _ _

/-- The terms of the quintuple product series over an annulus in `z` and a disc in `q` are bounded
by the terms at real radii. -/
private theorem norm_quintupleProduct_term_le {q z : 𝕜} {ρ r R : ℝ} (hρ : 0 < ρ) (hqρ : ‖q‖ ≤ ρ)
    (hr : 0 < r) (hrz : r ≤ ‖z‖) (hzR : ‖z‖ ≤ R) (n : ℤ) :
    ‖(-1) ^ n * q ^ (n * (3 * n - 1) / 2) * z ^ (3 * n) * (1 + z * q ^ n)‖ ≤
      ‖(-1) ^ n * ρ ^ (n * (3 * n - 1) / 2) * r ^ (3 * n) * (1 + r * ρ ^ n)‖ +
        ‖(-1) ^ n * ρ ^ (n * (3 * n - 1) / 2) * R ^ (3 * n) * (1 + R * ρ ^ n)‖ := by
  have hR : 0 < R := hr.trans_le (hrz.trans hzR)
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [zpow_zero, mul_zero, zero_mul, Int.zero_ediv, mul_one, one_mul]
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have := norm_add_le 1 z
    rw [norm_one] at this
    linarith
  rcases eq_or_ne q 0 with rfl | hq₀
  · rw [quintupleProduct_term_zero z hn, norm_zero]
    positivity
  -- both exponents are pentagonal numbers, so the powers of `q` are monotone in `‖q‖`
  have he : 0 ≤ n * (3 * n - 1) / 2 := natCast_pentagonal n ▸ Int.natCast_nonneg _
  have he' : 0 ≤ n * (3 * n - 1) / 2 + n := by
    have h : (pentagonal (-n) : ℤ) = pentagonal n + n := mul_left_cancel₀ two_ne_zero <| by
      linear_combination two_mul_natCast_pentagonal_neg n - two_mul_natCast_pentagonal n
    exact natCast_pentagonal n ▸ h ▸ Int.natCast_nonneg _
  have hz (m : ℤ) : ‖z‖ ^ m ≤ r ^ m + R ^ m := by
    have h := norm_zpow_le_max_of_norm_le (z := ‖z‖) (z₁ := R) hr.ne'
      (by simpa [abs_of_pos hr] using hrz) (by simpa [abs_of_pos hR] using hzR) m
    simp only [norm_zpow, norm_norm, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hR.le] at h
    exact h.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  have hreal {x : ℝ} (hx : 0 < x) :
      ‖(-1) ^ n * ρ ^ (n * (3 * n - 1) / 2) * x ^ (3 * n) * (1 + x * ρ ^ n)‖ =
        ρ ^ (n * (3 * n - 1) / 2) * x ^ (3 * n) +
          ρ ^ (n * (3 * n - 1) / 2 + n) * x ^ (3 * n + 1) := by
    rw [mul_assoc, mul_assoc, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
      Real.norm_of_nonneg (by positivity), zpow_add₀ hρ.ne', zpow_add_one₀ hx.ne']
    ring
  rw [hreal hr, hreal hR]
  have hz₀ : ‖z‖ ≠ 0 := (hr.trans_le hrz).ne'
  calc _ ≤ ‖q‖ ^ (n * (3 * n - 1) / 2) * ‖z‖ ^ (3 * n) * (1 + ‖z‖ * ‖q‖ ^ n) := by
        simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
        gcongr
        exact (norm_add_le _ _).trans_eq (by simp)
    _ = ‖q‖ ^ (n * (3 * n - 1) / 2) * ‖z‖ ^ (3 * n) +
          ‖q‖ ^ (n * (3 * n - 1) / 2 + n) * ‖z‖ ^ (3 * n + 1) := by
        rw [zpow_add₀ (norm_ne_zero_iff.mpr hq₀), zpow_add_one₀ hz₀]
        ring
    _ ≤ ρ ^ (n * (3 * n - 1) / 2) * (r ^ (3 * n) + R ^ (3 * n)) +
          ρ ^ (n * (3 * n - 1) / 2 + n) * (r ^ (3 * n + 1) + R ^ (3 * n + 1)) := by
        have h₁ := zpow_le_zpow_left₀ he (norm_nonneg q) hqρ
        have h₂ := zpow_le_zpow_left₀ he' (norm_nonneg q) hqρ
        gcongr
        exacts [hz _, hz _]
    _ = _ := by ring

/-! ### The theta-addition form -/

/-- A product of a term of `Θ_q(z)` and one of `Θ_{q²}(-q z²)` is a signed monomial. -/
private theorem theta_term_mul_theta_term {q z : 𝕜} (hq₀ : q ≠ 0) (hz : z ≠ 0) (m n : ℤ) :
    q ^ (m * (m - 1) / 2) * z ^ m * ((q ^ 2) ^ (n * (n - 1) / 2) * (-(q * z ^ 2)) ^ n) =
      (-1) ^ n * q ^ (m * (m - 1) / 2 + n ^ 2) * z ^ (m + 2 * n) := by
  have h : n ^ 2 = 2 * (n * (n - 1) / 2) + n := by
    linear_combination -Int.two_mul_mul_sub_one_ediv_two n
  rw [h, neg_eq_neg_one_mul, mul_zpow, mul_zpow, zpow_add₀ hq₀, zpow_add₀ hq₀, zpow_add₀ hz,
    zpow_mul q, zpow_mul z]
  norm_cast
  ring

/-- The coefficient of `z^N` in `Θ_q(z) Θ_{q²}(-q z²)` is `∑_{n ∈ ℤ} (-1)ⁿ q^{E(n)}`, where
`E(n) = (N - 2n)(N - 2n - 1)/2 + n²`. If the shift `n = j + a` turns `E(n)` into `e + 2 f(j)`, then
the coefficient is `(-1)^a q^e` times the series `∑_{j ∈ ℤ} (-1)ʲ (q²)^{f(j)}`. -/
private theorem hasSum_coeff {q z S : 𝕜} (hq₀ : q ≠ 0) (hz : z ≠ 0) {N a e : ℤ}
    {f : ℤ → ℤ} (hS : HasSum (fun j : ℤ ↦ (-1) ^ j * (q ^ 2) ^ f j) S)
    (he : ∀ j : ℤ, (N - 2 * (j + a)) * (N - 2 * (j + a) - 1) / 2 + (j + a) ^ 2 =
      e + 2 * f j) :
    HasSum (fun n : ℤ ↦ q ^ ((N - 2 * n) * (N - 2 * n - 1) / 2) * z ^ (N - 2 * n) *
      ((q ^ 2) ^ (n * (n - 1) / 2) * (-(q * z ^ 2)) ^ n)) ((-1) ^ a * q ^ e * z ^ N * S) := by
  rw [← (Equiv.addRight a).hasSum_iff]
  refine (hS.mul_left ((-1) ^ a * q ^ e * z ^ N)).congr_fun fun j ↦ ?_
  simp only [Function.comp_apply, Equiv.coe_addRight]
  rw [theta_term_mul_theta_term hq₀ hz, he, zpow_add₀ hq₀, zpow_mul q 2, sub_add_cancel,
    zpow_add₀ (neg_ne_zero.mpr one_ne_zero)]
  norm_cast
  ring

variable [CompleteSpace 𝕜]

/-- Euler's pentagonal number theorem as a series over `ℤ`, with integer exponents. -/
private theorem hasSum_zpow_pentagonal {t : 𝕜} (ht : ‖t‖ < 1) :
    HasSum (fun j : ℤ ↦ (-1) ^ j * t ^ (pentagonal j : ℤ)) (∏' n : ℕ, (1 - t ^ (n + 1))) := by
  simpa [eulerFunction_eq_tprod ht, -Int.coe_negOnePow, Int.cast_negOnePow] using
    hasSum_eulerFunction_pentagonal ht

/-- Euler's pentagonal number theorem, summed over `ℤ` in the opposite direction. -/
private theorem hasSum_zpow_pentagonal_neg {t : 𝕜} (ht : ‖t‖ < 1) :
    HasSum (fun j : ℤ ↦ (-1) ^ j * t ^ (pentagonal (-j) : ℤ)) (∏' n : ℕ, (1 - t ^ (n + 1))) :=
  ((Equiv.neg ℤ).hasSum_iff.mpr (hasSum_zpow_pentagonal ht)).congr_fun fun j ↦ by
    simp [zpow_neg, ← inv_zpow]

/-- The series `∑_{j ∈ ℤ} (-1)ʲ t^{3 j (j + 1) / 2}` vanishes. -/
private theorem hasSum_neg_one_zpow_mul_zpow_three_mul {t : 𝕜} (ht : ‖t‖ < 1) (ht₀ : t ≠ 0) :
    HasSum (fun j : ℤ ↦ (-1) ^ j * t ^ (3 * (j * (j - 1) / 2) + 3 * j)) 0 := by
  have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht₀
  have h := hasSum_multTheta (z := t ^ 3 * -1) (norm_pow_lt_one ht three_ne_zero) (by simpa)
  rw [multTheta_mul_left ht3 (by simp), multTheta_neg_one, mul_zero] at h
  refine h.congr_fun fun j ↦ ?_
  rw [zpow_add₀ ht₀, zpow_mul, zpow_mul, mul_zpow]
  norm_cast
  ring

/-- The Laurent coefficients of `Θ_q(z) Θ_{q²}(-q z²)`, grouped by the residue of the exponent
of `z` modulo `3`. -/
private theorem hasSum_multTheta_mul_multTheta {q z : 𝕜} (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (hz : z ≠ 0) :
    HasSum (fun k : ℤ ↦ (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) *
        ((q ^ 3) ^ (k * (k - 1) / 2) * (-(q * z ^ 3)) ^ k +
          z * ((q ^ 3) ^ (k * (k - 1) / 2) * (-(q ^ 2 * z ^ 3)) ^ k)))
      (multTheta q z * multTheta (q ^ 2) (-(q * z ^ 2))) := by
  have hq2 := norm_pow_lt_one hq two_ne_zero
  have hq2₀ : q ^ 2 ≠ 0 := pow_ne_zero 2 hq₀
  have hw : -(q * z ^ 2) ≠ 0 := by simp [hq₀, hz]
  -- the double series, indexed by the exponent `N` of `z` and the index `n` of the second factor
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun p := (p.1 - 2 * p.2, p.2)
      invFun p := (p.1 + 2 * p.2, p.2)
      left_inv p := by simp
      right_inv p := by simp }
  have H := e.hasSum_iff.mpr <| (hasSum_multTheta hq hz).mul (hasSum_multTheta hq2 hw)
    (summable_mul_of_summable_norm (summable_norm_multTheta hq hz) (summable_norm_multTheta hq2 hw))
  have H' := (Int.divModEquiv 3).symm.hasSum_iff.mpr
    (H.prod_fiberwise fun N ↦ (H.summable.prod_factor N).hasSum)
  refine (H'.prod_fiberwise fun k ↦ hasSum_fintype _).congr_fun fun k ↦ ?_
  have hT (m : ℤ) := Int.two_mul_mul_sub_one_ediv_two m
  have h₀ := hasSum_coeff (N := k * 3) (a := k) (e := 3 * (k * (k - 1) / 2) + k) hq₀ hz
    (hasSum_zpow_pentagonal_neg hq2) fun j ↦ mul_left_cancel₀ two_ne_zero <| by
      linear_combination hT (k * 3 - 2 * (j + k)) - 3 * hT k - 2 * two_mul_natCast_pentagonal_neg j
  have h₁ := hasSum_coeff (N := k * 3 + 1) (a := k) (e := 3 * (k * (k - 1) / 2) + k + k) hq₀ hz
    (hasSum_zpow_pentagonal hq2) fun j ↦ mul_left_cancel₀ two_ne_zero <| by
      linear_combination hT (k * 3 + 1 - 2 * (j + k)) - 3 * hT k - 2 * two_mul_natCast_pentagonal j
  have h₂ := hasSum_coeff (N := k * 3 + 2) (a := k + 1) (e := 3 * (k * (k - 1) / 2) + 3 * k + 1)
    hq₀ hz (hasSum_neg_one_zpow_mul_zpow_three_mul hq2 hq2₀) fun j ↦
      mul_left_cancel₀ two_ne_zero <| by
        linear_combination hT (k * 3 + 2 - 2 * (j + (k + 1))) - 3 * hT k - 6 * hT j
  simp only [Equiv.coe_fn_mk, Function.comp_apply, Int.divModEquiv_symm_apply, Nat.cast_ofNat,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, Nat.cast_one,
    add_zero, h₀.tsum_eq, h₁.tsum_eq, h₂.tsum_eq, mul_zero, e]
  rw [theta_term_one, theta_term_two, zpow_add₀ hq₀ (_ + k) k, zpow_add₀ hq₀ _ k,
    zpow_add₀ hz, zpow_one, mul_comm k 3]
  ring

/-- **The quintuple product identity**, as an addition formula for theta series: for `‖q‖ < 1` and
`z ≠ 0`, `Θ_q(z) Θ_{q²}(-q z²) = (q²; q²)_∞ (Θ_{q³}(-q z³) + z Θ_{q³}(-q² z³))`, where
`Θ_q(z) = ∑_{m ∈ ℤ} q^{m(m - 1)/2} z^m`. -/
theorem multTheta_mul_multTheta_eq_tprod_mul_add {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    multTheta q z * multTheta (q ^ 2) (-(q * z ^ 2)) =
      (∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1))) *
        (multTheta (q ^ 3) (-(q * z ^ 3)) + z * multTheta (q ^ 3) (-(q ^ 2 * z ^ 3))) := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · simp
  have hq3 := norm_pow_lt_one hq three_ne_zero
  exact (hasSum_multTheta_mul_multTheta hq hq₀ hz).unique <|
    ((hasSum_multTheta hq3 (by simp [hq₀, hz])).add
      ((hasSum_multTheta hq3 (by simp [hq₀, hz])).mul_left z)).mul_left _

/-! ### The product form -/

/-- **The quintuple product identity**: for `‖q‖ < 1` and `z ≠ 0`,
`∑_{n ∈ ℤ} (-1)ⁿ q^{n(3n - 1)/2} z^{3n} (1 + z qⁿ) = (q, -z, -q/z; q)_∞ (q z², q/z²; q²)_∞`. -/
theorem hasSum_quintupleProduct {q z : 𝕜} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * q ^ (n * (3 * n - 1) / 2) * z ^ (3 * n) * (1 + z * q ^ n))
      ((∏' j : ℕ, (1 - q ^ (j + 1)) * (1 + z * q ^ j) * (1 + q / z * q ^ j)) *
        ∏' j : ℕ, (1 - q * z ^ 2 * (q ^ 2) ^ j) * (1 - q / z ^ 2 * (q ^ 2) ^ j)) := by
  rcases eq_or_ne q 0 with rfl | hq₀
  · have h0 : ∏' j : ℕ, (1 - (0 : 𝕜) ^ (j + 1)) * (1 + z * 0 ^ j) * (1 + 0 / z * 0 ^ j) =
        1 + z := by
      rw [tprod_eq_mulSingle 0 fun j hj ↦ by simp [hj]]
      simp
    rw [h0]
    simpa using hasSum_single (0 : ℤ) fun n hn ↦ quintupleProduct_term_zero z hn
  have hq2 := norm_pow_lt_one hq two_ne_zero
  have hq3 := norm_pow_lt_one hq three_ne_zero
  have hw : -(q * z ^ 2) ≠ 0 := by simp [hq₀, hz]
  -- the triple product for each of the two theta factors
  have h₁ : multTheta q z =
      ∏' j : ℕ, (1 - q ^ (j + 1)) * (1 + z * q ^ j) * (1 + q / z * q ^ j) := by
    rw [multTheta_eq_qTheta_mul_tprod hq hz,
      ← (hasProd_qTheta_mul_tprod_one_sub_pow hq (-z)).tprod_eq]
    exact tprod_congr fun j ↦ by rw [inv_neg, div_eq_mul_inv]; ring
  have h₂ : multTheta (q ^ 2) (-(q * z ^ 2)) =
      (∏' j : ℕ, (1 - q * z ^ 2 * (q ^ 2) ^ j) * (1 - q / z ^ 2 * (q ^ 2) ^ j)) *
        ∏' n : ℕ, (1 - (q ^ 2) ^ (n + 1)) := by
    rw [multTheta_eq_qTheta_mul_tprod hq2 hw, neg_neg,
      ← (hasProd_qTheta_mul_tprod_one_sub_pow hq2 (q * z ^ 2)).tprod_eq,
      ← ((multipliable_one_sub_mul_pow hq2 _).mul (multipliable_one_sub_mul_pow hq2 _)).tprod_mul
        (by simpa using multipliable_one_sub_pow_mul hq2 1)]
    exact tprod_congr fun j ↦ by field_simp; ring
  have h := multTheta_mul_multTheta_eq_tprod_mul_add hq hz
  rw [h₁, h₂, ← mul_assoc, mul_comm] at h
  rw [mul_left_cancel₀ (tprod_one_sub_pow_ne_zero hq2) h]
  exact ((hasSum_multTheta hq3 (by simp [hq₀, hz])).add
    ((hasSum_multTheta hq3 (by simp [hq₀, hz])).mul_left z)).congr_fun
      (quintupleProduct_term_eq hq₀ z)

/-- The quintuple product series converges locally uniformly in the pair `(q, z)`, for `‖q‖ < 1`
and `z ≠ 0`. -/
theorem hasSumLocallyUniformlyOn_quintupleProduct :
    HasSumLocallyUniformlyOn (fun (n : ℤ) (p : 𝕜 × 𝕜) ↦
        (-1) ^ n * p.1 ^ (n * (3 * n - 1) / 2) * p.2 ^ (3 * n) * (1 + p.2 * p.1 ^ n))
      (fun p ↦ (∏' j : ℕ, (1 - p.1 ^ (j + 1)) * (1 + p.2 * p.1 ^ j) * (1 + p.1 / p.2 * p.1 ^ j)) *
        ∏' j : ℕ, (1 - p.1 * p.2 ^ 2 * (p.1 ^ 2) ^ j) * (1 - p.1 / p.2 ^ 2 * (p.1 ^ 2) ^ j))
      {p | ‖p.1‖ < 1 ∧ p.2 ≠ 0} := by
  refine hasSumLocallyUniformlyOn_of_of_forall_exists_nhds fun p hp ↦ ?_
  have hz : 0 < ‖p.2‖ := norm_pos_iff.mpr hp.2
  obtain ⟨ρ, hpρ, hρ₁⟩ := exists_between hp.1
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hpρ
  have hρ₁' : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ.le]
  -- near `p` the parameter `q` stays in a disc of radius `ρ < 1`, and `z` in an annulus
  obtain ⟨U, hU, hUb⟩ : ∃ U ∈ 𝓝 p, ∀ w ∈ U,
      ‖w.1‖ < ρ ∧ ‖p.2‖ / 2 < ‖w.2‖ ∧ ‖w.2‖ < ‖p.2‖ + 1 :=
    ⟨(norm ⁻¹' Iio ρ) ×ˢ (norm ⁻¹' Ioo (‖p.2‖ / 2) (‖p.2‖ + 1)),
      prod_mem_nhds ((isOpen_Iio.preimage continuous_norm).mem_nhds hpρ)
        ((isOpen_Ioo.preimage continuous_norm).mem_nhds
          ⟨half_lt_self hz, lt_add_of_pos_right _ zero_lt_one⟩), fun _ hw ↦ hw⟩
  refine ⟨U, nhdsWithin_le_nhds hU, HasSumUniformlyOn.congr_right
    (HasSumUniformlyOn.of_norm_le_summable
      ((summable_norm_quintupleProduct hρ₁' (half_pos hz).ne').add
        (summable_norm_quintupleProduct hρ₁' (by positivity : ‖p.2‖ + 1 ≠ 0)))
      fun n w hw ↦ ?_) fun w hw ↦ ?_⟩ <;> obtain ⟨hw₁, hw₂, hw₃⟩ := hUb w hw
  · exact norm_quintupleProduct_term_le hρ hw₁.le (half_pos hz) hw₂.le hw₃.le n
  · exact (hasSum_quintupleProduct (hw₁.trans hρ₁)
      (norm_pos_iff.mp ((half_pos hz).trans hw₂))).tsum_eq

end TauCeti
