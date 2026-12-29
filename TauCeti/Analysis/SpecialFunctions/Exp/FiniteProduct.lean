/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Factorial bounds and an exponential factorization for products of powers

A product of nonnegative powers is bounded by a product of factorials times the exponential
of the sum of the bases. In the square-root estimate, a small increase in the scale of the
bases converts the Euclidean radius bound into a growth bound with rate `L`.

For a sample of size `N` with letter counts `c`, the probability of its type class under a
law `m` involves the product `∏ a, m a ^ c a`. When each observed letter has positive mass,
factoring out the product at the empirical frequencies isolates the exponential decay due to
the relative entropy of the empirical law with respect to `m`.

## Main results

* `Finset.prod_pow_le_prod_factorial_mul_exp_sum_div`: `∏ xᵢ ^ nᵢ ≤ (∏ nᵢ! tⁿⁱ) exp (∑ xᵢ / t)`.
* `Finset.sqrt_prod_pow_le_exp_of_sum_le`: the square-root form with growth rate `L`.
* `Finset.prod_pow_eq_mul_exp`: for `N ≠ 0` and `m a > 0` for `a ∈ s` with `c a ≠ 0`, the product
  `∏ a ∈ s, m a ^ c a` equals `∏ a ∈ s, (c a / N) ^ c a` times `exp (-N D)`, where
  `D = ∑ a ∈ s, (c a / N) * log ((c a / N) / m a)`.
* `Finset.norm_prod_pow_le_prod_factorial_mul_exp_sum_sq`: for real bases of either sign,
  `‖∏ xᵢ ^ nᵢ‖ ≤ (∏ nᵢ! e) exp (∑ xᵢ²)`.
* `Finset.abs_mul_le_exp_sum_sq`: for two of the bases the constant is `1`,
  `|xᵢ xⱼ| ≤ exp (∑ xₖ²)`.

## Provenance

The two bounds `Finset.prod_pow_le_prod_factorial_mul_exp_sum_div` and
`Finset.sqrt_prod_pow_le_exp_of_sum_le` come from the following sources.

* The scalar estimate in `sqrt_prod_pow_le_exp` in
  [`JetConjugatesAndBounds.lean` of lsernau/grh-lean][short-proof].
* The approach of @sqrt-of-2,
  [Tau Ceti PR #49967](https://github.com/TauCetiProject/TauCeti/pull/49967).

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Kernels/JetConjugatesAndBounds.lean
-/

public section

namespace Finset

open Real

/-- Bound a product of powers by the corresponding factorial product and the exponential
of the sum of the bases. The scale `t` lets the same bound trade the factorial prefactor
against the exponential rate. -/
theorem prod_pow_le_prod_factorial_mul_exp_sum_div {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (n : ι → ℕ) {t : ℝ} (ht : 0 < t) (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∏ i ∈ s, x i ^ n i) ≤ (∏ i ∈ s, ((n i).factorial : ℝ) * t ^ n i) *
      exp ((∑ i ∈ s, x i) / t) := by
  rw [div_eq_mul_inv, sum_mul, exp_sum, ← prod_mul_distrib]
  simp only [← div_eq_mul_inv]
  refine prod_le_prod₀ (fun i hi ↦ pow_nonneg (hx i hi) _) fun i hi ↦ ?_
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < (n i).factorial)).mp
    (pow_div_factorial_le_exp _ (div_nonneg (hx i hi) ht.le) (n i))
  rw [div_pow] at h
  calc
    x i ^ n i ≤ (exp (x i / t) * (n i).factorial) * t ^ n i :=
      (div_le_iff₀ (pow_pos ht _)).mp h
    _ = ((n i).factorial : ℝ) * t ^ n i * exp (x i / t) := by ring

/-- If the sum of the nonnegative bases is at most `T * (2 * L + 2) * R`, the square
root of their product of powers is bounded by an exponential of rate `L` in `R`.
The constant retains each individual exponent and its factorial, with `T = exp u`. -/
theorem sqrt_prod_pow_le_exp_of_sum_le {ι : Type*} (s : Finset ι)
    (x : ι → ℝ) (n : ι → ℕ) {u L R : ℝ} (hL : 0 < L)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hs : ∑ i ∈ s, x i ≤ exp u * (2 * L + 2) * R) :
    √(∏ i ∈ s, x i ^ n i) ≤
      exp ((∑ i ∈ s, ((n i : ℝ) / L + log (n i).factorial + n i * u)) / 2 + L * R) := by
  have hR : 0 ≤ R := by
    have h := (sum_nonneg hx).trans hs
    exact nonneg_of_mul_nonneg_right h (by positivity)
  let t := exp (u + L⁻¹)
  have ht : 0 < t := exp_pos _
  have ht_eq : t = exp u * exp L⁻¹ := exp_add _ _
  have hlog : log t = u + L⁻¹ := log_exp _
  have hrate : (∑ i ∈ s, x i) / t ≤ 2 * (L * R) := by
    apply (div_le_iff₀ ht).mpr
    calc
      ∑ i ∈ s, x i ≤ exp u * (2 * L + 2) * R := hs
      _ = 2 * (L * R) * (exp u * (1 + L⁻¹)) := by field_simp
      _ ≤ 2 * (L * R) * t := by
        rw [ht_eq]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by simpa [add_comm] using add_one_le_exp L⁻¹) (exp_pos _).le)
          (by positivity)
  have hfactor (i : ι) : ((n i).factorial : ℝ) * t ^ n i =
      exp ((n i : ℝ) / L + log (n i).factorial + n i * u) := by
    calc
      _ = exp (log (n i).factorial) * exp ((n i : ℝ) * log t) := by
        rw [exp_log (by positivity : (0 : ℝ) < (n i).factorial), exp_natCast_mul, exp_log ht]
      _ = _ := by
        rw [← exp_add, hlog]
        congr 1
        ring
  calc
    _ ≤ √((∏ i ∈ s, ((n i).factorial : ℝ) * t ^ n i) * exp (2 * (L * R))) := by
      apply sqrt_le_sqrt
      exact (prod_pow_le_prod_factorial_mul_exp_sum_div s x n ht hx).trans
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hrate) (by positivity))
    _ = _ := by
      simp_rw [hfactor, ← exp_sum, ← exp_add, ← exp_half]
      congr 1
      ring

/-- A product of powers `∏ a ∈ s, m a ^ c a` with `m a > 0` wherever `c a ≠ 0` is
the same product for the frequencies `c a / N` times `exp (-N D)`, where `D` is the sum of
`(c a / N) * log ((c a / N) / m a)`. -/
theorem prod_pow_eq_mul_exp {α : Type*} (s : Finset α) (m : α → ℝ) (c : α → ℕ)
    {N : ℕ} (hN : N ≠ 0)
    (hm : ∀ a ∈ s, c a ≠ 0 → 0 < m a) :
    ∏ a ∈ s, m a ^ c a = (∏ a ∈ s, ((c a : ℝ) / N) ^ c a) *
      Real.exp (-(N * ∑ a ∈ s, (c a : ℝ) / N * Real.log ((c a : ℝ) / N / m a))) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  rw [mul_sum, ← sum_neg_distrib, Real.exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun a ha ↦ ?_
  rcases eq_or_ne (c a) 0 with hc | hc
  · simp [hc]
  have hr : 0 < (c a : ℝ) / N / m a := div_pos (div_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hc))
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero hN))) (hm a ha hc)
  rw [← mul_assoc, mul_div_cancel₀ _ hN']
  rw [Real.exp_neg, Real.exp_natCast_mul, Real.exp_log hr, ← inv_pow, ← mul_pow]
  congr 1
  have : (c a : ℝ) / N ≠ 0 := by positivity
  field_simp

/-- A product of real powers grows at most like the exponential of the sum of the squared bases:
`‖∏ xᵢ ^ nᵢ‖ ≤ (∏ nᵢ! e) exp (∑ xᵢ²)`, since `|t| ^ n ≤ n! exp |t| ≤ n! exp (1 + t²)`. -/
theorem norm_prod_pow_le_prod_factorial_mul_exp_sum_sq {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (n : ι → ℕ) :
    ‖∏ i ∈ s, x i ^ n i‖ ≤ (∏ i ∈ s, (n i).factorial * exp 1) * exp (∑ i ∈ s, x i ^ 2) := by
  rw [norm_prod, exp_sum, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
  have h := pow_div_factorial_le_exp _ (abs_nonneg (x i)) (n i)
  rw [div_le_iff₀ (by positivity)] at h
  rw [norm_pow, norm_eq_abs, mul_assoc, ← exp_add]
  refine h.trans ?_
  rw [mul_comm]
  gcongr
  nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i)]

/-- The product of two real numbers of a finite family, possibly the same one, is bounded by the
exponential of the sum of the squares of the family: `|xᵢ xⱼ| ≤ exp (∑ xₖ²)`. -/
theorem abs_mul_le_exp_sum_sq {ι : Type*} {s : Finset ι} (x : ι → ℝ) {i j : ι} (hi : i ∈ s)
    (hj : j ∈ s) : |x i * x j| ≤ exp (∑ k ∈ s, x k ^ 2) := by
  have h {k : ι} (hk : k ∈ s) : x k ^ 2 ≤ ∑ k ∈ s, x k ^ 2 :=
    single_le_sum (f := fun k ↦ x k ^ 2) (fun _ _ ↦ sq_nonneg _) hk
  refine le_trans ?_ ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  rw [abs_mul]
  nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j), h hi, h hj]

end Finset
