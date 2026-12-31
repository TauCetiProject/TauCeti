/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ArithmeticProbability.Divisibility
public import Mathlib.Algebra.GCDMonoid.FinsetLemmas

/-!
# Mixed moments of centered divisibility indicators

For `m : ℕ` put `N = m + 1` and let `μ_N = empiricalMeasure (· + 1) m` be the uniform probability
measure on `{1, …, N}`. For a modulus `p` write `u_p = 1 / p` and
`f_p(n) = 1_{p ∣ n} - u_p` for the centered divisibility indicator. This file computes the
*mixed moments* `∫ ∏ p ∈ P, f_p(n) ^ α p ∂μ_N` of a finite set `P` of moduli, with arbitrary
natural exponents `α`, and compares them with the independent Bernoulli model, in which the
events `p ∣ n` are independent of probability `u_p`. In that model the centered indicator `f_p`
has `e`-th moment

  `ν_p(e) = u_p (1 - u_p) ^ e + (1 - u_p) (-u_p) ^ e`,

so the model value of the mixed moment is `∏ p ∈ P, ν_p(α p)`.

Write `v_p = (-u_p) ^ α p` and `w_p = (1 - u_p) ^ α p - (-u_p) ^ α p`, so that
`f_p(n) ^ α p = v_p + w_p 1_{p ∣ n}` at every `n`.

* For every finite `P` the mixed moment is exactly
  `∑ D ⊆ P, (∏ p ∈ D, w_p) (∏ p ∈ P \ D, v_p) ⌊N / lcm D⌋ / N`
  (`integral_empiricalMeasure_add_one_prod_centered_dvd_pow`).
* For pairwise coprime `P`, for instance a set of primes, it differs from `∏ p ∈ P, ν_p(α p)` by
  at most `(∏ p ∈ P, (|w_p| + |v_p|) - ∏ p ∈ P, |v_p|) / N`, and also by at most
  `(3 / 2) ^ |P| / N`, uniformly in the exponents.
* For pairwise coprime `P`, over a complete period, when every member of `P` divides `N`, it
  equals `∏ p ∈ P, ν_p(α p)`.

Repeated coordinates must be merged into exponents before comparing: `f_2 ^ 2` has average `1 / 4`
for every `N`, while the product of two copies of the model mean `ν_2(1) = 0` is `0`. No
independence is assumed: for `N = 5` the mixed moment of `f_2 f_3` is `-1 / 15`, not the model
value `0`. These comparisons are the input to the method of moments for sums of divisibility
indicators, as in the Erdős–Kac theorem.

## References

* A. Granville and K. Soundararajan, *Sieving and the Erdős–Kac theorem*, in Equidistribution in
  Number Theory, An Introduction, Springer (2007), 15–27, proof of Proposition 2.
-/

public section

noncomputable section

open MeasureTheory Finset

namespace TauCeti

namespace Probability

/-- A power of a centered divisibility indicator is affine in the indicator. -/
private lemma centered_dvd_pow_eq (p n e : ℕ) :
    ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ e =
      ((1 - (p : ℝ)⁻¹) ^ e - (-(p : ℝ)⁻¹) ^ e) * (if p ∣ n then 1 else 0) +
        (-(p : ℝ)⁻¹) ^ e := by
  split_ifs <;> ring

/-- A product of powers of centered divisibility indicators, expanded over the subsets `D` of
moduli whose indicators are kept. -/
private lemma prod_centered_dvd_pow_eq_sum (P : Finset ℕ) (α : ℕ → ℕ) (n : ℕ) :
    ∏ p ∈ P, ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ α p =
      ∑ D ∈ P.powerset, (∏ p ∈ D, ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p)) *
        (∏ p ∈ P \ D, (-(p : ℝ)⁻¹) ^ α p) * (if D.lcm id ∣ n then 1 else 0) := by
  simp_rw [centered_dvd_pow_eq, prod_add]
  refine sum_congr rfl fun D _ => ?_
  rw [prod_mul_distrib, prod_boole]
  simp only [Finset.lcm_dvd_iff, id]
  ring

/-- Under the uniform probability measure on `{1, …, N}`, the mixed moment
`∫ ∏ p ∈ P, (1_{p ∣ n} - 1 / p) ^ α p` of the centered divisibility indicators of a finite set `P`
is `∑ D ⊆ P, (∏ p ∈ D, w_p) (∏ p ∈ P \ D, v_p) ⌊N / lcm D⌋ / N`, where
`v_p = (-1 / p) ^ α p` and `w_p = (1 - 1 / p) ^ α p - (-1 / p) ^ α p`. -/
theorem integral_empiricalMeasure_add_one_prod_centered_dvd_pow (m : ℕ) (P : Finset ℕ)
    (α : ℕ → ℕ) :
    ∫ n, ∏ p ∈ P, ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ α p
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      ∑ D ∈ P.powerset, (∏ p ∈ D, ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p)) *
        (∏ p ∈ P \ D, (-(p : ℝ)⁻¹) ^ α p) * (((m + 1) / D.lcm id : ℕ) / (m + 1 : ℝ)) := by
  rw [integral_empiricalMeasure_add_one, smul_eq_mul]
  simp_rw [prod_centered_dvd_pow_eq_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun D _ => ?_
  rw [← mul_sum, sum_range_ite_dvd_add_one]
  ring

/-! ### Comparison with the Bernoulli model -/

/-- For pairwise coprime `P`, the model value `∏ p ∈ P, ν_p(α p)` of a mixed moment, expanded over
the subsets `D` of `P` with the reciprocal of `lcm D` in place of its divisibility frequency. -/
private lemma prod_centered_moment_eq_sum {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime)
    (α : ℕ → ℕ) :
    ∏ p ∈ P, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) =
      ∑ D ∈ P.powerset, (∏ p ∈ D, ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p)) *
        (∏ p ∈ P \ D, (-(p : ℝ)⁻¹) ^ α p) * ((D.lcm id : ℕ) : ℝ)⁻¹ := by
  have h (p : ℕ) :
      (p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p =
        ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p) * (p : ℝ)⁻¹ + (-(p : ℝ)⁻¹) ^ α p := by
    ring
  simp_rw [h, prod_add]
  refine sum_congr rfl fun D hD => ?_
  rw [Finset.lcm_eq_prod (f := id) (hP.mono (coe_subset.2 (mem_powerset.1 hD))), Nat.cast_prod,
    ← prod_inv_distrib, prod_mul_distrib]
  simp only [id]
  ring

/-- For pairwise coprime `P`, the deviation of a mixed moment from its model value is the sum of
the counting errors of the events `lcm D ∣ n`, `D ⊆ P`, weighted by the coefficients of the
expansion. -/
private lemma integral_empiricalMeasure_add_one_prod_centered_dvd_pow_sub_prod_eq_sum
    {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime) (m : ℕ) (α : ℕ → ℕ) :
    ∫ n, ∏ p ∈ P, ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ α p
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
      ∏ p ∈ P, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) =
      ∑ D ∈ P.powerset, (∏ p ∈ D, ((1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p)) *
        (∏ p ∈ P \ D, (-(p : ℝ)⁻¹) ^ α p) *
          ((empiricalMeasure (· + 1) m : Measure ℕ).real {n | D.lcm id ∣ n} -
            ((D.lcm id : ℕ) : ℝ)⁻¹) := by
  rw [integral_empiricalMeasure_add_one_prod_centered_dvd_pow, prod_centered_moment_eq_sum hP,
    ← sum_sub_distrib]
  simp_rw [mul_sub, empiricalMeasure_add_one_real_dvd]

/-- For a finite pairwise coprime set `P`, for instance a set of primes, the mixed moment
`∫ ∏ p ∈ P, (1_{p ∣ n} - 1 / p) ^ α p` under the uniform probability measure on `{1, …, N}`
differs from the Bernoulli model value `∏ p ∈ P, ν_p(α p)`, where
`ν_p(e) = (1 / p) (1 - 1 / p) ^ e + (1 - 1 / p) (-1 / p) ^ e`, by at most
`(∏ p ∈ P, (|w_p| + |v_p|) - ∏ p ∈ P, |v_p|) / N`, where `v_p = (-1 / p) ^ α p` and
`w_p = (1 - 1 / p) ^ α p - (-1 / p) ^ α p`. -/
theorem abs_integral_empiricalMeasure_add_one_prod_centered_dvd_pow_sub_prod_le_prod_sub_prod
    {P : Finset ℕ} (hP : (P : Set ℕ).Pairwise Nat.Coprime) (m : ℕ) (α : ℕ → ℕ) :
    |∫ n, ∏ p ∈ P, ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ α p
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
      ∏ p ∈ P, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p)| ≤
      (∏ p ∈ P, (|(1 - (p : ℝ)⁻¹) ^ α p - (-(p : ℝ)⁻¹) ^ α p| + |(-(p : ℝ)⁻¹) ^ α p|) -
        ∏ p ∈ P, |(-(p : ℝ)⁻¹) ^ α p|) / (m + 1 : ℝ) := by
  rw [integral_empiricalMeasure_add_one_prod_centered_dvd_pow_sub_prod_eq_sum hP, prod_add,
    ← sum_erase_add _ _ (empty_mem_powerset P), ← sum_erase_add _ _ (empty_mem_powerset P)]
  -- The empty subset carries no counting error, since `lcm ∅ = 1` divides `N`.
  have h0 : (empiricalMeasure (· + 1) m : Measure ℕ).real {n | (∅ : Finset ℕ).lcm id ∣ n} -
      (((∅ : Finset ℕ).lcm id : ℕ) : ℝ)⁻¹ = 0 := by
    rw [empiricalMeasure_add_one_real_dvd_of_dvd (by simp), sub_self]
  rw [h0, mul_zero, add_zero]
  simp only [prod_empty, one_mul, sdiff_empty, add_sub_cancel_right]
  rw [sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun D _ => ?_)
  rw [abs_mul, abs_mul, abs_prod, abs_prod, div_eq_mul_inv]
  gcongr
  exact abs_empiricalMeasure_add_one_real_dvd_sub_inv_le m _

/-- For a finite pairwise coprime set `P`, for instance a set of primes, the mixed
moment `∫ ∏ p ∈ P, (1_{p ∣ n} - 1 / p) ^ α p` under the uniform probability measure on
`{1, …, N}` is within `(3 / 2) ^ |P| / N` of the Bernoulli model value `∏ p ∈ P, ν_p(α p)`, where
`ν_p(e) = (1 / p) (1 - 1 / p) ^ e + (1 - 1 / p) (-1 / p) ^ e`, for all natural exponents `α`. -/
theorem abs_integral_empiricalMeasure_add_one_prod_centered_dvd_pow_sub_prod_le {P : Finset ℕ}
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) (m : ℕ) (α : ℕ → ℕ) :
    |∫ n, ∏ p ∈ P, ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ α p
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) -
      ∏ p ∈ P, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p)| ≤
      (3 / 2) ^ #P / (m + 1 : ℝ) := by
  by_cases h1 : 1 ∈ P ∧ α 1 ≠ 0
  · -- The centered factor at 1 vanishes in both products.
    have hz (n : ℕ) : ∏ p ∈ P, ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ α p = 0 :=
      prod_eq_zero h1.1 (by simp [h1.2])
    simp_rw [hz]
    rw [integral_zero, prod_eq_zero h1.1 (by simp [h1.2]), sub_zero, abs_zero]
    positivity
  refine (abs_integral_empiricalMeasure_add_one_prod_centered_dvd_pow_sub_prod_le_prod_sub_prod
    hP m α).trans ?_
  gcongr
  refine (sub_le_self _ (prod_nonneg fun _ _ => abs_nonneg _)).trans ?_
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun p hp => ?_
  rcases eq_or_ne (α p) 0 with h0 | h0
  · rw [h0]
    norm_num
  have hu0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  -- Since `p ≠ 1`, either `p = 0` and `1 / p = 0`, or `p ≥ 2` and `1 / p ≤ 1 / 2`.
  have hu : (p : ℝ)⁻¹ ≤ 1 / 2 := by
    rcases Nat.lt_or_ge p 2 with hp2 | hp2
    · obtain rfl : p = 0 := by
        have : p ≠ 1 := fun h => h1 ⟨h ▸ hp, h ▸ h0⟩
        omega
      norm_num
    · rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast hp2)
  have hv : |(-(p : ℝ)⁻¹) ^ α p| = (p : ℝ)⁻¹ ^ α p := by
    rw [abs_pow, abs_neg, abs_of_nonneg hu0]
  have h1u : 0 ≤ 1 - (p : ℝ)⁻¹ := by linarith
  have hw := abs_sub ((1 - (p : ℝ)⁻¹) ^ α p) ((-(p : ℝ)⁻¹) ^ α p)
  rw [abs_of_nonneg (pow_nonneg h1u _), hv] at hw
  rw [hv]
  have h₁ := pow_le_of_le_one hu0 (by linarith) h0
  have h₂ := pow_le_of_le_one h1u (by linarith) h0
  linarith

/-- Over a complete period, when every member of a finite pairwise coprime set `P` divides `N`,
the mixed moment `∫ ∏ p ∈ P, (1_{p ∣ n} - 1 / p) ^ α p` under the uniform probability measure on
`{1, …, N}` is exactly the Bernoulli model value `∏ p ∈ P, ν_p(α p)`, where
`ν_p(e) = (1 / p) (1 - 1 / p) ^ e + (1 - 1 / p) (-1 / p) ^ e`. -/
theorem integral_empiricalMeasure_add_one_prod_centered_dvd_pow_of_dvd {P : Finset ℕ}
    (hP : (P : Set ℕ).Pairwise Nat.Coprime) {m : ℕ} (hm : ∀ p ∈ P, p ∣ m + 1) (α : ℕ → ℕ) :
    ∫ n, ∏ p ∈ P, ((if p ∣ n then 1 else 0) - (p : ℝ)⁻¹) ^ α p
        ∂(empiricalMeasure (· + 1) m : Measure ℕ) =
      ∏ p ∈ P, ((p : ℝ)⁻¹ * (1 - (p : ℝ)⁻¹) ^ α p + (1 - (p : ℝ)⁻¹) * (-(p : ℝ)⁻¹) ^ α p) := by
  rw [← sub_eq_zero, integral_empiricalMeasure_add_one_prod_centered_dvd_pow_sub_prod_eq_sum hP]
  refine sum_eq_zero fun D hD => ?_
  rw [empiricalMeasure_add_one_real_dvd_of_dvd, sub_self, mul_zero]
  exact Finset.lcm_dvd_iff.2 fun p hp => hm p (mem_powerset.1 hD hp)

end Probability

end TauCeti
