/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Algebra.Ring.Parity
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.GeneralizedHypergeometric.EulerIntegral
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The quadratic and cubic transformations of `₃F₂`

This file proves the quadratic transformation of a well-poised `₃F₂` (DLMF 16.6.1),

`F(a, b, c; a − b + 1, a − c + 1; z)
  = (1 − z)^{−a} F(a/2, (a + 1)/2, a − b − c + 1; a − b + 1, a − c + 1; −4z/(1 − z)²)`

on the unit disk `‖z‖ < 1`, and the cubic transformation (DLMF 16.6.2),

`F(a, 2b − a − 1, 2 − 2b + a; b, a − b + 3/2; z/4)
  = (1 − z)^{−a} F(a/3, a/3 + 1/3, a/3 + 2/3; b, a − b + 3/2; −27z/(4(1 − z)³))`

on the disk `‖z‖ < 1/2`, for the principal branches `Complex.generalizedHypergeometric`. Both are
proved first for the regularized functions `Complex.regularizedGeneralizedHypergeometric`, where
they hold for all complex parameters; the unregularized forms follow by multiplying by the common
factor `Γ(b₁) Γ(b₂)` of the lower parameters, and they hold for all parameters too, since at a
pole of that factor both sides take the junk value `0`.

On each disk both sides are holomorphic: the maps `z ↦ −4z/(1 − z)²` and
`z ↦ −27z/(4(1 − z)³)` send it into the cut plane, because `1 + 4z/(1 − z)² = u²` with
`u = (1 + z)/(1 − z)` in the right half-plane, and `1 + 27z/(4(1 − z)³) = p²(p + 3)/4` with
`p = (1 + 2z)/(1 − z)` in the disk `‖p − 2‖ < 2`. Near `0` the right sides are expanded as double
series in `z` (`Complex.hasSum_one_sub_cpow_neg_mul_regularizedGeneralizedHypergeometric`); the
coefficient of `zⁿ` is a balanced terminating `₃F₂(1)`, summed by the Pfaff–Saalschütz formula
(`TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_saalschutz`), and it equals the coefficient of
the left side. The identity theorem extends the identities from a neighbourhood of `0` to the
disks.

## Main results

* `Complex.hasSum_one_sub_cpow_neg_mul_regularizedGeneralizedHypergeometric`: the power series of
  `(1 − z)^{−a} 𝐅(𝐀; 𝐁; κz/(1 − z)ᵐ)` near `0`.
* `Complex.regularizedGeneralizedHypergeometric_quadratic`,
  `Complex.generalizedHypergeometric_quadratic_16_6_1`: the quadratic transformation 16.6.1.
* `Complex.regularizedGeneralizedHypergeometric_cubic`,
  `Complex.generalizedHypergeometric_cubic_16_6_2`: the cubic transformation 16.6.2.

## References

* NIST Digital Library of Mathematical Functions, §16.6, equations 16.6.1 and 16.6.2,
  <https://dlmf.nist.gov/16.6>.
* G. E. Andrews, R. Askey, R. Roy, *Special Functions*, Cambridge University Press, 1999, §3.1
  and Theorem 2.2.6 (the Pfaff–Saalschütz sum).

The proofs are adapted from `DLMF/GeneralizedHypergeometric/Transformations.lean` of B. Braams,
`lean-DLMF` (<https://github.com/bjbraams/lean-DLMF>, Apache-2.0): the declarations
`sum_quadratic_coefficients`, `hasSum_shifted_hypergeometric`, `sum_cubic_coefficients`,
`generalizedHypergeometric_quadratic_transformation` and
`generalizedHypergeometric_cubic_transformation`.
-/

public section

noncomputable section

open Finset Filter Polynomial
open scoped Nat Topology

namespace Complex

/-! ### Coefficients -/

/-- For `k ≤ n`, the `k`-th coefficient of the regularized hypergeometric series with the lower
`Γ`-factors taken at `x + n`: `(𝐀)ₖ (𝐁 + k)ₙ₋ₖ/(k! Γ(𝐁 + n))`, by
`1/Γ(x + k) = (x + k)ₙ₋ₖ/Γ(x + n)`, which holds for all `x` with Mathlib's junk value `Γ = 0` at
the poles. -/
theorem regularizedHGFunCoeff_eq_mul_inv_prod_Gamma_add (A B : Multiset ℂ) {k n : ℕ}
    (hkn : k ≤ n) :
    regularizedHGFunCoeff A B k = (A.map (ascPochhammer ℂ k).eval).prod *
      (B.map fun x : ℂ => (ascPochhammer ℂ (n - k)).eval (x + k)).prod * (k ! : ℂ)⁻¹ *
        ((B.map fun x : ℂ => Gamma (x + n)).prod)⁻¹ := by
  have h (x : ℂ) : (Gamma (x + k))⁻¹ =
      (ascPochhammer ℂ (n - k)).eval (x + k) * (Gamma (x + n))⁻¹ := by
    rw [inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add (x + k) (n - k), Nat.cast_sub hkn,
      add_add_sub_cancel]
  rw [regularizedHGFunCoeff, div_eq_mul_inv, mul_inv, ← Multiset.prod_map_inv]
  simp only [h, Multiset.prod_map_mul, Multiset.prod_map_inv]
  ring

/-- The `k`-th term of the quadratic coefficient sum, for `k ≤ n`: with `d = a − b + 1`,
`e = a − c + 1` and `G = (Γ(d + n) Γ(e + n))⁻¹`, it is
`(a)ₙ/n! · (−1)ᵏ C(n, k) (a + n)ₖ (a − b − c + 1)ₖ (d + k)ₙ₋ₖ (e + k)ₙ₋ₖ · G`. -/
private theorem regularizedHGFunCoeff_mul_quadratic_term (a b c : ℂ) {k n : ℕ} (hkn : k ≤ n) :
    regularizedHGFunCoeff {a / 2, (a + 1) / 2, a - b - c + 1} {a - b + 1, a - c + 1} k *
        (-4) ^ k * ((ascPochhammer ℂ (n - k)).eval (a + 2 * k) / (n - k)!) =
      (ascPochhammer ℂ n).eval a * (n ! : ℂ)⁻¹ *
        ((-1) ^ k * (n.choose k : ℂ) * (ascPochhammer ℂ k).eval (a + n) *
          (ascPochhammer ℂ k).eval (a - b - c + 1) *
          (ascPochhammer ℂ (n - k)).eval (a - b + 1 + k) *
          (ascPochhammer ℂ (n - k)).eval (a - c + 1 + k)) *
        (Gamma (a - b + 1 + n) * Gamma (a - c + 1 + n))⁻¹ := by
  -- `4ᵏ (a/2)ₖ ((a + 1)/2)ₖ = (a)₂ₖ` and `(a)₂ₖ (a + 2k)ₙ₋ₖ = (a)ₙ₊ₖ = (a)ₙ (a + n)ₖ`
  have hdup := TauCeti.ascPochhammer_eval_two_mul (a / 2) k
  rw [show 2 * (a / 2) = a by ring, show a / 2 + 1 / 2 = (a + 1) / 2 by ring] at hdup
  have hsplit := TauCeti.ascPochhammer_add_eval a (2 * k) (n - k)
  rw [show 2 * k + (n - k) = n + k by omega, TauCeti.ascPochhammer_add_eval,
    Nat.cast_mul, Nat.cast_ofNat] at hsplit
  have hch : (k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹ = n.choose k * (n ! : ℂ)⁻¹ := by
    rw [Nat.cast_choose ℂ hkn]
    field_simp
  rw [regularizedHGFunCoeff_eq_mul_inv_prod_Gamma_add _ _ hkn, neg_pow,
    div_eq_mul_inv _ ((n - k)! : ℂ)]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]
  set V := (ascPochhammer ℂ k).eval (a - b - c + 1) * (ascPochhammer ℂ (n - k)).eval
    (a - b + 1 + k) * (ascPochhammer ℂ (n - k)).eval (a - c + 1 + k) *
    (Gamma (a - b + 1 + n) * Gamma (a - c + 1 + n))⁻¹ * (-1) ^ k
  linear_combination (-(V * (k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹ *
      (ascPochhammer ℂ (n - k)).eval (a + 2 * k))) * hdup +
    (-(V * (k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹)) * hsplit +
    (V * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ k).eval (a + n)) * hch

/-- The coefficient identity behind the quadratic transformation: for every `n`,
`∑_{k ≤ n} 𝐅ₖ(a/2, (a + 1)/2, a − b − c + 1; d, e) (−4)ᵏ (a + 2k)ₙ₋ₖ/(n − k)!
  = 𝐅ₙ(a, b, c; d, e)` with `d = a − b + 1`, `e = a − c + 1`, where `𝐅ₖ` is the `k`-th coefficient
of the regularized series. It is the Pfaff–Saalschütz sum after the duplication
`4ᵏ (a/2)ₖ ((a + 1)/2)ₖ = (a)₂ₖ`. -/
theorem sum_regularizedHGFunCoeff_mul_quadratic (a b c : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
      regularizedHGFunCoeff {a / 2, (a + 1) / 2, a - b - c + 1} {a - b + 1, a - c + 1} k *
        (-4) ^ k * ((ascPochhammer ℂ (n - k)).eval (a + 2 * k) / (n - k)!) =
      regularizedHGFunCoeff {a, b, c} {a - b + 1, a - c + 1} n := by
  have hS := TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_saalschutz n
    (r := a + n) (s := a - b - c + 1) (d := a - b + 1) (e := a - c + 1) (by ring)
  rw [show a - b + 1 - (a + n) = -b - n + 1 by ring, show a - b + 1 - (a - b - c + 1) = c by ring,
    TauCeti.ascPochhammer_eval_neg_sub_add_one] at hS
  rw [sum_congr rfl fun k hk => regularizedHGFunCoeff_mul_quadratic_term a b c
      (Nat.lt_succ_iff.1 (mem_range.1 hk)), ← sum_mul, ← mul_sum, hS,
    regularizedHGFunCoeff_eq_mul_inv_prod_Gamma_add _ _ le_rfl]
  simp only [Nat.sub_self, ascPochhammer_zero, eval_one, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  linear_combination (ascPochhammer ℂ n).eval a * (n ! : ℂ)⁻¹ * (ascPochhammer ℂ n).eval b *
    (ascPochhammer ℂ n).eval c * (Gamma (a - b + 1 + n) * Gamma (a - c + 1 + n))⁻¹ *
    TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) n

/-- The `k`-th term of the cubic coefficient sum, for `k ≤ n`: with `e = a − b + 3/2` and
`G = (Γ(b + n) Γ(e + n))⁻¹`, it is
`(a)ₙ/n! · (−1)ᵏ C(n, k) ((a + n)/2)ₖ ((a + n + 1)/2)ₖ (b + k)ₙ₋ₖ (e + k)ₙ₋ₖ · G`. -/
private theorem regularizedHGFunCoeff_mul_cubic_term (a b : ℂ) {k n : ℕ} (hkn : k ≤ n) :
    regularizedHGFunCoeff {a / 3, a / 3 + 1 / 3, a / 3 + 2 / 3} {b, a - b + 3 / 2} k *
        (-27 / 4) ^ k * ((ascPochhammer ℂ (n - k)).eval (a + 3 * k) / (n - k)!) =
      (ascPochhammer ℂ n).eval a * (n ! : ℂ)⁻¹ *
        ((-1) ^ k * (n.choose k : ℂ) * (ascPochhammer ℂ k).eval ((a + n) / 2) *
          (ascPochhammer ℂ k).eval ((a + n + 1) / 2) * (ascPochhammer ℂ (n - k)).eval (b + k) *
          (ascPochhammer ℂ (n - k)).eval (a - b + 3 / 2 + k)) *
        (Gamma (b + n) * Gamma (a - b + 3 / 2 + n))⁻¹ := by
  -- `27ᵏ (a/3)ₖ (a/3 + 1/3)ₖ (a/3 + 2/3)ₖ = (a)₃ₖ`
  have htrip := TauCeti.prod_ascPochhammer_eval_div a 3 k
  simp only [prod_range_succ, prod_range_zero, one_mul, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, add_zero] at htrip
  rw [eq_div_iff (pow_ne_zero _ three_ne_zero), mul_comm k 3, pow_mul,
    show (3 : ℂ) ^ 3 = 27 by norm_num, show (a + 1) / 3 = a / 3 + 1 / 3 by ring,
    show (a + 2) / 3 = a / 3 + 2 / 3 by ring] at htrip
  -- `(a)₃ₖ (a + 3k)ₙ₋ₖ = (a)ₙ₊₂ₖ = (a)ₙ (a + n)₂ₖ = (a)ₙ 4ᵏ ((a + n)/2)ₖ ((a + n + 1)/2)ₖ`
  have hsplit := TauCeti.ascPochhammer_add_eval a (3 * k) (n - k)
  rw [show 3 * k + (n - k) = n + 2 * k by omega, TauCeti.ascPochhammer_add_eval,
    Nat.cast_mul, Nat.cast_ofNat] at hsplit
  have hdup := TauCeti.ascPochhammer_eval_two_mul ((a + n) / 2) k
  rw [show 2 * ((a + n) / 2) = a + n by ring,
    show (a + n) / 2 + 1 / 2 = (a + n + 1) / 2 by ring] at hdup
  have hch : (k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹ = n.choose k * (n ! : ℂ)⁻¹ := by
    rw [Nat.cast_choose ℂ hkn]
    field_simp
  have h4 : (4 : ℂ) ^ k * ((4 : ℂ) ^ k)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
  rw [regularizedHGFunCoeff_eq_mul_inv_prod_Gamma_add _ _ hkn,
    show (-27 / 4 : ℂ) = -1 * 27 * 4⁻¹ by norm_num, mul_pow, mul_pow, inv_pow,
    div_eq_mul_inv _ ((n - k)! : ℂ)]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton]
  set W := (ascPochhammer ℂ (n - k)).eval (b + k) * (ascPochhammer ℂ (n - k)).eval
    (a - b + 3 / 2 + k) * (Gamma (b + n) * Gamma (a - b + 3 / 2 + n))⁻¹ * (-1) ^ k
  set An := (ascPochhammer ℂ n).eval a
  set UV := (ascPochhammer ℂ k).eval ((a + n) / 2) * (ascPochhammer ℂ k).eval ((a + n + 1) / 2)
  linear_combination (W * (k ! : ℂ)⁻¹ * ((4 : ℂ) ^ k)⁻¹ * ((n - k)! : ℂ)⁻¹ *
      (ascPochhammer ℂ (n - k)).eval (a + 3 * k)) * htrip -
    (W * (k ! : ℂ)⁻¹ * ((4 : ℂ) ^ k)⁻¹ * ((n - k)! : ℂ)⁻¹) * hsplit +
    (W * (k ! : ℂ)⁻¹ * ((4 : ℂ) ^ k)⁻¹ * ((n - k)! : ℂ)⁻¹ * An) * hdup +
    (W * (k ! : ℂ)⁻¹ * ((n - k)! : ℂ)⁻¹ * An * UV) * h4 + (W * An * UV) * hch

/-- The coefficient identity behind the cubic transformation: for every `n`,
`∑_{k ≤ n} 𝐅ₖ(a/3, a/3 + 1/3, a/3 + 2/3; b, e) (−27/4)ᵏ (a + 3k)ₙ₋ₖ/(n − k)!
  = 𝐅ₙ(a, 2b − a − 1, 2 − 2b + a; b, e)/4ⁿ` with `e = a − b + 3/2`, where `𝐅ₖ` is the `k`-th
coefficient of the regularized series. It is the Pfaff–Saalschütz sum after the triplication
`27ᵏ (a/3)ₖ ((a + 1)/3)ₖ ((a + 2)/3)ₖ = (a)₃ₖ` and the duplication
`(a + n)₂ₖ = 4ᵏ ((a + n)/2)ₖ ((a + n + 1)/2)ₖ`. -/
theorem sum_regularizedHGFunCoeff_mul_cubic (a b : ℂ) (n : ℕ) :
    ∑ k ∈ range (n + 1),
      regularizedHGFunCoeff {a / 3, a / 3 + 1 / 3, a / 3 + 2 / 3} {b, a - b + 3 / 2} k *
        (-27 / 4) ^ k * ((ascPochhammer ℂ (n - k)).eval (a + 3 * k) / (n - k)!) =
      regularizedHGFunCoeff {a, 2 * b - a - 1, 2 - 2 * b + a} {b, a - b + 3 / 2} n / 4 ^ n := by
  have hS := TauCeti.sum_neg_one_pow_mul_choose_ascPochhammer_saalschutz n
    (r := (a + n) / 2) (s := (a + n + 1) / 2) (d := b) (e := a - b + 3 / 2) (by ring)
  -- `4ⁿ (b − (a + n + 1)/2)ₙ (b − (a + n)/2)ₙ = (2b − a − n − 1)₂ₙ`
  -- `= (−1)ⁿ (2 − 2b + a)ₙ (2b − a − 1)ₙ`
  have hnum := TauCeti.ascPochhammer_eval_two_mul (b - (a + n + 1) / 2) n
  rw [show 2 * (b - (a + n + 1) / 2) = -(2 - 2 * b + a) - n + 1 by ring,
    show b - (a + n + 1) / 2 + 1 / 2 = b - (a + n) / 2 by ring, two_mul n,
    TauCeti.ascPochhammer_add_eval, TauCeti.ascPochhammer_eval_neg_sub_add_one,
    show -(2 - 2 * b + a) - n + 1 + n = 2 * b - a - 1 by ring] at hnum
  rw [sum_congr rfl fun k hk => regularizedHGFunCoeff_mul_cubic_term a b
      (Nat.lt_succ_iff.1 (mem_range.1 hk)), ← sum_mul, ← mul_sum, hS,
    regularizedHGFunCoeff_eq_mul_inv_prod_Gamma_add _ _ le_rfl]
  simp only [Nat.sub_self, ascPochhammer_zero, eval_one, Multiset.insert_eq_cons,
    Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
  have h4 : (4 : ℂ) ^ n * ((4 : ℂ) ^ n)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (by norm_num))
  set X := (ascPochhammer ℂ n).eval a * (n ! : ℂ)⁻¹ *
    (Gamma (b + n) * Gamma (a - b + 3 / 2 + n))⁻¹
  linear_combination (-(X * (-1) ^ n * (ascPochhammer ℂ n).eval (b - (a + n) / 2) *
      (ascPochhammer ℂ n).eval (b - (a + n + 1) / 2))) * h4 -
    (X * (-1) ^ n * ((4 : ℂ) ^ n)⁻¹) * hnum +
    (X * ((4 : ℂ) ^ n)⁻¹ * (ascPochhammer ℂ n).eval (2 * b - a - 1) *
      (ascPochhammer ℂ n).eval (2 - 2 * b + a)) * TauCeti.neg_one_pow_mul_neg_one_pow (α := ℂ) n

/-! ### The power series after a change of variable -/

/-- The bounds behind the expansion: if `‖z‖ (‖κ‖ + m + 1) < 1`, then `‖z‖ < 1` and, by
Bernoulli's inequality, `‖κ‖ ‖z‖ < (1 − ‖z‖)ᵐ`. -/
private theorem norm_lt_one_and_mul_norm_lt_one_sub_pow {κ z : ℂ} {m : ℕ}
    (hz : ‖z‖ * (‖κ‖ + m + 1) < 1) : ‖z‖ < 1 ∧ ‖κ‖ * ‖z‖ < (1 - ‖z‖) ^ m := by
  have hr := norm_nonneg z
  have hκ := norm_nonneg κ
  have hbern := one_add_mul_le_pow (a := -‖z‖) (by nlinarith [m.cast_nonneg (α := ℝ)]) m
  rw [← sub_eq_add_neg] at hbern
  exact ⟨by nlinarith [m.cast_nonneg (α := ℝ)], by nlinarith [m.cast_nonneg (α := ℝ)]⟩

/-- The double series of `(1 − z)^{−a} 𝐅(𝐀; 𝐁; κz/(1 − z)ᵐ)` converges absolutely when
`‖z‖ (‖κ‖ + m + 1) < 1` and `𝐀` has at most one more element than `𝐁`. -/
private theorem summable_regularizedHGFunCoeff_mul_ascPochhammer {A B : Multiset ℂ}
    (hAB : A.card ≤ B.card + 1) (a κ : ℂ) (m : ℕ) {z : ℂ} (hz : ‖z‖ * (‖κ‖ + m + 1) < 1) :
    Summable fun p : ℕ × ℕ => regularizedHGFunCoeff A B p.1 * κ ^ p.1 *
      ((ascPochhammer ℂ p.2).eval (a + m * p.1) / p.2 !) * z ^ (p.1 + p.2) := by
  obtain ⟨hr1, hρ⟩ := norm_lt_one_and_mul_norm_lt_one_sub_pow hz
  set r := ‖z‖
  have h1r : 0 < 1 - r := by linarith
  have hρ1 : ‖κ‖ * r / (1 - r) ^ m < 1 := (div_lt_one (pow_pos h1r m)).2 hρ
  -- the majorant `‖𝐅ₖ‖ ‖κ‖ᵏ multichoose(‖a‖ + mk, j) rᵏ⁺ʲ`, summed over `j` and then over `k`
  have hrow (k : ℕ) : HasSum (fun j => ‖regularizedHGFunCoeff A B k‖ * ‖κ‖ ^ k *
      Ring.multichoose (‖a‖ + m * k) j * r ^ (k + j)) (((1 - r) ^ ‖a‖)⁻¹ *
        (‖regularizedHGFunCoeff A B k‖ * (‖κ‖ * r / (1 - r) ^ m) ^ k)) := by
    convert ((TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := ‖a‖ + m * k)
      (abs_lt.2 ⟨by linarith [norm_nonneg z], hr1⟩)).mul_left
        (‖regularizedHGFunCoeff A B k‖ * ‖κ‖ ^ k * r ^ k)) using 1
    · ext j
      ring
    · rw [Real.rpow_add h1r, ← Nat.cast_mul, Real.rpow_natCast, pow_mul, div_pow, mul_pow]
      field_simp
  have hC := summable_norm_regularizedHGFun_of_mem_eball (a := A) (b := B)
    (z := ((‖κ‖ * r / (1 - r) ^ m : ℝ) : ℂ)) <|
    Metric.eball_subset_eball (radius_regularizedHGFunSeries_ge_one_of_card_le_add_one hAB) <| by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one, norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact hρ1
  simp only [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (by positivity :
    0 ≤ ‖κ‖ * r / (1 - r) ^ m)] at hC
  have hmc (k j : ℕ) : ‖(ascPochhammer ℂ j).eval (a + m * k) / (j ! : ℂ)‖ ≤
      Ring.multichoose (‖a‖ + m * k) j :=
    TauCeti.norm_eval_ascPochhammer_div_factorial_le ((norm_add_le _ _).trans (by simp)) j
  refine Summable.of_norm_bounded ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ =>
    ‖regularizedHGFunCoeff A B p.1‖ * ‖κ‖ ^ p.1 * Ring.multichoose (‖a‖ + m * p.1) p.2 *
      r ^ (p.1 + p.2)) fun p => ?_).2 ⟨fun k => (hrow k).summable, ?_⟩) fun p => ?_
  · have := (norm_nonneg _).trans (hmc p.1 p.2)
    positivity
  · simp only [fun k => (hrow k).tsum_eq]
    exact hC.mul_left _
  · simp only [norm_mul, norm_pow]
    gcongr
    exact hmc p.1 p.2

/-- **The power series of `(1 − z)^{−a} 𝐅(𝐀; 𝐁; κz/(1 − z)ᵐ)` at `0`.** When `𝐀` has at most one
more element than `𝐁` and `‖z‖ (‖κ‖ + m + 1) < 1`, the coefficient of `zⁿ` is
`∑_{k ≤ n} 𝐅ₖ(𝐀; 𝐁) κᵏ (a + mk)ₙ₋ₖ/(n − k)!`, where `𝐅ₖ` is the `k`-th coefficient of the
regularized series: expand `𝐅` in powers of `κz/(1 − z)ᵐ` and each
`(1 − z)^{−a − mk}` by the binomial series, and regroup by total degree. -/
theorem hasSum_one_sub_cpow_neg_mul_regularizedGeneralizedHypergeometric {A B : Multiset ℂ}
    (hAB : A.card ≤ B.card + 1) (a κ : ℂ) (m : ℕ) {z : ℂ} (hz : ‖z‖ * (‖κ‖ + m + 1) < 1) :
    HasSum (fun n : ℕ => (∑ k ∈ range (n + 1), regularizedHGFunCoeff A B k * κ ^ k *
        ((ascPochhammer ℂ (n - k)).eval (a + m * k) / (n - k)!)) * z ^ n)
      ((1 - z) ^ (-a) * regularizedGeneralizedHypergeometric A B (κ * z / (1 - z) ^ m)) := by
  obtain ⟨hr1, hρ⟩ := norm_lt_one_and_mul_norm_lt_one_sub_pow hz
  have hsz : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hr1)
  have hw : ‖κ * z / (1 - z) ^ m‖ < 1 := by
    have h := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at h
    rw [norm_div, norm_mul, norm_pow, div_lt_one (pow_pos (norm_pos_iff.2 hsz) m)]
    exact hρ.trans_le (pow_le_pow_left₀ (by linarith) h m)
  set F : ℕ × ℕ → ℂ := fun p => regularizedHGFunCoeff A B p.1 * κ ^ p.1 *
    ((ascPochhammer ℂ p.2).eval (a + m * p.1) / p.2 !) * z ^ (p.1 + p.2)
  have hF : Summable F := summable_regularizedHGFunCoeff_mul_ascPochhammer hAB a κ m hz
  -- each row is a binomial series
  have hrow (k : ℕ) : HasSum (fun j => F (k, j)) ((1 - z) ^ (-a) *
      (regularizedHGFunCoeff A B k * (κ * z / (1 - z) ^ m) ^ k)) := by
    have hbin := hasSum_regularizedHGFun_of_card_le_add_one (a := {a + m * k}) (b := 0)
      (by simp) hr1
    rw [regularizedHGFun_singleton_zero _ hr1] at hbin
    convert hbin.mul_left (regularizedHGFunCoeff A B k * κ ^ k * z ^ k) using 1
    · ext j
      simp only [F, regularizedHGFunCoeff, Multiset.map_singleton, Multiset.prod_singleton,
        Multiset.map_zero, Multiset.prod_zero, mul_one, pow_add]
      ring
    · rw [neg_add, cpow_add _ _ hsz, cpow_neg _ ((m : ℂ) * k), ← Nat.cast_mul, cpow_natCast,
        pow_mul, div_pow, mul_pow]
      ring
  have hsum := (hasSum_regularizedHGFun_of_card_le_add_one hAB hw).mul_left ((1 - z) ^ (-a))
  rw [← (isPrincipalContinuation_regularizedGeneralizedHypergeometric hAB).eqOn_ball
    (mem_ball_zero_iff.2 hw)] at hsum
  rw [← (hF.hasSum.prod_fiberwise hrow).unique hsum]
  -- regroup the absolutely convergent double series by total degree
  refine ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.2 hF.hasSum).sigma
    fun n => ?_)
  convert hasSum_fintype fun v : antidiagonal n =>
    (F ∘ Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd) ⟨n, v⟩ using 1
  simp only [Function.comp_apply, Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd_apply]
  rw [Finset.sum_coe_sort (antidiagonal n) F, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
  refine sum_congr rfl fun k hk => ?_
  simp only [F, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk))]

/-! ### The maps into the cut plane -/

/-- For `‖z‖ < 1`, `1 + 4z/(1 − z)² = ((1 + z)/(1 − z))²` lies in the slit plane, since
`(1 + z)/(1 − z)` lies in the right half-plane: the map `z ↦ −4z/(1 − z)²` sends the unit disk into
the cut plane `ℂ \ [1, ∞)`. -/
theorem one_sub_neg_four_mul_div_one_sub_sq_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) :
    1 - -4 * z / (1 - z) ^ 2 ∈ slitPlane := by
  have hsz : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz)
  have hu : 0 < ((1 + z) / (1 - z)).re := by
    have h2 : z.re * z.re + z.im * z.im < 1 := by
      rw [← normSq_apply, normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    rw [div_re, ← add_div]
    refine div_pos ?_ (normSq_pos.2 hsz)
    simp only [add_re, one_re, sub_re, add_im, one_im, sub_im]
    nlinarith
  have h : 1 - -4 * z / (1 - z) ^ 2 = (1 + z) / (1 - z) * ((1 + z) / (1 - z)) := by
    field_simp
    ring
  rw [h]
  exact TauCeti.mul_mem_slitPlane_of_re_pos hu hu

/-- For `‖z‖ < 1/2`, `1 + 27z/(4(1 − z)³) = p²(p + 3)/4` with `p = (1 + 2z)/(1 − z)` lies in the
slit plane, since `‖p − 2‖ < 2`: the map `z ↦ −27z/(4(1 − z)³)` sends the disk `‖z‖ < 1/2` into
the cut plane `ℂ \ [1, ∞)`. -/
theorem one_sub_neg_twenty_seven_mul_div_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    1 - -27 * z / (4 * (1 - z) ^ 3) ∈ slitPlane := by
  have hsz : 1 - z ≠ 0 := slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one (by linarith))
  set p := (1 + 2 * z) / (1 - z)
  have h : 1 - -27 * z / (4 * (1 - z) ^ 3) = p ^ 2 * (p + 3) / ((4 : ℝ) : ℂ) := by
    simp only [p, ofReal_ofNat]
    field_simp
    ring
  -- `‖p − 2‖ < 2`, since `‖4z − 1‖² − 4‖1 − z‖² = 12‖z‖² − 3 < 0`
  have hp : (p.re - 2) * (p.re - 2) + p.im * p.im < 4 := by
    have hp2 : p - 2 = (4 * z - 1) / (1 - z) := by
      simp only [p]
      field_simp
      ring
    have hz2 : z.re * z.re + z.im * z.im < 1 / 4 := by
      rw [← normSq_apply, normSq_eq_norm_sq]
      nlinarith [norm_nonneg z]
    have hn : normSq (4 * z - 1) < 4 * normSq (1 - z) := by
      simp only [normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im]
      norm_num
      nlinarith
    have h4 : normSq (p - 2) < 4 := by
      rw [hp2, normSq_div, div_lt_iff₀ (normSq_pos.2 hsz)]
      exact hn
    simpa [normSq_apply] using h4
  have hx : 0 < p.re := by nlinarith [mul_self_nonneg p.im]
  have hre : (p ^ 2 * (p + 3)).re =
      p.re * p.re * p.re + 3 * p.re * p.re - 3 * p.re * p.im * p.im - 3 * p.im * p.im := by
    simp only [pow_two, mul_re, mul_im, add_re, add_im, re_ofNat, im_ofNat]
    ring
  have him : (p ^ 2 * (p + 3)).im = p.im * (3 * p.re * p.re - p.im * p.im + 6 * p.re) := by
    simp only [pow_two, mul_re, mul_im, add_re, add_im, re_ofNat, im_ofNat]
    ring
  rw [h]
  refine TauCeti.div_ofReal_mem_slitPlane ?_ (by norm_num)
  rw [mem_slitPlane_iff, hre, him]
  by_cases hy : p.im = 0
  · left
    rw [hy]
    simp only [mul_zero, sub_zero]
    positivity
  · right
    refine mul_ne_zero hy fun h3 => ?_
    nlinarith

/-! ### The transformations -/

/-- **The quadratic transformation** (DLMF 16.6.1) for the regularized functions: for all complex
`a, b, c` and `‖z‖ < 1`,
`𝐅(a, b, c; a − b + 1, a − c + 1; z)
  = (1 − z)^{−a} 𝐅(a/2, (a + 1)/2, a − b − c + 1; a − b + 1, a − c + 1; −4z/(1 − z)²)`,
with the principal power and the principal branches. -/
theorem regularizedGeneralizedHypergeometric_quadratic (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    regularizedGeneralizedHypergeometric {a, b, c} {a - b + 1, a - c + 1} z =
      (1 - z) ^ (-a) * regularizedGeneralizedHypergeometric {a / 2, (a + 1) / 2, a - b - c + 1}
        {a - b + 1, a - c + 1} (-4 * z / (1 - z) ^ 2) := by
  have hF := isPrincipalContinuation_regularizedGeneralizedHypergeometric
    (a := {a, b, c}) (b := {a - b + 1, a - c + 1}) (by simp)
  have hG := isPrincipalContinuation_regularizedGeneralizedHypergeometric
    (a := {a / 2, (a + 1) / 2, a - b - c + 1}) (b := {a - b + 1, a - c + 1}) (by simp)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 0)
    (f := regularizedGeneralizedHypergeometric {a, b, c} {a - b + 1, a - c + 1})
    (g := fun w => (1 - w) ^ (-a) * regularizedGeneralizedHypergeometric
      {a / 2, (a + 1) / 2, a - b - c + 1} {a - b + 1, a - c + 1} (-4 * w / (1 - w) ^ 2))
    (fun w hw => ?_) (fun w hw => ?_) (convex_ball 0 1).isPreconnected
    (Metric.mem_ball_self one_pos) ?_ (mem_ball_zero_iff.2 hz)
  · exact hF.differentiableOn.analyticAt (isOpen_setOf_one_sub_mem_slitPlane.mem_nhds
      (one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.1 hw)))
  · have hw' := one_sub_mem_slitPlane_of_norm_lt_one (mem_ball_zero_iff.1 hw)
    have h0 := pow_ne_zero 2 (slitPlane_ne_zero hw')
    have ht : AnalyticAt ℂ (fun u : ℂ => -4 * u / (1 - u) ^ 2) w := by
      fun_prop (disch := exact h0)
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hw').mul
      ((hG.differentiableOn.analyticAt (isOpen_setOf_one_sub_mem_slitPlane.mem_nhds
        (one_sub_neg_four_mul_div_one_sub_sq_mem_slitPlane (mem_ball_zero_iff.1 hw)))).comp_of_eq
        ht rfl)
  · -- near `0` both sides are power series with the same coefficients
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 7)] with w hw
    have hw' : ‖w‖ < 1 / 7 := mem_ball_zero_iff.1 hw
    have hE := hasSum_one_sub_cpow_neg_mul_regularizedGeneralizedHypergeometric
      (A := {a / 2, (a + 1) / 2, a - b - c + 1}) (B := {a - b + 1, a - c + 1}) (by simp) a (-4) 2
      (z := w) (by norm_num; linarith)
    simp only [Nat.cast_ofNat, sum_regularizedHGFunCoeff_mul_quadratic] at hE
    rw [hF.eqOn_ball (mem_ball_zero_iff.2 (by linarith))]
    exact (hasSum_regularizedHGFun_of_card_le_add_one (by simp) (by linarith)).unique hE

/-- **The quadratic transformation** (DLMF 16.6.1): for all complex `a, b, c` and `‖z‖ < 1`,
`F(a, b, c; a − b + 1, a − c + 1; z)
  = (1 − z)^{−a} F(a/2, (a + 1)/2, a − b − c + 1; a − b + 1, a − c + 1; −4z/(1 − z)²)`,
with the principal power and the principal branches. When `a − b + 1` or `a − c + 1` lies in
`{0, −1, −2, …}` both sides take the junk value `0`. -/
theorem generalizedHypergeometric_quadratic_16_6_1 {a b c : ℂ} {z : ℂ} (hz : ‖z‖ < 1) :
    generalizedHypergeometric {a, b, c} {a - b + 1, a - c + 1} z =
      (1 - z) ^ (-a) * generalizedHypergeometric {a / 2, (a + 1) / 2, a - b - c + 1}
        {a - b + 1, a - c + 1} (-4 * z / (1 - z) ^ 2) := by
  simp only [generalizedHypergeometric_def, regularizedGeneralizedHypergeometric_quadratic a b c hz]
  ring

/-- **The cubic transformation** (DLMF 16.6.2) for the regularized functions: for all complex
`a, b` and `‖z‖ < 1/2`,
`𝐅(a, 2b − a − 1, 2 − 2b + a; b, a − b + 3/2; z/4)
  = (1 − z)^{−a} 𝐅(a/3, a/3 + 1/3, a/3 + 2/3; b, a − b + 3/2; −27z/(4(1 − z)³))`,
with the principal power and the principal branches. -/
theorem regularizedGeneralizedHypergeometric_cubic (a b : ℂ) {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    regularizedGeneralizedHypergeometric {a, 2 * b - a - 1, 2 - 2 * b + a} {b, a - b + 3 / 2}
        (z / 4) =
      (1 - z) ^ (-a) * regularizedGeneralizedHypergeometric {a / 3, a / 3 + 1 / 3, a / 3 + 2 / 3}
        {b, a - b + 3 / 2} (-27 * z / (4 * (1 - z) ^ 3)) := by
  have hF := isPrincipalContinuation_regularizedGeneralizedHypergeometric
    (a := {a, 2 * b - a - 1, 2 - 2 * b + a}) (b := {b, a - b + 3 / 2}) (by simp)
  have hG := isPrincipalContinuation_regularizedGeneralizedHypergeometric
    (a := {a / 3, a / 3 + 1 / 3, a / 3 + 2 / 3}) (b := {b, a - b + 3 / 2}) (by simp)
  have hq {w : ℂ} (hw : ‖w‖ < 1 / 2) : ‖w / 4‖ < 1 := by
    rw [norm_div, RCLike.norm_ofNat]
    linarith
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 0)
    (f := fun w => regularizedGeneralizedHypergeometric {a, 2 * b - a - 1, 2 - 2 * b + a}
      {b, a - b + 3 / 2} (w / 4))
    (g := fun w => (1 - w) ^ (-a) * regularizedGeneralizedHypergeometric
      {a / 3, a / 3 + 1 / 3, a / 3 + 2 / 3} {b, a - b + 3 / 2} (-27 * w / (4 * (1 - w) ^ 3)))
    (fun w hw => ?_) (fun w hw => ?_) (convex_ball 0 (1 / 2)).isPreconnected
    (Metric.mem_ball_self (by norm_num)) ?_ (mem_ball_zero_iff.2 hz)
  · exact (hF.differentiableOn.analyticAt (isOpen_setOf_one_sub_mem_slitPlane.mem_nhds
      (one_sub_mem_slitPlane_of_norm_lt_one (hq (mem_ball_zero_iff.1 hw))))).comp_of_eq
      (f := fun u : ℂ => u / 4) (by fun_prop) rfl
  · have hw1 : ‖w‖ < 1 := (mem_ball_zero_iff.1 hw).trans (by norm_num)
    have hw' := one_sub_mem_slitPlane_of_norm_lt_one hw1
    have h0 : 4 * (1 - w) ^ 3 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 3 (slitPlane_ne_zero hw'))
    have ht : AnalyticAt ℂ (fun u : ℂ => -27 * u / (4 * (1 - u) ^ 3)) w := by
      fun_prop (disch := exact h0)
    exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hw').mul
      ((hG.differentiableOn.analyticAt (isOpen_setOf_one_sub_mem_slitPlane.mem_nhds
        (one_sub_neg_twenty_seven_mul_div_mem_slitPlane (mem_ball_zero_iff.1 hw)))).comp_of_eq
        ht rfl)
  · -- near `0` both sides are power series with the same coefficients
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 11)] with w hw
    have hw' : ‖w‖ < 1 / 11 := mem_ball_zero_iff.1 hw
    have hE := hasSum_one_sub_cpow_neg_mul_regularizedGeneralizedHypergeometric
      (A := {a / 3, a / 3 + 1 / 3, a / 3 + 2 / 3}) (B := {b, a - b + 3 / 2}) (by simp) a
      (-27 / 4) 3 (z := w) (by norm_num [norm_div]; linarith)
    simp only [Nat.cast_ofNat, sum_regularizedHGFunCoeff_mul_cubic] at hE
    rw [show (-27 / 4 : ℂ) * w / (1 - w) ^ 3 = -27 * w / (4 * (1 - w) ^ 3) by
      rw [div_mul_eq_div_div]; ring] at hE
    have hc : (fun n => regularizedHGFunCoeff {a, 2 * b - a - 1, 2 - 2 * b + a}
        {b, a - b + 3 / 2} n / 4 ^ n * w ^ n) = fun n => regularizedHGFunCoeff
          {a, 2 * b - a - 1, 2 - 2 * b + a} {b, a - b + 3 / 2} n * (w / 4) ^ n := by
      ext n
      rw [div_pow]
      ring
    rw [hc] at hE
    rw [hF.eqOn_ball (mem_ball_zero_iff.2 (hq (by linarith)))]
    exact (hasSum_regularizedHGFun_of_card_le_add_one (by simp) (hq (by linarith))).unique hE

/-- **The cubic transformation** (DLMF 16.6.2): for all complex `a, b` and `‖z‖ < 1/2`,
`F(a, 2b − a − 1, 2 − 2b + a; b, a − b + 3/2; z/4)
  = (1 − z)^{−a} F(a/3, a/3 + 1/3, a/3 + 2/3; b, a − b + 3/2; −27z/(4(1 − z)³))`,
with the principal power and the principal branches. When `b` or `a − b + 3/2` lies in
`{0, −1, −2, …}` both sides take the junk value `0`. -/
theorem generalizedHypergeometric_cubic_16_6_2 {a b : ℂ} {z : ℂ} (hz : ‖z‖ < 1 / 2) :
    generalizedHypergeometric {a, 2 * b - a - 1, 2 - 2 * b + a} {b, a - b + 3 / 2} (z / 4) =
      (1 - z) ^ (-a) * generalizedHypergeometric {a / 3, a / 3 + 1 / 3, a / 3 + 2 / 3}
        {b, a - b + 3 / 2} (-27 * z / (4 * (1 - z) ^ 3)) := by
  simp only [generalizedHypergeometric_def, regularizedGeneralizedHypergeometric_cubic a b hz]
  ring

end Complex
