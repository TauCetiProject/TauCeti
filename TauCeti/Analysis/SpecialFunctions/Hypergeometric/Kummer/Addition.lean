/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Addition
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation

/-!
# Addition theorems for the regularized Kummer function

Write `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` and `(a)ₙ` for the rising factorial.
We expand `𝐌(a, b, x + y)` in functions of argument `x` with shifted parameters (DLMF 13.13.1–6).

DLMF states the `M` expansions for Kummer's function `M(a, b, z) = Γ(b) 𝐌(a, b, z)`. Away from
the poles, dividing by `Γ(b)` absorbs the quotients `(b)ₙ` and `(1 − b)ₙ` into the shifted lower
parameters. The regularized proofs cover all complex `a`, `b`, including the poles `b ∈ -ℕ`.

* With no condition: `𝐌(a, b, x + y) = ∑ₙ (a)ₙ yⁿ/n! 𝐌(a + n, b + n, x)` (13.13.1) and
  `𝐌(a, b, x + y) = e^y ∑ₙ (b − a)ₙ (−y)ⁿ/n! 𝐌(a, b + n, x)` (13.13.4).
* For `‖y‖ < ‖x‖`: the expansions in `𝐌(a, b − n, x)` (13.13.2) and `𝐌(a − n, b − n, x)`
  (13.13.6) both have the factor `(1 + y/x)^{1−b}`. The latter also has the factor `e^y`.
* For `‖y‖ < ‖x + y‖`, which for `x ≠ 0` is DLMF's condition `Re(y/x) > −1/2`: the expansions in
  `𝐌(a + n, b, x)` (13.13.3) and `𝐌(a − n, b, x)` (13.13.5), in powers of `y/(x + y)`.

Kummer's transformation `𝐌(a, b, z) = e^z 𝐌(b − a, b, −z)` gives 13.13.4 from 13.13.1,
13.13.6 from 13.13.2, and 13.13.5 from 13.13.3. All powers are principal.

## Main results

* `Complex.hasSum_regularizedHGFun_singleton_add` (13.13.1),
  `Complex.hasSum_regularizedHGFun_singleton_add_lower_sub` (13.13.2),
  `Complex.hasSum_regularizedHGFun_singleton_add_upper_add` (13.13.3),
  `Complex.hasSum_regularizedHGFun_singleton_add_exp_lower_add` (13.13.4),
  `Complex.hasSum_regularizedHGFun_singleton_add_exp_upper_sub` (13.13.5),
  `Complex.hasSum_regularizedHGFun_singleton_add_exp_upper_sub_lower_sub` (13.13.6).

## References

* *NIST Digital Library of Mathematical Functions*, §13.13(i)–(ii),
  <https://dlmf.nist.gov/13.13>.
* H. Buchholz, *The Confluent Hypergeometric Function*, Springer, 1969, (1.11), p. 5.
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, Springer, 1966, §§6.4.1–6.4.2, pp. 271–272.

The statements and the first-parameter route through the coordinate `v = y/(x + y)` are adapted
from `DLMF/Confluent/ProductsAddition.lean` and `DLMF/Confluent/MobiusTaylor.lean` of B. Braams,
`lean-DLMF`, <https://github.com/bjbraams/lean-DLMF>.
-/

public section

open Polynomial
open scoped Nat

namespace Complex

/-- **Addition theorem** (DLMF 13.13.1): for all complex `a`, `b`, `x`, `y`,
`𝐌(a, b, x + y) = ∑ₙ (a)ₙ yⁿ / n! 𝐌(a + n, b + n, x)`. -/
theorem hasSum_regularizedHGFun_singleton_add (a b x y : ℂ) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval a * y ^ n / n ! *
        regularizedHGFun {a + n} {b + n} x)
      (regularizedHGFun {a} {b} (x + y)) := by
  convert hasSum_regularizedHGFun_add (a := {a}) (b := {b}) (by simp) x y using 2 with n
  simp only [Multiset.map_singleton, Multiset.prod_singleton]
  ring

-- Reflect a shifted series at −x through Kummer's transformation.
private theorem reflect_series {a b x y : ℂ} {A B C : ℕ → ℂ}
    (h : HasSum (fun n => C n * regularizedHGFun {A n} {B n} (-x))
      (regularizedHGFun {b - a} {b} (-x + -y))) :
    HasSum (fun n => exp y * C n * regularizedHGFun {B n - A n} {B n} x)
      (regularizedHGFun {a} {b} (x + y)) := by
  rw [regularizedHGFun_singleton_eq_exp_mul, neg_add]
  refine (h.mul_left (exp (x + y))).congr_fun fun n => ?_
  rw [regularizedHGFun_singleton_eq_exp_mul (A n), neg_neg, exp_add, exp_neg]
  field_simp

/-- **Addition theorem** (DLMF 13.13.4): for all complex `a`, `b`, `x`, `y`,
`𝐌(a, b, x + y) = e^y ∑ₙ (b − a)ₙ (−y)ⁿ / n! 𝐌(a, b + n, x)`. -/
theorem hasSum_regularizedHGFun_singleton_add_exp_lower_add (a b x y : ℂ) :
    HasSum (fun n : ℕ => exp y * ((ascPochhammer ℂ n).eval (b - a) * (-y) ^ n / n ! *
        regularizedHGFun {a} {b + n} x))
      (regularizedHGFun {a} {b} (x + y)) := by
  have h := reflect_series (a := a) (hasSum_regularizedHGFun_singleton_add (b - a) b (-x) (-y))
  exact h.congr_fun fun n => by rw [show b + n - (b - a + n) = a by ring, mul_assoc]

/-- **Addition theorem** (DLMF 13.13.2): for `‖y‖ < ‖x‖`,
`𝐌(a, b, x + y) = (1 + y/x)^{1−b} ∑ₙ (y/x)ⁿ / n! 𝐌(a, b − n, x)`, with the principal power. -/
theorem hasSum_regularizedHGFun_singleton_add_lower_sub (a b : ℂ) {x y : ℂ} (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => (1 + y / x) ^ (1 - b) * ((y / x) ^ n / n ! *
        regularizedHGFun {a} {b - n} x))
      (regularizedHGFun {a} {b} (x + y)) := by
  simpa only [Multiset.cons_zero] using
    hasSum_regularizedHGFun_add_lower_sub (A := {a}) (B := 0) (b := b) (by simp) hy

/-- **Addition theorem** (DLMF 13.13.6): for `‖y‖ < ‖x‖`,
`𝐌(a, b, x + y) = e^y (1 + y/x)^{1−b} ∑ₙ (y/x)ⁿ / n! 𝐌(a − n, b − n, x)`, with the principal
power. -/
theorem hasSum_regularizedHGFun_singleton_add_exp_upper_sub_lower_sub (a b : ℂ) {x y : ℂ}
    (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => exp y * (1 + y / x) ^ (1 - b) * ((y / x) ^ n / n ! *
        regularizedHGFun {a - n} {b - n} x))
      (regularizedHGFun {a} {b} (x + y)) := by
  have h := hasSum_regularizedHGFun_singleton_add_lower_sub (b - a) b
    (x := -x) (y := -y) (by simpa using hy)
  simp only [← mul_assoc] at h
  have hr := reflect_series (a := a) h
  refine hr.congr_fun fun n => ?_
  rw [neg_div_neg_eq, show b - n - (b - a) = a - n by ring]
  ring

/-- **Addition theorem** (DLMF 13.13.3): for `‖y‖ < ‖x + y‖`, equivalently `Re(y/x) > −1/2`
with `x ≠ 0`, `𝐌(a, b, x + y) = (x/(x + y))^a ∑ₙ (a)ₙ / n! (y/(x + y))ⁿ 𝐌(a + n, b, x)`, with
the principal power. -/
theorem hasSum_regularizedHGFun_singleton_add_upper_add (a b : ℂ) {x y : ℂ}
    (hy : ‖y‖ < ‖x + y‖) :
    HasSum (fun n : ℕ => (x / (x + y)) ^ a * ((ascPochhammer ℂ n).eval a / n ! *
        (y / (x + y)) ^ n * regularizedHGFun {a + n} {b} x))
      (regularizedHGFun {a} {b} (x + y)) := by
  simpa only [Multiset.cons_zero] using
    hasSum_regularizedHGFun_add_upper_add (A := 0) (B := {b}) (a := a) (by simp) hy

/-- **Addition theorem** (DLMF 13.13.5): for `‖y‖ < ‖x + y‖`, equivalently `Re((x + y)/x) > 1/2`
with `x ≠ 0`, `𝐌(a, b, x + y) = e^y (x/(x + y))^{b−a} ∑ₙ (b − a)ₙ / n! (y/(x + y))ⁿ
𝐌(a − n, b, x)`, with the principal power. -/
theorem hasSum_regularizedHGFun_singleton_add_exp_upper_sub (a b : ℂ) {x y : ℂ}
    (hy : ‖y‖ < ‖x + y‖) :
    HasSum (fun n : ℕ => exp y * (x / (x + y)) ^ (b - a) *
        ((ascPochhammer ℂ n).eval (b - a) / n ! * (y / (x + y)) ^ n *
          regularizedHGFun {a - n} {b} x))
      (regularizedHGFun {a} {b} (x + y)) := by
  have h := hasSum_regularizedHGFun_singleton_add_upper_add (b - a) b
    (x := -x) (y := -y) (by rwa [← neg_add, norm_neg, norm_neg])
  simp only [← mul_assoc] at h
  have hr := reflect_series (a := a) h
  refine hr.congr_fun fun n => ?_
  rw [← neg_add, neg_div_neg_eq, neg_div_neg_eq, show b - (b - a + n) = a - n by ring]
  ring

end Complex
