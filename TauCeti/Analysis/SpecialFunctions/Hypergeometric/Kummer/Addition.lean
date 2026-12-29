/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.SlitPlane
import TauCeti.Analysis.Complex.Taylor.EulerTower
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Contiguous
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Addition

/-!
# Addition theorems for Kummer's functions

Write `𝐌(a, b, z) = Complex.regularizedHGFun {a} {b} z` for Olver's regularized Kummer function
and `U(a, b, z) = Complex.kummerU a b z` for Tricomi's function on the principal branch, and
`(a)ₙ` for the rising factorial. This file proves the expansions of `𝐌(a, b, x + y)` and
`U(a, b, x + y)` in functions of argument `x` with shifted parameters (DLMF 13.13.1–13.13.12).

DLMF states the `M` expansions for Kummer's function `M(a, b, z) = Γ(b) 𝐌(a, b, z)`. Away from
the poles, dividing by `Γ(b)` absorbs the quotients `(b)ₙ` and `(1 − b)ₙ` into the shifted lower
parameters. The regularized proofs cover all complex `a`, `b`, including the poles `b ∈ -ℕ`.

* With no condition: `𝐌(a, b, x + y) = ∑ₙ (a)ₙ yⁿ/n! 𝐌(a + n, b + n, x)` (13.13.1) and
  `𝐌(a, b, x + y) = e^y ∑ₙ (b − a)ₙ (−y)ⁿ/n! 𝐌(a, b + n, x)` (13.13.4).
* For `‖y‖ < ‖x‖`: the expansions in `𝐌(a, b − n, x)` (13.13.2) and `𝐌(a − n, b − n, x)`
  (13.13.6), with the prefactor `(1 + y/x)^{1−b}`.
* For `‖y‖ < ‖x + y‖`, which for `x ≠ 0` is DLMF's condition `Re(y/x) > −1/2`: the expansions in
  `𝐌(a + n, b, x)` (13.13.3) and `𝐌(a − n, b, x)` (13.13.5), in powers of `y/(x + y)`.

For `U` we use the branch `log x + log (z/x)` on the expansion region. At the endpoint we
require `log (x + y) = log x + log ((x + y)/x)` so the result gives the principal value.
This permits centres in the left half-plane and excludes jumps across the branch cut.

* For `‖y‖ < ‖x‖`: the expansions in `U(a + n, b + n, x)` (13.13.7), `U(a, b − n, x)` (13.13.8),
  `U(a, b + n, x)` (13.13.10) and `U(a − n, b − n, x)` (13.13.12).
* For `‖y‖ < ‖x + y‖`: the expansions in `U(a + n, b, x)` (13.13.9) and `U(a − n, b, x)`
  (13.13.11).

The expansions 13.13.1 and 13.13.7 are Taylor series at `x`. For 13.13.10 we expand
`z ↦ exp(−z) U(a, b, z)` at `x` and multiply by `exp(x + y)`. The others are Taylor
series in the coordinates `t = y/x` and `v = y/(x + y)` of
`TauCeti/Analysis/Complex/Taylor/EulerTower.lean`, fed by the contiguous relations, or follow
from those by Kummer's transformation `𝐌(a, b, z) = e^z 𝐌(b − a, b, −z)`. All powers are
principal.

## Main results

* `Complex.hasSum_regularizedHGFun_singleton_add` (13.13.1),
  `Complex.hasSum_regularizedHGFun_singleton_add_lower_sub` (13.13.2),
  `Complex.hasSum_regularizedHGFun_singleton_add_upper_add` (13.13.3),
  `Complex.hasSum_regularizedHGFun_singleton_add_exp_lower_add` (13.13.4),
  `Complex.hasSum_regularizedHGFun_singleton_add_exp_upper_sub` (13.13.5),
  `Complex.hasSum_regularizedHGFun_singleton_add_exp_upper_sub_lower_sub` (13.13.6).
* `Complex.hasSum_kummerU_add` (13.13.7), `Complex.hasSum_kummerU_add_lower_sub` (13.13.8),
  `Complex.hasSum_kummerU_add_upper_add` (13.13.9),
  `Complex.hasSum_kummerU_add_exp_lower_add` (13.13.10),
  `Complex.hasSum_kummerU_add_exp_upper_sub` (13.13.11),
  `Complex.hasSum_kummerU_add_exp_upper_sub_lower_sub` (13.13.12).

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

open Metric Polynomial
open scoped Nat

namespace Complex

/-! ### Kummer's function -/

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

/-! ### Tricomi's function -/

-- Continue from x on the plane cut along the ray opposite to x.
private noncomputable def branchU (x a b z : ℂ) := kummerULog a b (log x + log (z / x))

private theorem branchU_contiguous (a b : ℂ) {x z : ℂ} (hz : z / x ∈ slitPlane) :
    (b - a) * branchU x a b z + branchU x (a - 1) b z - z * branchU x a (b + 1) z = 0 := by
  have h := kummerULog_contiguous_upper_sub_one_lower_add_one a b (log x + log (z / x))
  have hx := (div_ne_zero_iff.mp (slitPlane_ne_zero hz)).2
  rw [exp_add, exp_log hx, exp_log (slitPlane_ne_zero hz), mul_div_cancel₀ _ hx] at h
  exact h

private theorem hasDerivAt_branchU (a b : ℂ) {x z : ℂ} (hz : z / x ∈ slitPlane) :
    HasDerivAt (branchU x a b) (-a * branchU x (a + 1) (b + 1) z) z := by
  obtain ⟨hz₀, hx⟩ := div_ne_zero_iff.mp (slitPlane_ne_zero hz)
  have hd := (((hasDerivAt_id' z).div_const x).clog hz).const_add (log x)
  refine ((hasDerivAt_kummerULog a b _).comp z hd).congr_deriv ?_
  rw [exp_add, exp_log hx, exp_log (slitPlane_ne_zero hz), mul_div_cancel₀ _ hx]
  unfold branchU
  field_simp

private theorem hasDerivAt_exp_neg_mul_branchU (a b : ℂ) {x z : ℂ} (hz : z / x ∈ slitPlane) :
    HasDerivAt (fun t => exp (-t) * branchU x a b t)
      (-(exp (-z) * branchU x a (b + 1) z)) z := by
  have h := kummerULog_contiguous_upper_add_one_lower_sub_one a (b + 1) (log x + log (z / x))
  rw [add_sub_cancel_right] at h
  refine ((hasDerivAt_neg z).cexp.mul (hasDerivAt_branchU a b hz)).congr_deriv ?_
  unfold branchU
  linear_combination exp (-z) * h

private theorem branchU_center (a b : ℂ) (x : ℂ) :
    branchU x a b x = kummerU a b x := by
  by_cases hx : x = 0 <;> simp [branchU, kummerU_def, hx]

private theorem branchU_end (a b : ℂ) {x y : ℂ} (hx : log (x + y) = log x + log ((x + y) / x)) :
    branchU x a b (x + y) = kummerU a b (x + y) := by rw [branchU, kummerU_def, hx]

-- Undo the exponential weight in both Euler coordinates.
private theorem cancel_exp {p x y d a b : ℂ} {F : ℕ → ℂ}
    (hx : log (x + y) = log x + log ((x + y) / x))
    (h : HasSum (fun n : ℕ => p * ((n ! : ℂ)⁻¹ * ((y / d) ^ n *
      ((-1) ^ n * (exp (-x) * F n)))))
      (exp (-(x + y)) * branchU x a b (x + y))) :
    HasSum (fun n : ℕ => exp y * p * ((-y / d) ^ n / n ! * F n)) (kummerU a b (x + y)) := by
  have h' := h.mul_left (exp (x + y))
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, branchU_end _ _ hx] at h'
  refine h'.congr_fun fun n => ?_
  rw [neg_div, neg_pow, exp_add, exp_neg]
  field_simp

/-- **Addition theorem** (DLMF 13.13.7): for `log (x + y) = log x + log ((x + y)/x)` and
`‖y‖ < ‖x‖`,
`U(a, b, x + y) = ∑ₙ (a)ₙ (−y)ⁿ / n! U(a + n, b + n, x)`. -/
theorem hasSum_kummerU_add (a b : ℂ) {x y : ℂ}
    (hx : log (x + y) = log x + log ((x + y) / x)) (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval a * (-y) ^ n / n ! *
        kummerU (a + n) (b + n) x)
      (kummerU a b (x + y)) := by
  let F := fun (n : ℕ) (z : ℂ) =>
    (-1) ^ n * (ascPochhammer ℂ n).eval a * branchU x (a + n) (b + n) z
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ ball x ‖x‖) : HasDerivAt (F n) (F (n + 1) z) z := by
    have hz' := TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      ((mem_ball_iff_norm'.mp hz).trans_le (le_add_of_nonneg_right (norm_nonneg _)))
    refine ((hasDerivAt_branchU (a + n) (b + n) hz').const_mul _).congr_deriv ?_
    simp only [F, Nat.cast_succ, ← add_assoc, ascPochhammer_succ_eval, pow_succ]
    ring
  have h := hasSum_of_derivative_tower hd (z := x + y)
    (by rwa [mem_ball_iff_norm, add_sub_cancel_left])
  simp only [F, branchU_center, branchU_end _ _ hx, CharP.cast_eq_zero, add_zero,
    pow_zero, ascPochhammer_zero, eval_one, one_mul, add_sub_cancel_left, smul_eq_mul] at h
  refine h.congr_fun fun n => ?_
  rw [neg_pow]
  ring

/-- **Addition theorem** (DLMF 13.13.10): for `log (x + y) = log x + log ((x + y)/x)` and
`‖y‖ < ‖x‖`,
`U(a, b, x + y) = e^y ∑ₙ (−y)ⁿ / n! U(a, b + n, x)`. -/
theorem hasSum_kummerU_add_exp_lower_add (a b : ℂ) {x y : ℂ}
    (hx : log (x + y) = log x + log ((x + y) / x)) (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => exp y * ((-y) ^ n / n ! * kummerU a (b + n) x))
      (kummerU a b (x + y)) := by
  let F := fun (n : ℕ) (z : ℂ) => (-1) ^ n * (exp (-z) * branchU x a (b + n) z)
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ ball x ‖x‖) : HasDerivAt (F n) (F (n + 1) z) z := by
    have hz' := TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      ((mem_ball_iff_norm'.mp hz).trans_le (le_add_of_nonneg_right (norm_nonneg _)))
    refine ((hasDerivAt_exp_neg_mul_branchU a (b + n) hz').const_mul _).congr_deriv ?_
    simp [F, pow_succ, ← add_assoc]
  have h := (hasSum_of_derivative_tower hd (z := x + y)
    (by rwa [mem_ball_iff_norm, add_sub_cancel_left])).mul_left (exp (x + y))
  simp only [F, branchU_center, branchU_end _ _ hx, CharP.cast_eq_zero, add_zero,
    pow_zero, one_mul, add_sub_cancel_left, smul_eq_mul] at h
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h
  refine h.congr_fun fun n => ?_
  rw [neg_pow, exp_add, exp_neg]
  field_simp

/-- **Addition theorem** (DLMF 13.13.8): for `log (x + y) = log x + log ((x + y)/x)` and
`‖y‖ < ‖x‖`,
`U(a, b, x + y) = (1 + y/x)^{1−b} ∑ₙ (a − b + 1)ₙ / n! (−y/x)ⁿ U(a, b − n, x)`, with the
principal power. -/
theorem hasSum_kummerU_add_lower_sub (a b : ℂ) {x y : ℂ}
    (hx : log (x + y) = log x + log ((x + y) / x)) (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => (1 + y / x) ^ (1 - b) * ((ascPochhammer ℂ n).eval (a - b + 1) / n ! *
        (-y / x) ^ n * kummerU a (b - n) x))
      (kummerU a b (x + y)) := by
  have h := hasSum_one_add_div_cpow_smul_of_euler_tower (σ := b - 1) (U := {z | z / x ∈ slitPlane})
    (H := fun n z => (-1) ^ n * (ascPochhammer ℂ n).eval (a - b + 1) * branchU x a (b - n) z)
    (fun z hz => TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      ((mem_ball_iff_norm'.mp hz).trans_le (le_add_of_nonneg_right (norm_nonneg _))))
    (fun n z hz => ((hasDerivAt_branchU a _ hz).const_mul _).differentiableAt)
    (fun n z hz => by
      have h₁ := branchU_contiguous (a + 1) (b - n) hz
      have h₂ := kummerULog_contiguous_upper_add_one_lower_sub_one a (b - n) (log x + log (z / x))
      rw [add_sub_cancel_right] at h₁
      rw [smul_eq_mul, smul_eq_mul, ((hasDerivAt_branchU a _ hz).const_mul _).deriv,
        ascPochhammer_succ_eval, Nat.cast_succ, ← sub_sub, pow_succ]
      unfold branchU at h₁ ⊢
      linear_combination (-1) ^ n * (ascPochhammer ℂ n).eval (a - b + 1) *
        (a * h₁ + (b - n - a - 1) * h₂)) hy
  simp only [branchU_center, branchU_end _ _ hx] at h
  simp only [neg_sub, CharP.cast_eq_zero, sub_zero, smul_eq_mul, pow_zero, ascPochhammer_zero,
    eval_one, one_mul] at h
  convert h using 2 with n
  rw [neg_div, neg_pow]
  ring

/-- **Addition theorem** (DLMF 13.13.12): for `log (x + y) = log x + log ((x + y)/x)` and
`‖y‖ < ‖x‖`,
`U(a, b, x + y) = e^y (1 + y/x)^{1−b} ∑ₙ (−y/x)ⁿ / n! U(a − n, b − n, x)`, with the principal
power. -/
theorem hasSum_kummerU_add_exp_upper_sub_lower_sub (a b : ℂ) {x y : ℂ}
    (hx : log (x + y) = log x + log ((x + y) / x)) (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => exp y * (1 + y / x) ^ (1 - b) * ((-y / x) ^ n / n ! *
        kummerU (a - n) (b - n) x))
      (kummerU a b (x + y)) := by
  have h := hasSum_one_add_div_cpow_smul_of_euler_tower (σ := b - 1) (U := {z | z / x ∈ slitPlane})
    (H := fun n z => (-1) ^ n * (exp (-z) * branchU x (a - n) (b - n) z))
    (fun z hz => TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      ((mem_ball_iff_norm'.mp hz).trans_le (le_add_of_nonneg_right (norm_nonneg _))))
    (fun n z hz => ((hasDerivAt_exp_neg_mul_branchU _ _ hz).const_mul _).differentiableAt)
    (fun n z hz => by
      have h₁ := branchU_contiguous (a - n) (b - n) hz
      have h₂ := kummerULog_contiguous_upper_add_one_lower_sub_one (a - n - 1) (b - n)
        (log x + log (z / x))
      rw [sub_add_cancel] at h₂
      rw [smul_eq_mul, smul_eq_mul, ((hasDerivAt_exp_neg_mul_branchU _ _ hz).const_mul _).deriv,
        pow_succ]
      simp only [Nat.cast_succ, ← sub_sub]
      unfold branchU at h₁ ⊢
      linear_combination (-1) ^ n * exp (-z) * (h₁ - h₂)) hy
  simp only [branchU_center] at h
  simp only [neg_sub, CharP.cast_eq_zero, sub_zero, smul_eq_mul, pow_zero, one_mul] at h
  exact cancel_exp hx h

/-- **Addition theorem** (DLMF 13.13.9): for `log (x + y) = log x + log ((x + y)/x)` and
`‖y‖ < ‖x + y‖` (this inequality is equivalent to `Re(y/x) > −1/2` for `x ≠ 0`),
`U(a, b, x + y) = (x/(x + y))^a ∑ₙ (a)ₙ (a − b + 1)ₙ / n! (y/(x + y))ⁿ U(a + n, b, x)`, with the
principal power. -/
theorem hasSum_kummerU_add_upper_add (a b : ℂ) {x y : ℂ}
    (hx : log (x + y) = log x + log ((x + y) / x))
    (hy : ‖y‖ < ‖x + y‖) :
    HasSum (fun n : ℕ => (x / (x + y)) ^ a * ((ascPochhammer ℂ n).eval a *
        (ascPochhammer ℂ n).eval (a - b + 1) / n ! * (y / (x + y)) ^ n * kummerU (a + n) b x))
      (kummerU a b (x + y)) := by
  have h := hasSum_div_add_cpow_smul_of_euler_tower (s := a) (U := {z | z / x ∈ slitPlane})
    (H := fun n z => (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (a - b + 1) *
      branchU x (a + n) b z)
    (fun z hz => TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      (lt_add_of_nonneg_of_lt (norm_nonneg _) ((norm_sub_rev x z).trans_lt hz)))
    (fun n z hz => ((hasDerivAt_branchU _ b hz).const_mul _).differentiableAt)
    (fun n z hz => by
      have h₁ := branchU_contiguous (a + n + 1) b hz
      rw [add_sub_cancel_right] at h₁
      rw [smul_eq_mul, smul_eq_mul, ((hasDerivAt_branchU _ b hz).const_mul _).deriv]
      simp only [ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc]
      unfold branchU at h₁ ⊢
      linear_combination (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (a - b + 1) *
        (a + n) * h₁) hy
  simp only [branchU_center, branchU_end _ _ hx] at h
  simp only [CharP.cast_eq_zero, add_zero, ascPochhammer_zero, eval_one, one_mul,
    smul_eq_mul] at h
  convert h using 2 with n
  ring

/-- **Addition theorem** (DLMF 13.13.11): for `log (x + y) = log x + log ((x + y)/x)` and
`‖y‖ < ‖x + y‖` (this inequality is equivalent to `Re(y/x) > −1/2` for `x ≠ 0`),
`U(a, b, x + y) = e^y (x/(x + y))^{b−a} ∑ₙ (−y/(x + y))ⁿ / n! U(a − n, b, x)`, with the principal
power. -/
theorem hasSum_kummerU_add_exp_upper_sub (a b : ℂ) {x y : ℂ}
    (hx : log (x + y) = log x + log ((x + y) / x))
    (hy : ‖y‖ < ‖x + y‖) :
    HasSum (fun n : ℕ => exp y * (x / (x + y)) ^ (b - a) * ((-y / (x + y)) ^ n / n ! *
        kummerU (a - n) b x))
      (kummerU a b (x + y)) := by
  have h := hasSum_div_add_cpow_smul_of_euler_tower (s := b - a) (U := {z | z / x ∈ slitPlane})
    (H := fun n z => (-1) ^ n * (exp (-z) * branchU x (a - n) b z))
    (fun z hz => TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      (lt_add_of_nonneg_of_lt (norm_nonneg _) ((norm_sub_rev x z).trans_lt hz)))
    (fun n z hz => ((hasDerivAt_exp_neg_mul_branchU _ b hz).const_mul _).differentiableAt)
    (fun n z hz => by
      have h₁ := branchU_contiguous (a - n) b hz
      rw [smul_eq_mul, smul_eq_mul, ((hasDerivAt_exp_neg_mul_branchU _ b hz).const_mul _).deriv,
        Nat.cast_succ, ← sub_sub, pow_succ]
      unfold branchU at h₁ ⊢
      linear_combination (-1) ^ n * exp (-z) * h₁) hy
  simp only [branchU_center] at h
  simp only [CharP.cast_eq_zero, sub_zero, smul_eq_mul, pow_zero, one_mul] at h
  exact cancel_exp hx h

end Complex
