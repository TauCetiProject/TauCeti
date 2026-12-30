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
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Tricomi.Contiguous

/-!
# Addition theorems for Tricomi's function

For any logarithmic centre `w`, put `x = exp w`. The six `hasSum_kummerULog_add*` theorems
expand `kummerULog a b (w + log ((x + y)/x))` in values at `w` with shifted parameters.
They continue along the segment from `x` to `x + y`, even across the principal branch cut.
At `w = log x`, the identity `log (x + y) = log x + log ((x + y)/x)` gives the corresponding
principal values `U(a, b, x + y) = Complex.kummerU a b (x + y)`.

* For `‖y‖ < ‖x‖`: the expansions in `U(a + n, b + n, x)` (13.13.7), `U(a, b − n, x)` (13.13.8),
  `U(a, b + n, x)` (13.13.10) and `U(a − n, b − n, x)` (13.13.12).
* For `‖y‖ < ‖x + y‖`: the expansions in `U(a + n, b, x)` (13.13.9) and `U(a − n, b, x)`
  (13.13.11).

We use Taylor series at `x` for 13.13.7 and 13.13.10 and Euler towers in the coordinates
`y/x` and `y/(x + y)` for the other four. In 13.13.10–12 we first multiply by `exp (−z)`
and undo the weight after summation. All powers are principal.

## Principal-value results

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

-- Continue from exp w on the plane cut along the ray opposite to exp w.
private noncomputable def branchU (w a b z : ℂ) := kummerULog a b (w + log (z / exp w))

private theorem branchU_contiguous (a b : ℂ) {w z : ℂ} (hz : z / exp w ≠ 0) :
    (b - a) * branchU w a b z + branchU w (a - 1) b z - z * branchU w a (b + 1) z = 0 := by
  have h := kummerULog_contiguous_upper_sub_one_lower_add_one a b (w + log (z / exp w))
  rw [exp_add, exp_log hz, mul_div_cancel₀ _ (exp_ne_zero w)] at h
  exact h

private theorem hasDerivAt_branchU (a b : ℂ) {w z : ℂ} (hz : z / exp w ∈ slitPlane) :
    HasDerivAt (branchU w a b) (-a * branchU w (a + 1) (b + 1) z) z := by
  have hz₀ := (div_ne_zero_iff.mp (slitPlane_ne_zero hz)).1
  have hd := (((hasDerivAt_id' z).div_const (exp w)).clog hz).const_add w
  refine ((hasDerivAt_kummerULog a b _).comp z hd).congr_deriv ?_
  rw [exp_add, exp_log (slitPlane_ne_zero hz), mul_div_cancel₀ _ (exp_ne_zero w)]
  unfold branchU
  field_simp

private theorem hasDerivAt_exp_neg_mul_branchU (a b : ℂ) {w z : ℂ} (hz : z / exp w ∈ slitPlane) :
    HasDerivAt (fun t => exp (-t) * branchU w a b t)
      (-(exp (-z) * branchU w a (b + 1) z)) z := by
  have h := kummerULog_contiguous_upper_add_one_lower_sub_one a (b + 1) (w + log (z / exp w))
  rw [add_sub_cancel_right] at h
  refine ((hasDerivAt_neg z).cexp.mul (hasDerivAt_branchU a b hz)).congr_deriv ?_
  unfold branchU
  linear_combination exp (-z) * h

private theorem branchU_center (a b w : ℂ) :
    branchU w a b (exp w) = kummerULog a b w := by
  simp [branchU, exp_ne_zero]

-- Undo the exponential weight in the Taylor and both Euler coordinates.
private theorem cancel_exp {p x y d L : ℂ} {F : ℕ → ℂ}
    (h : HasSum (fun n : ℕ => p * ((n ! : ℂ)⁻¹ * ((y / d) ^ n *
      ((-1) ^ n * (exp (-x) * F n)))))
      (exp (-(x + y)) * L)) :
    HasSum (fun n : ℕ => exp y * p * ((-y / d) ^ n / n ! * F n)) L := by
  have h' := h.mul_left (exp (x + y))
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul] at h'
  refine h'.congr_fun fun n => ?_
  rw [neg_div, neg_pow, exp_add, exp_neg]
  field_simp

/-- DLMF 13.13.7 on the logarithmic cover. For `x = exp w` and `‖y‖ < ‖x‖`,
the series continues Tricomi's function from `w` to `w + log ((x + y)/x)`. -/
theorem hasSum_kummerULog_add (a b : ℂ) {w y : ℂ}
    (hy : ‖y‖ < ‖exp w‖) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval a * (-y) ^ n / n ! *
        kummerULog (a + n) (b + n) w)
      (kummerULog a b (w + log ((exp w + y) / exp w))) := by
  let F := fun (n : ℕ) (z : ℂ) =>
    (-1) ^ n * (ascPochhammer ℂ n).eval a * branchU w (a + n) (b + n) z
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ ball (exp w) ‖exp w‖) : HasDerivAt (F n) (F (n + 1) z) z := by
    have hz' := TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      ((mem_ball_iff_norm'.mp hz).trans_le (le_add_of_nonneg_right (norm_nonneg _)))
    refine ((hasDerivAt_branchU (a + n) (b + n) hz').const_mul _).congr_deriv ?_
    simp only [F, Nat.cast_succ, ← add_assoc, ascPochhammer_succ_eval, pow_succ]
    ring
  have h := hasSum_of_derivative_tower hd (z := exp w + y)
    (by rwa [mem_ball_iff_norm, add_sub_cancel_left])
  simp only [F, branchU_center, CharP.cast_eq_zero, add_zero,
    pow_zero, ascPochhammer_zero, eval_one, one_mul, add_sub_cancel_left, smul_eq_mul] at h
  refine h.congr_fun fun n => ?_
  rw [neg_pow]
  ring

/-- DLMF 13.13.10 on the logarithmic cover. For `x = exp w` and `‖y‖ < ‖x‖`,
the series continues Tricomi's function from `w` to `w + log ((x + y)/x)`. -/
theorem hasSum_kummerULog_add_exp_lower_add (a b : ℂ) {w y : ℂ}
    (hy : ‖y‖ < ‖exp w‖) :
    HasSum (fun n : ℕ => exp y * ((-y) ^ n / n ! * kummerULog a (b + n) w))
      (kummerULog a b (w + log ((exp w + y) / exp w))) := by
  let F := fun (n : ℕ) (z : ℂ) => (-1) ^ n * (exp (-z) * branchU w a (b + n) z)
  have hd (n : ℕ) (z : ℂ) (hz : z ∈ ball (exp w) ‖exp w‖) : HasDerivAt (F n) (F (n + 1) z) z := by
    have hz' := TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      ((mem_ball_iff_norm'.mp hz).trans_le (le_add_of_nonneg_right (norm_nonneg _)))
    refine ((hasDerivAt_exp_neg_mul_branchU a (b + n) hz').const_mul _).congr_deriv ?_
    simp [F, pow_succ, ← add_assoc]
  have h := hasSum_of_derivative_tower hd (z := exp w + y)
    (by rwa [mem_ball_iff_norm, add_sub_cancel_left])
  simp only [F, branchU_center, CharP.cast_eq_zero, add_zero,
    pow_zero, one_mul, add_sub_cancel_left, smul_eq_mul] at h
  simpa only [mul_one, div_one, branchU] using
    cancel_exp (p := 1) (d := 1) (x := exp w) (y := y)
      (F := fun n => kummerULog a (b + n) w)
      (L := branchU w a b (exp w + y)) (by simpa only [one_mul, div_one] using h)

/-- DLMF 13.13.8 on the logarithmic cover. For `x = exp w` and `‖y‖ < ‖x‖`,
the series continues Tricomi's function from `w` to `w + log ((x + y)/x)`. -/
theorem hasSum_kummerULog_add_lower_sub (a b : ℂ) {w y : ℂ}
    (hy : ‖y‖ < ‖exp w‖) :
    HasSum (fun n : ℕ => (1 + y / exp w) ^ (1 - b) * ((ascPochhammer ℂ n).eval (a - b + 1) / n ! *
        (-y / exp w) ^ n * kummerULog a (b - n) w))
      (kummerULog a b (w + log ((exp w + y) / exp w))) := by
  have h := hasSum_one_add_div_cpow_smul_of_euler_tower (σ := b - 1)
    (U := {z | z / exp w ∈ slitPlane})
    (H := fun n z => (-1) ^ n * (ascPochhammer ℂ n).eval (a - b + 1) * branchU w a (b - n) z)
    (fun z hz => TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      ((mem_ball_iff_norm'.mp hz).trans_le (le_add_of_nonneg_right (norm_nonneg _))))
    (fun n z hz => ((hasDerivAt_branchU a _ hz).const_mul _).differentiableAt)
    (fun n z hz => by
      have h₁ := branchU_contiguous (a + 1) (b - n) (slitPlane_ne_zero hz)
      have h₂ := kummerULog_contiguous_upper_add_one_lower_sub_one a (b - n) (w + log (z / exp w))
      rw [add_sub_cancel_right] at h₁
      rw [smul_eq_mul, smul_eq_mul, ((hasDerivAt_branchU a _ hz).const_mul _).deriv,
        ascPochhammer_succ_eval, Nat.cast_succ, ← sub_sub, pow_succ]
      unfold branchU at h₁ ⊢
      linear_combination (-1) ^ n * (ascPochhammer ℂ n).eval (a - b + 1) *
        (a * h₁ + (b - n - a - 1) * h₂)) hy
  simp only [branchU_center] at h
  simp only [neg_sub, CharP.cast_eq_zero, sub_zero, smul_eq_mul, pow_zero, ascPochhammer_zero,
    eval_one, one_mul] at h
  unfold branchU at h
  convert h using 2 with n
  rw [neg_div, neg_pow]
  ring

/-- DLMF 13.13.12 on the logarithmic cover. For `x = exp w` and `‖y‖ < ‖x‖`,
the series continues Tricomi's function from `w` to `w + log ((x + y)/x)`. -/
theorem hasSum_kummerULog_add_exp_upper_sub_lower_sub (a b : ℂ) {w y : ℂ}
    (hy : ‖y‖ < ‖exp w‖) :
    HasSum (fun n : ℕ => exp y * (1 + y / exp w) ^ (1 - b) * ((-y / exp w) ^ n / n ! *
        kummerULog (a - n) (b - n) w))
      (kummerULog a b (w + log ((exp w + y) / exp w))) := by
  have h := hasSum_one_add_div_cpow_smul_of_euler_tower (σ := b - 1)
    (U := {z | z / exp w ∈ slitPlane})
    (H := fun n z => (-1) ^ n * (exp (-z) * branchU w (a - n) (b - n) z))
    (fun z hz => TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      ((mem_ball_iff_norm'.mp hz).trans_le (le_add_of_nonneg_right (norm_nonneg _))))
    (fun n z hz => ((hasDerivAt_exp_neg_mul_branchU _ _ hz).const_mul _).differentiableAt)
    (fun n z hz => by
      have h₁ := branchU_contiguous (a - n) (b - n) (slitPlane_ne_zero hz)
      have h₂ := kummerULog_contiguous_upper_add_one_lower_sub_one (a - n - 1) (b - n)
        (w + log (z / exp w))
      rw [sub_add_cancel] at h₂
      rw [smul_eq_mul, smul_eq_mul, ((hasDerivAt_exp_neg_mul_branchU _ _ hz).const_mul _).deriv,
        pow_succ]
      simp only [Nat.cast_succ, ← sub_sub]
      unfold branchU at h₁ ⊢
      linear_combination (-1) ^ n * exp (-z) * (h₁ - h₂)) hy
  simp only [branchU_center] at h
  simp only [neg_sub, CharP.cast_eq_zero, sub_zero, smul_eq_mul, pow_zero, one_mul] at h
  exact cancel_exp h

/-- DLMF 13.13.9 on the logarithmic cover. For `x = exp w` and `‖y‖ < ‖x + y‖`,
the series continues Tricomi's function from `w` to `w + log ((x + y)/x)`. -/
theorem hasSum_kummerULog_add_upper_add (a b : ℂ) {w y : ℂ}
    (hy : ‖y‖ < ‖exp w + y‖) :
    HasSum (fun n : ℕ => (exp w / (exp w + y)) ^ a * ((ascPochhammer ℂ n).eval a *
        (ascPochhammer ℂ n).eval (a - b + 1) / n ! * (y / (exp w + y)) ^ n *
        kummerULog (a + n) b w))
      (kummerULog a b (w + log ((exp w + y) / exp w))) := by
  have h := hasSum_div_add_cpow_smul_of_euler_tower (s := a) (U := {z | z / exp w ∈ slitPlane})
    (H := fun n z => (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (a - b + 1) *
      branchU w (a + n) b z)
    (fun z hz => TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      (lt_add_of_nonneg_of_lt (norm_nonneg _) ((norm_sub_rev (exp w) z).trans_lt hz)))
    (fun n z hz => ((hasDerivAt_branchU _ b hz).const_mul _).differentiableAt)
    (fun n z hz => by
      have h₁ := branchU_contiguous (a + n + 1) b (slitPlane_ne_zero hz)
      rw [add_sub_cancel_right] at h₁
      rw [smul_eq_mul, smul_eq_mul, ((hasDerivAt_branchU _ b hz).const_mul _).deriv]
      simp only [ascPochhammer_succ_eval, Nat.cast_succ, ← add_assoc]
      unfold branchU at h₁ ⊢
      linear_combination (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (a - b + 1) *
        (a + n) * h₁) hy
  simp only [branchU_center] at h
  simp only [CharP.cast_eq_zero, add_zero, ascPochhammer_zero, eval_one, one_mul,
    smul_eq_mul] at h
  unfold branchU at h
  convert h using 2 with n
  ring

/-- DLMF 13.13.11 on the logarithmic cover. For `x = exp w` and `‖y‖ < ‖x + y‖`,
the series continues Tricomi's function from `w` to `w + log ((x + y)/x)`. -/
theorem hasSum_kummerULog_add_exp_upper_sub (a b : ℂ) {w y : ℂ}
    (hy : ‖y‖ < ‖exp w + y‖) :
    HasSum (fun n : ℕ => exp y * (exp w / (exp w + y)) ^ (b - a) * ((-y / (exp w + y)) ^ n / n ! *
        kummerULog (a - n) b w))
      (kummerULog a b (w + log ((exp w + y) / exp w))) := by
  have h := hasSum_div_add_cpow_smul_of_euler_tower (s := b - a) (U := {z | z / exp w ∈ slitPlane})
    (H := fun n z => (-1) ^ n * (exp (-z) * branchU w (a - n) b z))
    (fun z hz => TauCeti.div_mem_slitPlane_of_norm_sub_lt_add
      (lt_add_of_nonneg_of_lt (norm_nonneg _) ((norm_sub_rev (exp w) z).trans_lt hz)))
    (fun n z hz => ((hasDerivAt_exp_neg_mul_branchU _ b hz).const_mul _).differentiableAt)
    (fun n z hz => by
      have h₁ := branchU_contiguous (a - n) b (slitPlane_ne_zero hz)
      rw [smul_eq_mul, smul_eq_mul, ((hasDerivAt_exp_neg_mul_branchU _ b hz).const_mul _).deriv,
        Nat.cast_succ, ← sub_sub, pow_succ]
      unfold branchU at h₁ ⊢
      linear_combination (-1) ^ n * exp (-z) * h₁) hy
  simp only [branchU_center] at h
  simp only [CharP.cast_eq_zero, sub_zero, smul_eq_mul, pow_zero, one_mul] at h
  exact cancel_exp h

/-! ### Principal values -/

/-- **Addition theorem** (DLMF 13.13.7): for `log (x + y) = log x + log ((x + y)/x)` and
`‖y‖ < ‖x‖`,
`U(a, b, x + y) = ∑ₙ (a)ₙ (−y)ⁿ / n! U(a + n, b + n, x)`. -/
theorem hasSum_kummerU_add (a b : ℂ) {x y : ℂ}
    (hx : log (x + y) = log x + log ((x + y) / x)) (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => (ascPochhammer ℂ n).eval a * (-y) ^ n / n ! *
        kummerU (a + n) (b + n) x)
      (kummerU a b (x + y)) := by
  have hx₀ := norm_pos_iff.mp ((norm_nonneg y).trans_lt hy)
  simpa only [kummerU_def, exp_log hx₀, hx] using
    hasSum_kummerULog_add a b (w := log x) (y := y) (by rwa [exp_log hx₀])

/-- **Addition theorem** (DLMF 13.13.10): for `log (x + y) = log x + log ((x + y)/x)` and
`‖y‖ < ‖x‖`,
`U(a, b, x + y) = e^y ∑ₙ (−y)ⁿ / n! U(a, b + n, x)`. -/
theorem hasSum_kummerU_add_exp_lower_add (a b : ℂ) {x y : ℂ}
    (hx : log (x + y) = log x + log ((x + y) / x)) (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => exp y * ((-y) ^ n / n ! * kummerU a (b + n) x))
      (kummerU a b (x + y)) := by
  have hx₀ := norm_pos_iff.mp ((norm_nonneg y).trans_lt hy)
  simpa only [kummerU_def, exp_log hx₀, hx] using
    hasSum_kummerULog_add_exp_lower_add a b (w := log x) (y := y) (by rwa [exp_log hx₀])

/-- **Addition theorem** (DLMF 13.13.8): for `log (x + y) = log x + log ((x + y)/x)` and
`‖y‖ < ‖x‖`,
`U(a, b, x + y) = (1 + y/x)^{1−b} ∑ₙ (a − b + 1)ₙ / n! (−y/x)ⁿ U(a, b − n, x)`, with the
principal power. -/
theorem hasSum_kummerU_add_lower_sub (a b : ℂ) {x y : ℂ}
    (hx : log (x + y) = log x + log ((x + y) / x)) (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => (1 + y / x) ^ (1 - b) * ((ascPochhammer ℂ n).eval (a - b + 1) / n ! *
        (-y / x) ^ n * kummerU a (b - n) x))
      (kummerU a b (x + y)) := by
  have hx₀ := norm_pos_iff.mp ((norm_nonneg y).trans_lt hy)
  simpa only [kummerU_def, exp_log hx₀, hx] using
    hasSum_kummerULog_add_lower_sub a b (w := log x) (y := y) (by rwa [exp_log hx₀])

/-- **Addition theorem** (DLMF 13.13.12): for `log (x + y) = log x + log ((x + y)/x)` and
`‖y‖ < ‖x‖`,
`U(a, b, x + y) = e^y (1 + y/x)^{1−b} ∑ₙ (−y/x)ⁿ / n! U(a − n, b − n, x)`, with the principal
power. -/
theorem hasSum_kummerU_add_exp_upper_sub_lower_sub (a b : ℂ) {x y : ℂ}
    (hx : log (x + y) = log x + log ((x + y) / x)) (hy : ‖y‖ < ‖x‖) :
    HasSum (fun n : ℕ => exp y * (1 + y / x) ^ (1 - b) * ((-y / x) ^ n / n ! *
        kummerU (a - n) (b - n) x))
      (kummerU a b (x + y)) := by
  have hx₀ := norm_pos_iff.mp ((norm_nonneg y).trans_lt hy)
  simpa only [kummerU_def, exp_log hx₀, hx] using
    hasSum_kummerULog_add_exp_upper_sub_lower_sub a b (w := log x) (y := y) (by rwa [exp_log hx₀])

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
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp at hy
  simpa only [kummerU_def, exp_log hx₀, hx] using
    hasSum_kummerULog_add_upper_add a b (w := log x) (y := y) (by rwa [exp_log hx₀])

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
  have hx₀ : x ≠ 0 := by
    rintro rfl
    simp at hy
  simpa only [kummerU_def, exp_log hx₀, hx] using
    hasSum_kummerULog_add_exp_upper_sub a b (w := log x) (y := y) (by rwa [exp_log hx₀])

end Complex
